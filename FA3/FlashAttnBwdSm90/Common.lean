import Reconstruct.StructuralReplay
import Reconstruct.StructuralTactic
import Reconstruct.SummaryTactic
import CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90

/-! ProofCore-only WGMMA mixed-radix and magic-division lemmas for `FA-3/FlashAttnBwdSm90`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace FA_3.FlashAttnBwdSm90.Common

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay

abbrev TMap4Facts {𝕜 : Type} (L : Launch 𝕜) (off d0 d1 d2 d3 : Nat)
    (m : TensorMap) (s0 s1 s2 : Nat) : Prop :=
  TMap4FactsW L .w16 off d0 d1 d2 d3 m s0 s1 s2

theorem mod64_tma4_bf16_addr (base c0 c1 c2 c3 s0 s1 s2 : ℤ)
    (hs0 : s0 % 2 = 0) (hs1 : s1 % 2 = 0) (hs2 : s2 % 2 = 0) :
    (base + c0 * 2 + c1 * (s0 / 2 * 2) + c2 * (s1 / 2 * 2) + c3 * (s2 / 2 * 2)) % 2 ^ 64 =
      (base + (c3 * (s2 / 2) + c1 * (s0 / 2) + c2 * (s1 / 2) + c0) * 2) % 2 ^ 64 :=
  mod64_tma4_addr 2 base c0 c1 c2 c3 s0 s1 s2 (by omega) hs0 hs1 hs2

private theorem wgmma_80x128_digits (a0 a1 a2 a3 a4 a5 a6 : ℤ)
    (ha0 : 0 ≤ a0 ∧ a0 < 2) (ha1 : 0 ≤ a1 ∧ a1 < 2) (ha2 : 0 ≤ a2 ∧ a2 < 4)
    (ha3 : 0 ≤ a3 ∧ a3 < 8) (ha4 : 0 ≤ a4 ∧ a4 < 4) (ha5 : 0 ≤ a5 ∧ a5 < 10)
    (ha6 : 0 ≤ a6 ∧ a6 < 2) :
    let iL : ℤ := a0 + a2 * 2 + a5 * 8
    let dL : ℤ := a1 * 8 + a3 + a4 * 16 + a6 * 64
    0 ≤ iL ∧ iL < 80 ∧ 0 ≤ dL ∧ dL < 128 ∧
    dL % 64 / 16 * 128 + dL % 8 * 16 + iL % 80 % 8 / 2 * 4 + dL % 16 / 8 * 2 +
      iL % 80 % 2 + iL % 80 / 8 * 512 + (dL / 64 + 2 * (iL / 80)) * 5120 =
      a0 + 2 * a1 + 4 * a2 + 16 * a3 + 128 * a4 + 512 * a5 + 5120 * a6 := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have h1 : (a1 * 8 + a3 + a4 * 16 + a6 * 64) % 64 = a1 * 8 + a3 + a4 * 16 := by omega
  have h2 : (a1 * 8 + a3 + a4 * 16) / 16 = a4 := by omega
  have h3 : (a1 * 8 + a3 + a4 * 16 + a6 * 64) % 8 = a3 := by omega
  have h4 : (a0 + a2 * 2 + a5 * 8) % 80 = a0 + a2 * 2 + a5 * 8 := by omega
  have h5 : (a0 + a2 * 2 + a5 * 8) % 8 = a0 + a2 * 2 := by omega
  have h6 : (a0 + a2 * 2) / 2 = a2 := by omega
  have h7 : (a1 * 8 + a3 + a4 * 16 + a6 * 64) % 16 = a1 * 8 + a3 := by omega
  have h8 : (a1 * 8 + a3) / 8 = a1 := by omega
  have h9 : (a0 + a2 * 2 + a5 * 8) % 2 = a0 := by omega
  have h10 : (a0 + a2 * 2 + a5 * 8) / 8 = a5 := by omega
  have h11 : (a1 * 8 + a3 + a4 * 16 + a6 * 64) / 64 = a6 := by omega
  have h12 : (a0 + a2 * 2 + a5 * 8) / 80 = 0 := by omega
  rw [h4, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12]
  ring

theorem wgmma_roundtrip_80x128_swapAB (k : ℤ) (hk0 : 0 ≤ k) (hklt : k < 10240) :
    let iL : ℤ := k % 2 + k / 4 % 4 * 2 + k / 512 % 10 * 8
    let dL : ℤ := k / 2 % 2 * 8 + k / 16 % 8 + k / 128 % 4 * 16 + k / 5120 % 2 * 64
    0 ≤ iL ∧ iL < 80 ∧ 0 ≤ dL ∧ dL < 128 ∧
    dL % 64 / 16 * 128 + dL % 8 * 16 + iL % 80 % 8 / 2 * 4 + dL % 16 / 8 * 2 +
      iL % 80 % 2 + iL % 80 / 8 * 512 + (dL / 64 + 2 * (iL / 80)) * 5120 = k := by
  have hd0 : k = 2 * (k / 2) + k % 2 := by omega
  have hd1 : k / 2 = 2 * (k / 4) + k / 2 % 2 := by omega
  have hd2 : k / 4 = 4 * (k / 16) + k / 4 % 4 := by omega
  have hd3 : k / 16 = 8 * (k / 128) + k / 16 % 8 := by omega
  have hd4 : k / 128 = 4 * (k / 512) + k / 128 % 4 := by omega
  have hd5 : k / 512 = 10 * (k / 5120) + k / 512 % 10 := by omega
  have hd6 : k / 5120 = k / 5120 % 2 := by omega
  have hk : k % 2 + 2 * (k / 2 % 2) + 4 * (k / 4 % 4) + 16 * (k / 16 % 8) +
      128 * (k / 128 % 4) + 512 * (k / 512 % 10) + 5120 * (k / 5120 % 2) = k := by linarith
  have h := wgmma_80x128_digits (k % 2) (k / 2 % 2) (k / 4 % 4) (k / 16 % 8)
    (k / 128 % 4) (k / 512 % 10) (k / 5120 % 2)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  rw [hk] at h
  exact h

private theorem mixed_radix_7_inj {r5 s6 a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℤ}
    (hs6 : s6 = 512 * r5)
    (ha0 : 0 ≤ a0 ∧ a0 < 2) (ha1 : 0 ≤ a1 ∧ a1 < 2) (ha2 : 0 ≤ a2 ∧ a2 < 4)
    (ha3 : 0 ≤ a3 ∧ a3 < 8) (ha4 : 0 ≤ a4 ∧ a4 < 4) (ha5 : 0 ≤ a5 ∧ a5 < r5)
    (ha6 : 0 ≤ a6 ∧ a6 < 2)
    (hb0 : 0 ≤ b0 ∧ b0 < 2) (hb1 : 0 ≤ b1 ∧ b1 < 2) (hb2 : 0 ≤ b2 ∧ b2 < 4)
    (hb3 : 0 ≤ b3 ∧ b3 < 8) (hb4 : 0 ≤ b4 ∧ b4 < 4) (hb5 : 0 ≤ b5 ∧ b5 < r5)
    (hb6 : 0 ≤ b6 ∧ b6 < 2)
    (heq : a4 * 128 + a3 * 16 + a2 * 4 + a1 * 2 + a0 + a5 * 512 + a6 * s6 =
           b4 * 128 + b3 * 16 + b2 * 4 + b1 * 2 + b0 + b5 * 512 + b6 * s6) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 := by
  subst hs6
  have h6 : a6 = b6 := by nlinarith
  have h5 : a5 = b5 := by nlinarith
  have heq' : a4 * 128 + a3 * 16 + a2 * 4 + a1 * 2 + a0 =
      b4 * 128 + b3 * 16 + b2 * 4 + b1 * 2 + b0 := by nlinarith
  have h4 : a4 = b4 := by omega
  have h3 : a3 = b3 := by omega
  have h2 : a2 = b2 := by omega
  have h1 : a1 = b1 := by omega
  have h0 : a0 = b0 := by omega
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

theorem wgmma_80x128_swapAB_inj {i₁ d₁ i₂ d₂ : ℤ}
    (hi1 : 0 ≤ i₁ ∧ i₁ < 80) (hd1 : 0 ≤ d₁ ∧ d₁ < 128)
    (hi2 : 0 ≤ i₂ ∧ i₂ < 80) (hd2 : 0 ≤ d₂ ∧ d₂ < 128)
    (heq : d₁ % 64 / 16 * 128 + d₁ % 8 * 16 + i₁ % 80 % 8 / 2 * 4 + d₁ % 16 / 8 * 2 +
        i₁ % 80 % 2 + i₁ % 80 / 8 * 512 + (d₁ / 64 + 2 * (i₁ / 80)) * 5120 =
      d₂ % 64 / 16 * 128 + d₂ % 8 * 16 + i₂ % 80 % 8 / 2 * 4 + d₂ % 16 / 8 * 2 +
        i₂ % 80 % 2 + i₂ % 80 / 8 * 512 + (d₂ / 64 + 2 * (i₂ / 80)) * 5120) :
    i₁ = i₂ ∧ d₁ = d₂ := by
  have hi1m : i₁ % 80 = i₁ := Int.emod_eq_of_lt hi1.1 hi1.2
  have hi2m : i₂ % 80 = i₂ := Int.emod_eq_of_lt hi2.1 hi2.2
  have hi1d : i₁ / 80 = 0 := Int.ediv_eq_zero_of_lt hi1.1 hi1.2
  have hi2d : i₂ / 80 = 0 := Int.ediv_eq_zero_of_lt hi2.1 hi2.2
  rw [hi1m, hi2m, hi1d, hi2d] at heq
  have hdig := mixed_radix_7_inj (r5 := 10) (s6 := 5120) rfl
    (a0 := i₁ % 2) (a1 := d₁ % 16 / 8) (a2 := i₁ % 8 / 2) (a3 := d₁ % 8)
    (a4 := d₁ % 64 / 16) (a5 := i₁ / 8) (a6 := d₁ / 64)
    (b0 := i₂ % 2) (b1 := d₂ % 16 / 8) (b2 := i₂ % 8 / 2) (b3 := d₂ % 8)
    (b4 := d₂ % 64 / 16) (b5 := i₂ / 8) (b6 := d₂ / 64)
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩
    (by linarith)
  clear heq
  rcases hdig with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have hi1_rec : i₁ = i₁ % 2 + i₁ % 8 / 2 * 2 + i₁ / 8 * 8 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  have hi2_rec : i₂ = i₂ % 2 + i₂ % 8 / 2 * 2 + i₂ / 8 * 8 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  have hd1_rec : d₁ = d₁ % 8 + d₁ % 16 / 8 * 8 + d₁ % 64 / 16 * 16 + d₁ / 64 * 64 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  have hd2_rec : d₂ = d₂ % 8 + d₂ % 16 / 8 * 8 + d₂ % 64 / 16 * 16 + d₂ / 64 * 64 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  exact ⟨by linarith, by linarith⟩

private theorem wgmma_64x128_digits (a0 a1 a2 a3 a4 a5 a6 : ℤ)
    (ha0 : 0 ≤ a0 ∧ a0 < 2) (ha1 : 0 ≤ a1 ∧ a1 < 2) (ha2 : 0 ≤ a2 ∧ a2 < 4)
    (ha3 : 0 ≤ a3 ∧ a3 < 8) (ha4 : 0 ≤ a4 ∧ a4 < 4) (ha5 : 0 ≤ a5 ∧ a5 < 8)
    (ha6 : 0 ≤ a6 ∧ a6 < 2) :
    let iL : ℤ := a1 * 8 + a3 + a4 * 16
    let dL : ℤ := a0 + a2 * 2 + a5 * 8 + a6 * 64
    0 ≤ iL ∧ iL < 64 ∧ 0 ≤ dL ∧ dL < 128 ∧
    iL % 64 / 16 * 128 + iL % 8 * 16 + dL % 64 % 8 / 2 * 4 + iL % 16 / 8 * 2 +
      dL % 64 % 2 + dL % 64 / 8 * 512 + (iL / 64 + 1 * (dL / 64)) * 4096 =
      a0 + 2 * a1 + 4 * a2 + 16 * a3 + 128 * a4 + 512 * a5 + 4096 * a6 := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have h1 : (a1 * 8 + a3 + a4 * 16) % 64 = a1 * 8 + a3 + a4 * 16 := by omega
  have h2 : (a1 * 8 + a3 + a4 * 16) / 16 = a4 := by omega
  have h3 : (a1 * 8 + a3 + a4 * 16) % 8 = a3 := by omega
  have h4 : (a0 + a2 * 2 + a5 * 8 + a6 * 64) % 64 = a0 + a2 * 2 + a5 * 8 := by omega
  have h5 : (a0 + a2 * 2 + a5 * 8) % 8 = a0 + a2 * 2 := by omega
  have h6 : (a0 + a2 * 2) / 2 = a2 := by omega
  have h7 : (a1 * 8 + a3 + a4 * 16) % 16 = a1 * 8 + a3 := by omega
  have h8 : (a1 * 8 + a3) / 8 = a1 := by omega
  have h9 : (a0 + a2 * 2 + a5 * 8) % 2 = a0 := by omega
  have h10 : (a0 + a2 * 2 + a5 * 8) / 8 = a5 := by omega
  have h11 : (a1 * 8 + a3 + a4 * 16) / 64 = 0 := by omega
  have h12 : (a0 + a2 * 2 + a5 * 8 + a6 * 64) / 64 = a6 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  ring

theorem wgmma_roundtrip_64x128_noswap (k : ℤ) (hk0 : 0 ≤ k) (hklt : k < 8192) :
    let iL : ℤ := k / 2 % 2 * 8 + k / 16 % 8 + k / 128 % 4 * 16
    let dL : ℤ := k % 2 + k / 4 % 4 * 2 + k / 512 % 8 * 8 + k / 4096 % 2 * 64
    0 ≤ iL ∧ iL < 64 ∧ 0 ≤ dL ∧ dL < 128 ∧
    iL % 64 / 16 * 128 + iL % 8 * 16 + dL % 64 % 8 / 2 * 4 + iL % 16 / 8 * 2 +
      dL % 64 % 2 + dL % 64 / 8 * 512 + (iL / 64 + 1 * (dL / 64)) * 4096 = k := by
  have hd0 : k = 2 * (k / 2) + k % 2 := by omega
  have hd1 : k / 2 = 2 * (k / 4) + k / 2 % 2 := by omega
  have hd2 : k / 4 = 4 * (k / 16) + k / 4 % 4 := by omega
  have hd3 : k / 16 = 8 * (k / 128) + k / 16 % 8 := by omega
  have hd4 : k / 128 = 4 * (k / 512) + k / 128 % 4 := by omega
  have hd5 : k / 512 = 8 * (k / 4096) + k / 512 % 8 := by omega
  have hd6 : k / 4096 = k / 4096 % 2 := by omega
  have hk : k % 2 + 2 * (k / 2 % 2) + 4 * (k / 4 % 4) + 16 * (k / 16 % 8) +
      128 * (k / 128 % 4) + 512 * (k / 512 % 8) + 4096 * (k / 4096 % 2) = k := by linarith
  have h := wgmma_64x128_digits (k % 2) (k / 2 % 2) (k / 4 % 4) (k / 16 % 8)
    (k / 128 % 4) (k / 512 % 8) (k / 4096 % 2)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  rw [hk] at h
  exact h

theorem wgmma_64x128_noswap_inj {i₁ d₁ i₂ d₂ : ℤ}
    (hi1 : 0 ≤ i₁ ∧ i₁ < 64) (hd1 : 0 ≤ d₁ ∧ d₁ < 128)
    (hi2 : 0 ≤ i₂ ∧ i₂ < 64) (hd2 : 0 ≤ d₂ ∧ d₂ < 128)
    (heq : i₁ % 64 / 16 * 128 + i₁ % 8 * 16 + d₁ % 64 % 8 / 2 * 4 + i₁ % 16 / 8 * 2 +
        d₁ % 64 % 2 + d₁ % 64 / 8 * 512 + (i₁ / 64 + 1 * (d₁ / 64)) * 4096 =
      i₂ % 64 / 16 * 128 + i₂ % 8 * 16 + d₂ % 64 % 8 / 2 * 4 + i₂ % 16 / 8 * 2 +
        d₂ % 64 % 2 + d₂ % 64 / 8 * 512 + (i₂ / 64 + 1 * (d₂ / 64)) * 4096) :
    i₁ = i₂ ∧ d₁ = d₂ := by
  have hi1m : i₁ % 64 = i₁ := Int.emod_eq_of_lt hi1.1 hi1.2
  have hi2m : i₂ % 64 = i₂ := Int.emod_eq_of_lt hi2.1 hi2.2
  have hi1d : i₁ / 64 = 0 := Int.ediv_eq_zero_of_lt hi1.1 hi1.2
  have hi2d : i₂ / 64 = 0 := Int.ediv_eq_zero_of_lt hi2.1 hi2.2
  rw [hi1m, hi2m, hi1d, hi2d] at heq
  have hdig := mixed_radix_7_inj (r5 := 8) (s6 := 4096) rfl
    (a0 := d₁ % 64 % 2) (a1 := i₁ % 16 / 8) (a2 := d₁ % 64 % 8 / 2) (a3 := i₁ % 8)
    (a4 := i₁ / 16) (a5 := d₁ % 64 / 8) (a6 := d₁ / 64)
    (b0 := d₂ % 64 % 2) (b1 := i₂ % 16 / 8) (b2 := d₂ % 64 % 8 / 2) (b3 := i₂ % 8)
    (b4 := i₂ / 16) (b5 := d₂ % 64 / 8) (b6 := d₂ / 64)
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩
    (by linarith)
  clear heq
  rcases hdig with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have hi1_rec : i₁ = i₁ % 8 + i₁ % 16 / 8 * 8 + i₁ / 16 * 16 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  have hi2_rec : i₂ = i₂ % 8 + i₂ % 16 / 8 * 8 + i₂ / 16 * 16 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  have hd1_rec : d₁ = d₁ % 64 % 2 + d₁ % 64 % 8 / 2 * 2 + d₁ % 64 / 8 * 8 + d₁ / 64 * 64 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  have hd2_rec : d₂ = d₂ % 64 % 2 + d₂ % 64 % 8 / 2 * 2 + d₂ % 64 / 8 * 8 + d₂ / 64 * 64 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  exact ⟨by linarith, by linarith⟩

private theorem wgmma_128x128_dKV_digits (a0 a1 a2 a3 a4 a5 a6 : ℤ)
    (ha0 : 0 ≤ a0 ∧ a0 < 2) (ha1 : 0 ≤ a1 ∧ a1 < 2) (ha2 : 0 ≤ a2 ∧ a2 < 4)
    (ha3 : 0 ≤ a3 ∧ a3 < 8) (ha4 : 0 ≤ a4 ∧ a4 < 4) (ha5 : 0 ≤ a5 ∧ a5 < 16)
    (ha6 : 0 ≤ a6 ∧ a6 < 2) :
    let jL : ℤ := a1 * 8 + a3 + a4 * 16 + a6 * 64
    let dL : ℤ := a0 + a2 * 2 + a5 * 8
    0 ≤ jL ∧ jL < 128 ∧ 0 ≤ dL ∧ dL < 128 ∧
    jL % 64 / 16 * 128 + jL % 8 * 16 + dL % 128 % 8 / 2 * 4 + jL % 16 / 8 * 2 +
      dL % 128 % 2 + dL % 128 / 8 * 512 + (jL / 64 + 2 * (dL / 128)) * 8192 =
      a0 + 2 * a1 + 4 * a2 + 16 * a3 + 128 * a4 + 512 * a5 + 8192 * a6 := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have h1 : (a1 * 8 + a3 + a4 * 16 + a6 * 64) % 64 = a1 * 8 + a3 + a4 * 16 := by omega
  have h2 : (a1 * 8 + a3 + a4 * 16) / 16 = a4 := by omega
  have h3 : (a1 * 8 + a3 + a4 * 16 + a6 * 64) % 8 = a3 := by omega
  have h4 : (a0 + a2 * 2 + a5 * 8) % 128 = a0 + a2 * 2 + a5 * 8 := by omega
  have h5 : (a0 + a2 * 2 + a5 * 8) % 8 = a0 + a2 * 2 := by omega
  have h6 : (a0 + a2 * 2) / 2 = a2 := by omega
  have h7 : (a1 * 8 + a3 + a4 * 16 + a6 * 64) % 16 = a1 * 8 + a3 := by omega
  have h8 : (a1 * 8 + a3) / 8 = a1 := by omega
  have h9 : (a0 + a2 * 2 + a5 * 8) % 2 = a0 := by omega
  have h10 : (a0 + a2 * 2 + a5 * 8) / 8 = a5 := by omega
  have h11 : (a1 * 8 + a3 + a4 * 16 + a6 * 64) / 64 = a6 := by omega
  have h12 : (a0 + a2 * 2 + a5 * 8) / 128 = 0 := by omega
  rw [h4, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12]
  ring

theorem wgmma_roundtrip_128x128_dKV (k : ℤ) (hk0 : 0 ≤ k) (hklt : k < 16384) :
    let jL : ℤ := k / 2 % 2 * 8 + k / 16 % 8 + k / 128 % 4 * 16 + k / 8192 % 2 * 64
    let dL : ℤ := k % 2 + k / 4 % 4 * 2 + k / 512 % 16 * 8
    0 ≤ jL ∧ jL < 128 ∧ 0 ≤ dL ∧ dL < 128 ∧
    jL % 64 / 16 * 128 + jL % 8 * 16 + dL % 128 % 8 / 2 * 4 + jL % 16 / 8 * 2 +
      dL % 128 % 2 + dL % 128 / 8 * 512 + (jL / 64 + 2 * (dL / 128)) * 8192 = k := by
  have hd0 : k = 2 * (k / 2) + k % 2 := by omega
  have hd1 : k / 2 = 2 * (k / 4) + k / 2 % 2 := by omega
  have hd2 : k / 4 = 4 * (k / 16) + k / 4 % 4 := by omega
  have hd3 : k / 16 = 8 * (k / 128) + k / 16 % 8 := by omega
  have hd4 : k / 128 = 4 * (k / 512) + k / 128 % 4 := by omega
  have hd5 : k / 512 = 16 * (k / 8192) + k / 512 % 16 := by omega
  have hd6 : k / 8192 = k / 8192 % 2 := by omega
  have hk : k % 2 + 2 * (k / 2 % 2) + 4 * (k / 4 % 4) + 16 * (k / 16 % 8) +
      128 * (k / 128 % 4) + 512 * (k / 512 % 16) + 8192 * (k / 8192 % 2) = k := by linarith
  have h := wgmma_128x128_dKV_digits (k % 2) (k / 2 % 2) (k / 4 % 4) (k / 16 % 8)
    (k / 128 % 4) (k / 512 % 16) (k / 8192 % 2)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  rw [hk] at h
  exact h

theorem wgmma_128x128_dKV_inj {j₁ d₁ j₂ d₂ : ℤ}
    (hj1 : 0 ≤ j₁ ∧ j₁ < 128) (hd1 : 0 ≤ d₁ ∧ d₁ < 128)
    (hj2 : 0 ≤ j₂ ∧ j₂ < 128) (hd2 : 0 ≤ d₂ ∧ d₂ < 128)
    (heq : j₁ % 64 / 16 * 128 + j₁ % 8 * 16 + d₁ % 128 % 8 / 2 * 4 + j₁ % 16 / 8 * 2 +
        d₁ % 128 % 2 + d₁ % 128 / 8 * 512 + (j₁ / 64 + 2 * (d₁ / 128)) * 8192 =
      j₂ % 64 / 16 * 128 + j₂ % 8 * 16 + d₂ % 128 % 8 / 2 * 4 + j₂ % 16 / 8 * 2 +
        d₂ % 128 % 2 + d₂ % 128 / 8 * 512 + (j₂ / 64 + 2 * (d₂ / 128)) * 8192) :
    j₁ = j₂ ∧ d₁ = d₂ := by
  have hd1m : d₁ % 128 = d₁ := Int.emod_eq_of_lt hd1.1 hd1.2
  have hd2m : d₂ % 128 = d₂ := Int.emod_eq_of_lt hd2.1 hd2.2
  have hd1d : d₁ / 128 = 0 := Int.ediv_eq_zero_of_lt hd1.1 hd1.2
  have hd2d : d₂ / 128 = 0 := Int.ediv_eq_zero_of_lt hd2.1 hd2.2
  rw [hd1m, hd2m, hd1d, hd2d] at heq
  have hdig := mixed_radix_7_inj (r5 := 16) (s6 := 8192) rfl
    (a0 := d₁ % 2) (a1 := j₁ % 16 / 8) (a2 := d₁ % 8 / 2) (a3 := j₁ % 8)
    (a4 := j₁ % 64 / 16) (a5 := d₁ / 8) (a6 := j₁ / 64)
    (b0 := d₂ % 2) (b1 := j₂ % 16 / 8) (b2 := d₂ % 8 / 2) (b3 := j₂ % 8)
    (b4 := j₂ % 64 / 16) (b5 := d₂ / 8) (b6 := j₂ / 64)
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩ ⟨by clear heq; omega, by clear heq; omega⟩
    ⟨by clear heq; omega, by clear heq; omega⟩
    (by linarith)
  clear heq
  rcases hdig with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have hj1_rec : j₁ = j₁ % 8 + j₁ % 16 / 8 * 8 + j₁ % 64 / 16 * 16 + j₁ / 64 * 64 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  have hj2_rec : j₂ = j₂ % 8 + j₂ % 16 / 8 * 8 + j₂ % 64 / 16 * 16 + j₂ / 64 * 64 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  have hd1_rec : d₁ = d₁ % 2 + d₁ % 8 / 2 * 2 + d₁ / 8 * 8 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  have hd2_rec : d₂ = d₂ % 2 + d₂ % 8 / 2 * 2 + d₂ / 8 * 8 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  exact ⟨by linarith, by linarith⟩

theorem magic_div80_exact {n : ℤ} (hn0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    let hi : ℤ := (n * 1717986919) / 2 ^ 32
    hi / 32 + hi / 2 ^ 31 = n / 80 := by
  dsimp only
  set q := n / 80
  set r := n % 80
  have hqr : n = 80 * q + r := by omega
  have hq : 0 ≤ q ∧ q ≤ 26843545 := by omega
  have hr : 0 ≤ r ∧ r < 80 := by omega
  have hmul : n * 1717986919 = 32 * 2 ^ 32 * q + (48 * q + r * 1717986919) := by
    rw [hqr]; ring
  have hrem0 : 0 ≤ 48 * q + r * 1717986919 := by nlinarith
  have hrem1 : 48 * q + r * 1717986919 < 32 * 2 ^ 32 := by nlinarith
  have hhi0 : 32 * q ≤ (n * 1717986919) / 2 ^ 32 := by rw [hmul]; omega
  have hhi1 : (n * 1717986919) / 2 ^ 32 < 32 * (q + 1) := by rw [hmul]; omega
  have hd1 : ((n * 1717986919) / 2 ^ 32) / 32 = q := by omega
  have hd2 : ((n * 1717986919) / 2 ^ 32) / 2 ^ 31 = 0 := by omega
  rw [hd1, hd2]; omega

/-- Pure integer proof of CUTLASS `FastDivmod` quotient soundness for `0 ≤ n < 2^31`, `d > 1`. -/
theorem fastDivmod_quotient_pure {d m s n : ℤ}
    (hd1 : 1 < d) (hs0 : 0 ≤ s)
    (hd_le : d ≤ 2 ^ (s.toNat + 1))
    (hm_eq : m = (2 ^ (32 + s.toNat) + d - 1) / d)
    (hn0 : 0 ≤ n) (hn1 : n < 2 ^ 31) :
    (n * m / 2 ^ 32) / 2 ^ s.toNat = n / d := by
  set sn := s.toNat
  have hp32 : (0 : ℤ) < 2 ^ 32 := by positivity
  have hps : (0 : ℤ) < 2 ^ sn := by positivity
  have hp32s : (2 : ℤ) ^ 32 * 2 ^ sn = 2 ^ (32 + sn) := by rw [← pow_add]
  have hdiv_nest : (n * m / 2 ^ 32) / 2 ^ sn = n * m / 2 ^ (32 + sn) := by
    rw [Int.ediv_ediv_of_nonneg (by positivity), hp32s]
  rw [hdiv_nest]
  have hrem_m := Int.emod_add_mul_ediv (2 ^ (32 + sn) + d - 1) d
  have hrm0 := Int.emod_nonneg (2 ^ (32 + sn) + d - 1) (by omega : d ≠ 0)
  have hrm1 := Int.emod_lt_of_pos (2 ^ (32 + sn) + d - 1) (by omega : 0 < d)
  have hdm_lo : (2 : ℤ) ^ (32 + sn) ≤ d * m := by rw [hm_eq]; linarith
  have hdm_hi : d * m ≤ 2 ^ (32 + sn) + (d - 1) := by rw [hm_eq]; linarith
  have hm0 : 0 ≤ m := by nlinarith
  have hrem_n := Int.emod_add_mul_ediv n d
  have hrn0 := Int.emod_nonneg n (by omega : d ≠ 0)
  have hrn1 := Int.emod_lt_of_pos n (by omega : 0 < d)
  have hq0 : 0 ≤ n / d := Int.ediv_nonneg hn0 (by omega)
  have hlo : (n / d) * 2 ^ (32 + sn) ≤ n * m := by
    have h1 : (n / d) * 2 ^ (32 + sn) ≤ (n / d) * (d * m) :=
      mul_le_mul_of_nonneg_left hdm_lo hq0
    have h2 : (n / d) * (d * m) ≤ (d * (n / d) + n % d) * m := by nlinarith
    rw [show d * (n / d) + n % d = n by linarith] at h2
    linarith
  have hhi : n * m < (n / d + 1) * 2 ^ (32 + sn) := by
    have hp_split : (2 : ℤ) ^ 31 * 2 ^ (sn + 1) = 2 ^ (32 + sn) := by
      rw [← pow_add]; congr 1; omega
    have hnd : n * (d - 1) < 2 ^ (32 + sn) := by
      have h1 : n * (d - 1) ≤ n * (2 ^ (sn + 1) - 1) := mul_le_mul_of_nonneg_left (by omega) hn0
      have h2 : (1 : ℤ) ≤ 2 ^ (sn + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hmul : d * (n * m) < d * ((n / d + 1) * 2 ^ (32 + sn)) := by
      have h1 : d * (n * m) = n * (d * m) := by ring
      have h2 : n * (d * m) ≤ n * (2 ^ (32 + sn) + (d - 1)) := mul_le_mul_of_nonneg_left hdm_hi hn0
      have h3 : n * 2 ^ (32 + sn) = (n / d) * d * 2 ^ (32 + sn) + (n % d) * 2 ^ (32 + sn) := by
        have : n = (n / d) * d + n % d := by linarith
        conv_lhs => rw [this]
        rw [add_mul]
      have h4 : (n % d) * 2 ^ (32 + sn) ≤ (d - 1) * 2 ^ (32 + sn) :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
    exact lt_of_mul_lt_mul_left hmul (by omega : (0 : ℤ) ≤ d)
  have hrem_res := Int.emod_add_mul_ediv (n * m) (2 ^ (32 + sn))
  have hrr0 := Int.emod_nonneg (n * m) (by positivity : (2 : ℤ) ^ (32 + sn) ≠ 0)
  have hrr1 := Int.emod_lt_of_pos (n * m) (by positivity : (0 : ℤ) < 2 ^ (32 + sn))
  nlinarith

theorem loweredHolds_fastDivmod {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {x : String} {d m s : ℤ} {rv : ExtReal 𝕜}
    (hd : eval b ps L M (.var (x ++ ".divisor")) = some (.int d))
    (hm : eval b ps L M (.var (x ++ ".multiplier")) = some (.int m))
    (hs : eval b ps L M (.var (x ++ ".shift_right")) = some (.int s))
    (hs0 : 0 ≤ s) (hd_lt31 : d < 2 ^ 31)
    (h : eval b ps L M (Spec.Layout.Expr.fastDivmod (.var x)) = some (.int 1) ∨
      ∃ r : ExtReal 𝕜, eval b ps L M (Spec.Layout.Expr.fastDivmod (.var x)) = some (.real r) ∧ r = rv) :
    (1 < d → s ≤ 32) ∧
    ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < d →
      (if d = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / d := by
  have hgt1 : 1 < d → s ≤ 32 ∧ d ≤ 2 ^ (s.toNat + 1) ∧ m = (2 ^ (32 + s.toNat) + d - 1) / d := by
    intro hd1
    have hvd : srcVar b ps L (x ++ ".divisor") = some (.int d) := hd
    have hvm : srcVar b ps L (x ++ ".multiplier") = some (.int m) := hm
    have hvs : srcVar b ps L (x ++ ".shift_right") = some (.int s) := hs
    have hle0 : eval b ps L M (.le (.var (x ++ ".divisor")) 1) = some (.int 0) := by
      have : ¬ (d ≤ 1) := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.toInt, hvd, this]
    dsimp only [Spec.Layout.Expr.fastDivmod] at h
    obtain ⟨hbounds, hmeq⟩ := loweredHolds_and_nz (loweredHolds_ite_zero hle0 h)
    obtain ⟨hgt_pow, hdle⟩ := loweredEvalNz_and hbounds
    have hpow_s : eval b ps L M (.pow 2 (.var (x ++ ".shift_right"))) = some (.int (2 ^ s.toNat)) := by
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.toInt, hvs, hs0]
    have hpow_s1 : eval b ps L M (.pow 2 (.add (.var (x ++ ".shift_right")) 1)) =
        some (.int (2 ^ (s.toNat + 1))) := by
      have hs1 : 0 ≤ s + 1 := by omega
      have hnat : (s + 1).toNat = s.toNat + 1 := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.toInt, hvs, hs1, hnat]
    have h2s_lt : (2 : ℤ) ^ s.toNat < d := loweredEvalNz_lt_int hgt_pow hpow_s hd
    have hd_le_pow : d ≤ 2 ^ (s.toNat + 1) := loweredEvalNz_le_int hdle hd hpow_s1
    have hs_le32 : s ≤ 32 := by
      by_contra hgt
      have h32 : 32 ≤ s.toNat := by omega
      have hpow_ge : (2 : ℤ) ^ 32 ≤ 2 ^ s.toNat :=
        pow_le_pow_right₀ (by norm_num) h32
      omega
    have hm_rhs : eval b ps L M (.div (.sub (.add (.pow 2 (.add 32 (.var (x ++ ".shift_right"))))
        (.var (x ++ ".divisor"))) 1) (.var (x ++ ".divisor"))) =
        some (.int ((2 ^ (32 + s.toNat) + d - 1) / d)) := by
      have hs32 : 0 ≤ 32 + s := by omega
      have hnat : (32 + s).toNat = 32 + s.toNat := by omega
      have hdnz : d ≠ 0 := by omega
      have hnn : 0 ≤ (2 : ℤ) ^ (32 + s.toNat) + d - 1 := by
        have : (1 : ℤ) ≤ 2 ^ (32 + s.toNat) := one_le_pow₀ (by norm_num)
        omega
      have htdiv : (2 ^ (32 + s.toNat) + d - 1 : ℤ).tdiv d = (2 ^ (32 + s.toNat) + d - 1) / d :=
        Int.tdiv_eq_ediv_of_nonneg hnn
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.toInt,
        hvs, hvd, hs32, hnat, hdnz, htdiv]
    have hm_eq : m = (2 ^ (32 + s.toNat) + d - 1) / d := by
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hmeq
      rw [hm] at hva; rcases Option.some.inj hva with rfl
      rw [hm_rhs] at hvb; rcases Option.some.inj hvb with rfl
      simp only [Spec.Lowering.SrcValue.toInt, Option.some.injEq] at hza hzb
      omega
    exact ⟨hs_le32, hd_le_pow, hm_eq⟩
  refine ⟨fun hd1 => (hgt1 hd1).1, ?_⟩
  intro n hn0 hn1 hd_pos
  by_cases hd1 : d = 1
  · simp [hd1]
  · simp only [hd1, ite_false]
    obtain ⟨_, hd_le, hm_eq⟩ := hgt1 (by omega)
    exact fastDivmod_quotient_pure (by omega) hs0 hd_le hm_eq hn0 hn1

theorem evalInt_fastDivmod_quot {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {td tm ts tn : SymTerm} {d m s n : ℤ}
    (htd : evalInt env M₀ td = some d) (htm : evalInt env M₀ tm = some m)
    (hts : evalInt env M₀ ts = some s) (htn : evalInt env M₀ tn = some n)
    (hd_pos : 0 < d) (hd_lt31 : d < 2 ^ 31)
    (hm0 : 0 ≤ m) (hm_lt : m < 2 ^ 32)
    (hs0 : 0 ≤ s) (hs_le : 1 < d → s ≤ 32)
    (hn0 : 0 ≤ n) (hn_lt31 : n < 2 ^ 31)
    (hfd : ∀ x : ℤ, 0 ≤ x → x < 2 ^ 31 → 0 < d →
      (if d = 1 then x else (x * m / 2 ^ 32) / 2 ^ s.toNat) = x / d) :
    evalInt env M₀ (SymTerm.app3 Fn3.selp
      (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) td (SymTerm.const 1))
      tn
      (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
        (SymTerm.app2 (Fn2.ibin IBin.mulHi { basic := Basic.u, width := Width.w32 }) tn tm)
        ts)) = some (n / d) := by
  have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) td (SymTerm.const 1)) =
      some (if d = 1 then 1 else 0) := by
    simpa [Cmp.eval] using evalInt_setp_s_range (c := .eq) (w := .w32)
      (EvalMod.of_evalInt (w := 32) htd (by omega) (by omega))
      (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega))
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
      (by simp [Width.bits]) (by simp [Width.bits])
  by_cases hd1 : d = 1
  · simp only [hd1, ite_true] at hcond
    rw [evalInt_selp_true hcond htn, hd1, Int.ediv_one]
  · simp only [hd1, ite_false] at hcond
    have hmul := evalInt_mulHi_u32 htn htm (by omega) (by omega) hm0 hm_lt
    have hq0 : 0 ≤ n * m / 2 ^ 32 := Int.ediv_nonneg (by nlinarith) (by positivity)
    have hqlt : n * m / 2 ^ 32 < 2 ^ 32 := (Int.ediv_lt_iff_lt_mul (by positivity)).mpr (by nlinarith)
    have hshr := evalInt_shr_u_var (w := .w32) hmul hts hq0 hqlt hs0 (by simp [Width.bits]; exact hs_le (by omega))
    rw [evalInt_selp_false hcond hshr]
    have hf := hfd n hn0 hn_lt31 hd_pos
    simp only [hd1, ite_false] at hf
    rw [hf]

theorem hasWrittenViewFormsOfLayout_of_hasViewForms {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : MemSpec 𝕜} {E : StructuralSummary} (h : S.HasViewForms) :
    HasWrittenViewFormsOfLayout S E := by
  intro sz layout hlay
  have hvf := h sz
  rw [hlay] at hvf
  obtain ⟨l', hl', hin, hout⟩ := hvf
  rcases Option.some.inj hl' with rfl
  exact ⟨hin, fun v hv => (hout v hv).2, fun _ _ v hv => (hout v (List.mem_of_getElem? hv)).1⟩

theorem nestedBoxReadEventLands_of_box {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {S : MemSpec 𝕜} {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {sz : S.Sizes} {s : S.State sz} {i : S.In sz} {cuts : CutVal} {r : ReadEventSummary}
    (houters : ∀ l, r.loop = some l → l.outers = [])
    (h : E.BoxReadEventLands S L M₀ sz s i cuts r) :
    E.NestedBoxReadEventLands S L M₀ sz s i cuts r := by
  unfold StructuralSummary.NestedBoxReadEventLands
  unfold StructuralSummary.BoxReadEventLands at h
  cases hlift : r.lift with
  | memory => trivial
  | unlifted _ => rw [hlift] at h; exact h
  | elems elem span =>
    rw [hlift] at h
    intro cid t hgrid
    obtain ⟨htc, hbody⟩ := h cid t hgrid
    cases hloop : r.loop with
    | none =>
      refine ⟨trivial, ?_⟩
      intro outers hout iter hit box hbox hgd layout hlay
      dsimp only [LoopSummary.InOuterLoops] at hout
      subst hout
      have henv : cutNestedIterBoxEnv cuts L cid t none [] iter r.boxElems box =
          cutIterBoxEnv cuts L cid t none iter r.boxElems box := rfl
      rw [henv] at hgd ⊢
      rw [hloop] at hbody
      exact hbody iter hit box hbox hgd layout hlay
    | some l =>
      have ho : l.outers = [] := houters l hloop
      refine ⟨⟨by simp [LoopSummary.OutersCounted, ho], ?_⟩, ?_⟩
      · intro outers hout
        simp only [LoopSummary.InOuters, ho] at hout
        subst hout
        rw [hloop] at htc; exact htc
      · intro outers hout iter hit box hbox hgd layout hlay
        simp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, ho] at hout
        subst hout
        have henv : cutNestedIterBoxEnv cuts L cid t (some l) [] iter r.boxElems box =
            cutIterBoxEnv cuts L cid t (some l) iter r.boxElems box := by
          funext v; simp [cutNestedIterBoxEnv, cutIterBoxEnv, boxEnvAt, cutIterEnv,
            LoopSummary.bindOuters, LoopSummary.envAt]
        rw [henv] at hgd ⊢
        rw [hloop] at hbody
        exact hbody iter hit box hbox hgd layout hlay

/-- Pure arithmetic bounds for `SingleTileBwdLPTScheduler` decoding `cid.x ∈ [0, NN * H * B)`. -/
theorem lpt_scheduler_bounds {B H NN L2m L2M q L2r x : ℤ}
    (hB : 0 < B) (hH : 0 < H) (hNN : 0 < NN) (hL2m : 1 ≤ L2m)
    (hL2M : L2M = L2m * NN) (hq : q = (H * B) / L2m)
    (hL2r : L2r = if (H * B) % L2m = 0 then 1 else (H * B) % L2m)
    (hx0 : 0 ≤ x) (hx_lt : x < NN * H * B) :
    let sec := x / L2M
    let rem := x % L2M
    let d := if sec < q then L2m else L2r
    let nb := rem / d
    let bh := sec * L2m + rem % d
    0 ≤ sec ∧ sec ≤ q ∧
    0 ≤ rem ∧ rem < L2M ∧
    1 ≤ d ∧ d ≤ L2m ∧
    0 ≤ nb ∧ nb < NN ∧
    0 ≤ bh ∧ bh < H * B ∧
    0 ≤ bh / H ∧ bh / H < B ∧
    0 ≤ bh % H ∧ bh % H < H ∧
    (sec < q → rem < NN * L2m) ∧
    (¬ sec < q → sec = q ∧ 0 < (H * B) % L2m ∧ d = (H * B) % L2m ∧ rem < NN * d) := by
  intro sec rem d nb bh
  have hL2M_pos : 0 < L2M := by rw [hL2M]; nlinarith
  have hsec_nn : 0 ≤ sec := Int.ediv_nonneg hx0 (by omega)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg x (by omega)
  have hrem_lt : rem < L2M := Int.emod_lt_of_pos x hL2M_pos
  have hx_eq : x = L2M * sec + rem := (Int.mul_ediv_add_emod x L2M).symm
  have hHB_eq : H * B = L2m * q + (H * B) % L2m := by rw [hq]; exact (Int.mul_ediv_add_emod (H * B) L2m).symm
  have hHB_mod_nn : 0 ≤ (H * B) % L2m := Int.emod_nonneg _ (by omega)
  have hHB_mod_lt : (H * B) % L2m < L2m := Int.emod_lt_of_pos _ (by omega)
  have hNNHB : NN * H * B = L2M * q + NN * ((H * B) % L2m) := by
    have h1 : NN * (H * B) = NN * (L2m * q + (H * B) % L2m) := congrArg (NN * ·) hHB_eq
    rw [hL2M]; linarith
  have hsec_le : sec ≤ q := by
    by_contra hgt
    have h1 : q + 1 ≤ sec := by omega
    have h2 : L2M * (q + 1) ≤ L2M * sec := mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : NN * ((H * B) % L2m) < L2M := by
      rw [hL2M]; nlinarith
    linarith
  have hcase_not : ¬ sec < q → sec = q ∧ 0 < (H * B) % L2m ∧ d = (H * B) % L2m ∧ rem < NN * d := by
    intro hnot
    have hsq : sec = q := by omega
    have hrem_lt_r : rem < NN * ((H * B) % L2m) := by
      rw [hsq] at hx_eq; linarith
    have hmod_pos : 0 < (H * B) % L2m := by
      by_contra h0
      have h0' : (H * B) % L2m = 0 := by omega
      rw [h0', mul_zero] at hrem_lt_r; omega
    have hd_eq : d = (H * B) % L2m := by
      simp only [d, hnot, ite_false, hL2r, show ¬ ((H * B) % L2m = 0) by omega, ite_false]
    exact ⟨hsq, hmod_pos, hd_eq, by rw [hd_eq]; exact hrem_lt_r⟩
  have hd_bounds : 1 ≤ d ∧ d ≤ L2m := by
    by_cases hlt : sec < q
    · simp only [d, hlt, ite_true]; omega
    · obtain ⟨_, hmp, hdeq, _⟩ := hcase_not hlt
      rw [hdeq]; omega
  have hrem_lt_NNd : rem < NN * d := by
    by_cases hlt : sec < q
    · simp only [d, hlt, ite_true]; rw [hL2M] at hrem_lt; linarith
    · exact (hcase_not hlt).2.2.2
  have hnb_nn : 0 ≤ nb := Int.ediv_nonneg hrem_nn (by omega)
  have hnb_lt : nb < NN := by
    rw [Int.ediv_lt_iff_lt_mul (by omega : 0 < d)]
    linarith
  have hrm_nn : 0 ≤ rem % d := Int.emod_nonneg _ (by omega)
  have hrm_lt : rem % d < d := Int.emod_lt_of_pos _ (by omega)
  have hbh_nn : 0 ≤ bh := by
    have : 0 ≤ sec * L2m := mul_nonneg hsec_nn (by omega)
    omega
  have hbh_lt : bh < H * B := by
    by_cases hlt : sec < q
    · have h1 : sec * L2m + L2m ≤ q * L2m := by nlinarith
      have h2 : d = L2m := by simp [d, hlt]
      have h3 : rem % d < L2m := by linarith
      linarith
    · obtain ⟨hsq, _, hdeq, _⟩ := hcase_not hlt
      have h1 : sec * L2m = L2m * q := by rw [hsq]; ring
      have h3 : rem % d < (H * B) % L2m := by linarith
      linarith
  have hb_nn : 0 ≤ bh / H := Int.ediv_nonneg hbh_nn (by omega)
  have hb_lt : bh / H < B := by
    rw [Int.ediv_lt_iff_lt_mul hH]; linarith
  have hh_nn : 0 ≤ bh % H := Int.emod_nonneg _ (by omega)
  have hh_lt : bh % H < H := Int.emod_lt_of_pos _ hH
  exact ⟨hsec_nn, hsec_le, hrem_nn, hrem_lt, hd_bounds.1, hd_bounds.2, hnb_nn, hnb_lt,
    hbh_nn, hbh_lt, hb_nn, hb_lt, hh_nn, hh_lt,
    fun _ => by rw [hL2M] at hrem_lt; linarith, hcase_not⟩

/-- Signed 32-bit sign-extension wrapper on a non-negative `< 2^31` value is identity. -/
theorem evalInt_s32_signed_of_nonneg {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : SymTerm} {v : ℤ}
    (ht : evalInt env M₀ t = some v) (hv0 : 0 ≤ v) (hv31 : v < 2 ^ 31) :
    evalInt env M₀ (SymTerm.app3 Fn3.selp
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) t)
      (SymTerm.app2 (Fn2.zbin ZBin.sub ZTy.int) t (SymTerm.const 4294967296)) t) = some v := by
  have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) t) = some 0 := by
    rw [evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht]
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((2147483648 : ℤ) ≤ v) by omega, ite_false]
  exact evalInt_selp_false hcond ht

/-- PTX signed division by 64 via `(x + ((x >>s 31) >>u 26)) >>s 6` on `0 ≤ v < 2^31`. -/
theorem evalInt_sdiv64_nonneg {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : SymTerm} {v : ℤ}
    (ht : EvalMod 32 env M₀ t v) (hv0 : 0 ≤ v) (hv31 : v < 2 ^ 31) :
    evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 })
      (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t
        (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
          (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t (SymTerm.const 31))
          (SymTerm.const 26)))
      (SymTerm.const 6)) = some (v / 64) := by
  have hsh31 := evalInt_shr_s (w := .w32) (k := 31) (by decide) ht
    (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  simp only [Nat.cast_ofNat] at hsh31
  have hsh31_ev : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t (SymTerm.const 31)) = some 0 := by
    unfold EvalMod at hsh31; rw [hsh31]; congr 1
    have : v / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt hv0 (by omega)
    rw [this]; rfl
  have hsh26 := evalInt_shr_u_exact (w := .w32) (k := 26) (by decide) hsh31_ev (by omega) (by simp [Width.bits])
  simp only [Nat.cast_ofNat] at hsh26
  have hsh26m : EvalMod 32 env M₀
      (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
        (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t (SymTerm.const 31))
        (SymTerm.const 26)) 0 := by
    unfold EvalMod; rw [hsh26]; rfl
  have hadd := EvalMod.add (t := { basic := .s, width := .w32 }) ht hsh26m
  rw [add_zero] at hadd
  have hsh6 := evalInt_shr_s (w := .w32) (k := 6) (by decide) hadd
    (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  simp only [Nat.cast_ofNat] at hsh6
  unfold EvalMod at hsh6; simp only [Width.bits] at hsh6; rw [hsh6]; congr 1
  have hdiv : v / 2 ^ 6 = v / 64 := by norm_num
  rw [hdiv]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- PTX `max(t /_s 64, 0)` equals `max 0 (v / 64)` for all signed 32-bit `v ∈ [-2^31, 2^31)`. -/
theorem evalInt_sdiv64_max0 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : SymTerm} {v : ℤ}
    (ht : EvalMod 32 env M₀ t v) (hv_lo : -(2 ^ 31) ≤ v) (hv_hi : v < 2 ^ 31) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.max { basic := Basic.s, width := Width.w32 })
      (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t
          (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
            (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t (SymTerm.const 31))
            (SymTerm.const 26)))
        (SymTerm.const 6))
      (SymTerm.const 0)) = some (max 0 (v / 64)) := by
  by_cases hv0 : 0 ≤ v
  · have hs := evalInt_sdiv64_nonneg ht hv0 hv_hi
    rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hs, evalVal_of_evalInt (evalInt_const env M₀ 0)]
    have hq_nn : 0 ≤ v / 64 := by omega
    have hq_lt : v / 64 < 2147483648 := by omega
    have hmod : v / 64 % 4294967296 = v / 64 := Int.emod_eq_of_lt hq_nn (by omega)
    have hlt : ¬ ((2147483648 : ℤ) ≤ v / 64) := by omega
    have hmax : max (v / 64) 0 = max 0 (v / 64) := max_comm _ _
    have hmod2 : max 0 (v / 64) % 4294967296 = max 0 (v / 64) := Int.emod_eq_of_lt (by omega) (by omega)
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, IBin.eval, toSigned, Width.bits,
      hmod, hlt, hmax, hmod2]
  · have hv_neg : v < 0 := by omega
    have hsh31 := evalInt_shr_s (w := .w32) (k := 31) (by decide) ht
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    simp only [Nat.cast_ofNat] at hsh31
    have hsh31_ev : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t (SymTerm.const 31)) = some 4294967295 := by
      unfold EvalMod at hsh31; rw [hsh31]; congr 1
      have : v / 2 ^ 31 = -1 := by omega
      rw [this]; rfl
    have hsh26 := evalInt_shr_u_exact (w := .w32) (k := 26) (by decide) hsh31_ev (by omega) (by simp [Width.bits])
    simp only [Nat.cast_ofNat] at hsh26
    have hsh26m : EvalMod 32 env M₀
        (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
          (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t (SymTerm.const 31))
          (SymTerm.const 26)) 63 := by
      unfold EvalMod; rw [hsh26]; rfl
    have hadd := EvalMod.add (t := { basic := .s, width := .w32 }) ht hsh26m
    have hsh6 := evalInt_shr_s (w := .w32) (k := 6) (by decide) hadd
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    simp only [Nat.cast_ofNat] at hsh6
    unfold EvalMod at hsh6
    have hq_eq : (v + 63) / 2 ^ 6 = (v + 63) / 64 := by norm_num
    rw [hq_eq] at hsh6
    rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hsh6, evalVal_of_evalInt (evalInt_const env M₀ 0)]
    have hq_le0 : (v + 63) / 64 ≤ 0 := by omega
    have hq_lo : -(2 ^ 25 : ℤ) ≤ (v + 63) / 64 := by omega
    have htos : toSigned Width.w32 ((v + 63) / 64 % 4294967296) = (v + 63) / 64 := by
      unfold toSigned; simp only [Width.bits]
      have hmod2 : (v + 63) / 64 % 4294967296 % 4294967296 = (v + 63) / 64 % 4294967296 := Int.emod_emod _ _
      by_cases h0 : (v + 63) / 64 = 0
      · rw [h0]; rfl
      · have hm : (v + 63) / 64 % 4294967296 = (v + 63) / 64 + 4294967296 := by omega
        simp only [show (2 : ℤ) ^ 32 = 4294967296 by norm_num, show (2 : ℤ) ^ (32 - 1) = 2147483648 by norm_num,
          hmod2, hm, show (2147483648 : ℤ) ≤ (v + 63) / 64 + 4294967296 by omega, ite_true]
        omega
    have hmax0 : max ((v + 63) / 64) 0 = 0 := max_eq_right hq_le0
    have hmax_v : max 0 (v / 64) = 0 := max_eq_left (by omega)
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, IBin.eval, Width.bits,
      show (2 : ℤ) ^ 32 = 4294967296 by norm_num, htos, show toSigned Width.w32 0 = 0 from rfl, hmax0, hmax_v]

theorem loweredEvalNz_ite_nz {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {c e1 e2 : Layout.Expr}
    (hc : LoweredEvalNz b ps L M c)
    (h : LoweredEvalNz b ps L M (c.ite e1 e2)) :
    LoweredEvalNz b ps L M e1 := by
  obtain ⟨vc, hvc, zc, hzc, hznz⟩ := hc
  obtain ⟨v, hv, z, hzv, hnz⟩ := h
  rw [Spec.Lowering.eval, hvc] at hv
  cases vc with
  | str _ => simp [SrcValue.toInt] at hzc
  | _ =>
    simp only [hzc, Option.bind_eq_bind, Option.bind_some, hznz, ne_eq, not_false_eq_true, ite_true] at hv
    exact ⟨v, hv, z, hzv, hnz⟩

theorem loweredEvalNz_fastDivmod {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {x : String} {d m s : ℤ}
    (hd : eval b ps L M (.var (x ++ ".divisor")) = some (.int d))
    (hm : eval b ps L M (.var (x ++ ".multiplier")) = some (.int m))
    (hs : eval b ps L M (.var (x ++ ".shift_right")) = some (.int s))
    (hs0 : 0 ≤ s) (hd_lt31 : d < 2 ^ 31)
    (h : LoweredEvalNz b ps L M (Spec.Layout.Expr.fastDivmod (.var x))) :
    (1 < d → s ≤ 32) ∧
    ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < d →
      (if d = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / d := by
  have hgt1 : 1 < d → s ≤ 32 ∧ d ≤ 2 ^ (s.toNat + 1) ∧ m = (2 ^ (32 + s.toNat) + d - 1) / d := by
    intro hd1
    have hvd : srcVar b ps L (x ++ ".divisor") = some (.int d) := hd
    have hvm : srcVar b ps L (x ++ ".multiplier") = some (.int m) := hm
    have hvs : srcVar b ps L (x ++ ".shift_right") = some (.int s) := hs
    have hle0 : eval b ps L M (.le (.var (x ++ ".divisor")) 1) = some (.int 0) := by
      have : ¬ (d ≤ 1) := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.toInt, hvd, this]
    obtain ⟨v, hv, z, hzv, hnz⟩ := h
    dsimp only [Spec.Layout.Expr.fastDivmod] at hv
    rw [Spec.Lowering.eval, hle0] at hv
    simp only [Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, ne_eq,
      not_true_eq_false, ite_false] at hv
    obtain ⟨hbounds, hmeq⟩ := loweredEvalNz_and ⟨v, hv, z, hzv, hnz⟩
    obtain ⟨hgt_pow, hdle⟩ := loweredEvalNz_and hbounds
    have hpow_s : eval b ps L M (.pow 2 (.var (x ++ ".shift_right"))) = some (.int (2 ^ s.toNat)) := by
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.toInt, hvs, hs0]
    have hpow_s1 : eval b ps L M (.pow 2 (.add (.var (x ++ ".shift_right")) 1)) =
        some (.int (2 ^ (s.toNat + 1))) := by
      have hs1 : 0 ≤ s + 1 := by omega
      have hnat : (s + 1).toNat = s.toNat + 1 := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.toInt, hvs, hs1, hnat]
    have h2s_lt : (2 : ℤ) ^ s.toNat < d := loweredEvalNz_lt_int hgt_pow hpow_s hd
    have hd_le_pow : d ≤ 2 ^ (s.toNat + 1) := loweredEvalNz_le_int hdle hd hpow_s1
    have hs_le32 : s ≤ 32 := by
      by_contra hgt
      have h32 : 32 ≤ s.toNat := by omega
      have hpow_ge : (2 : ℤ) ^ 32 ≤ 2 ^ s.toNat := pow_le_pow_right₀ (by norm_num) h32
      omega
    have hm_rhs : eval b ps L M (.div (.sub (.add (.pow 2 (.add 32 (.var (x ++ ".shift_right"))))
        (.var (x ++ ".divisor"))) 1) (.var (x ++ ".divisor"))) =
        some (.int ((2 ^ (32 + s.toNat) + d - 1) / d)) := by
      have hs32 : 0 ≤ 32 + s := by omega
      have hnat : (32 + s).toNat = 32 + s.toNat := by omega
      have hdnz : d ≠ 0 := by omega
      have hnn : 0 ≤ (2 : ℤ) ^ (32 + s.toNat) + d - 1 := by
        have : (1 : ℤ) ≤ 2 ^ (32 + s.toNat) := one_le_pow₀ (by norm_num)
        omega
      have htdiv : (2 ^ (32 + s.toNat) + d - 1 : ℤ).tdiv d = (2 ^ (32 + s.toNat) + d - 1) / d :=
        Int.tdiv_eq_ediv_of_nonneg hnn
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.toInt,
        hvs, hvd, hs32, hnat, hdnz, htdiv]
    have hm_eq : m = (2 ^ (32 + s.toNat) + d - 1) / d := by
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hmeq
      rw [hm] at hva; rcases Option.some.inj hva with rfl
      rw [hm_rhs] at hvb; rcases Option.some.inj hvb with rfl
      simp only [Spec.Lowering.SrcValue.toInt, Option.some.injEq] at hza hzb
      omega
    exact ⟨hs_le32, hd_le_pow, hm_eq⟩
  refine ⟨fun hd1 => (hgt1 hd1).1, ?_⟩
  intro n hn0 hn1 hd_pos
  by_cases hd1 : d = 1
  · simp [hd1]
  · simp only [hd1, ite_false]
    obtain ⟨_, hd_le, hm_eq⟩ := hgt1 (by omega)
    exact fastDivmod_quotient_pure (by omega) hs0 hd_le hm_eq hn0 hn1

end FA_3.FlashAttnBwdSm90.Common
