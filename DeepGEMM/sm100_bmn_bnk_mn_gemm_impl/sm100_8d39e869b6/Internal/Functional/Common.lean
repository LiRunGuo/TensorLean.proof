import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! # Shared Mathematical Lemmas for `sm100_bmk_bnk_mn`

Pure symbolic SM100 128B TMA swizzle-unswizzle identities shared across all 192 reconstructed
`final_values` certificates of DeepGEMM's SM100 batched GEMM kernel (`sm100_bmn_bnk_mn_gemm_impl`,
4 double-buffered 16KB shared-memory epilogue writes × 8 TMA sites × 6 thread groups).

All 6 identities are proved symbolically via `nat_xor_disjoint_field` with zero case splits over
`tid ∈ [0, 128)` and `copy ∈ [0, 4)`:
- Buffer 0 (`Write0`, `Write2`):
  - `bmk_tma_unswizzle_0` (site index 0, `grp = 0`)
  - `bmk_tma_unswizzle_grp` (site indices 1–6, `c = 16 * grp`, `1 ≤ grp ≤ 6`)
  - `bmk_tma_unswizzle_7` (site index 7, `c = 112`, bitwise-complement sum)
- Buffer 1 (`Write1`, `Write3`, offset `+ 16384` / `- 16384` mod `2^32`):
  - `bmk_tma_unswizzle_buf1_0`
  - `bmk_tma_unswizzle_buf1_grp`
  - `bmk_tma_unswizzle_buf1_7`
-/

namespace DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Functional.Common
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

private theorem nat_xor_shift4_lt {s g : Nat} (hs : s < 8) (hg : g < 8) :
    (s * 16) ^^^ (g * 16) = (s ^^^ g) * 16 ∧ (s ^^^ g) < 8 := by
  have h1 : (s * 16) ^^^ (g * 16) = (s ^^^ g) * 16 := by
    have := nat_xor_disjoint_field (k := 4) (m := 3) (a := 0) (s := s) (t := g) (c := 0)
      (by decide) hs hg
    simpa [Nat.mul_comm] using this
  have h2 : s ^^^ g < 8 := Nat.xor_lt_two_pow (n := 3) hs hg
  exact ⟨h1, h2⟩

private theorem nat_xor_complement_7 {s : Nat} (hs : s < 8) :
    (s ^^^ 7) + s = 7 := by
  have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bitvec32_xor_toNat_int {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 4294967296) (hy0 : 0 ≤ y) (hy1 : y < 4294967296) :
    ((BitVec.ofNat 32 x.toNat ^^^ BitVec.ofNat 32 y.toNat).toNat : ℤ) =
      ((x.toNat ^^^ y.toNat : Nat) : ℤ) := by
  have hxn : x.toNat < 4294967296 := by omega
  have hyn : y.toNat < 4294967296 := by omega
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
  rw [show (2 ^ 32 : Nat) = 4294967296 by decide, Nat.mod_eq_of_lt hxn, Nat.mod_eq_of_lt hyn]

private theorem copy_pack_eq {copy : ℤ} (hc0 : 0 ≤ copy) (hc1 : copy < 4) :
    ((((copy % 4) % 2) * 4) + ((((copy % 4) / 2) % 2) * 8)) = 4 * copy := by
  omega

private theorem nat_and_112_eq {x : Nat} (hx : x < 32) :
    ((BitVec.ofNat 32 (x * 16) &&& BitVec.ofNat 32 112).toNat : ℤ) = ((x % 8 : Nat) : ℤ) * 16 := by
  have h1 : (BitVec.ofNat 32 (x * 16) &&& BitVec.ofNat 32 112).toNat = (x * 16) &&& 112 := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have hlt1 : x * 16 < 2 ^ 32 := by omega
    have hlt2 : (112 : Nat) < 2 ^ 32 := by decide
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  rw [h1]
  have h2 : (x * 16) &&& 112 = (x % 8) * 16 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    have hL : (x * 16).testBit i = if i < 4 then false else x.testBit (i - 4) := by
      have : x * 16 = 2 ^ 4 * x + 0 := by omega
      rw [this, Nat.testBit_two_pow_mul_add _ (by decide)]
      split_ifs <;> simp
    have hM : (112 : Nat).testBit i = if i < 4 then false else if i < 7 then true else false := by
      have : (112 : Nat) = 2 ^ 4 * 7 + 0 := by decide
      rw [this, Nat.testBit_two_pow_mul_add _ (by decide)]
      split_ifs with h1 h2
      · simp
      · have h7 : i - 4 = 0 ∨ i - 4 = 1 ∨ i - 4 = 2 := by omega
        rcases h7 with h7 | h7 | h7 <;> rw [h7] <;> decide
      · exact Nat.testBit_lt_two_pow (by
          have : (7 : Nat) < 2 ^ 3 := by decide
          exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega)))
    have hR : ((x % 8) * 16).testBit i = if i < 4 then false else (x % 8).testBit (i - 4) := by
      have : (x % 8) * 16 = 2 ^ 4 * (x % 8) + 0 := by omega
      rw [this, Nat.testBit_two_pow_mul_add _ (by decide)]
      split_ifs <;> simp
    rw [hL, hM, hR]
    split_ifs with hi1 hi2
    · simp
    · simp only [Bool.and_true]
      have hlt : i - 4 < 3 := by omega
      have hmod : (x % 2 ^ 3).testBit (i - 4) = x.testBit (i - 4) := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
      exact hmod.symm
    · simp only [Bool.and_false]
      have hge : ¬ (i - 4 < 3) := by omega
      have hmod : (x % 2 ^ 3).testBit (i - 4) = false := by
        rw [Nat.testBit_mod_two_pow, decide_eq_false hge, Bool.false_and]
      exact hmod.symm
  rw [h2]; push_cast; rfl

private theorem lane_mask_112 {tid : ℤ} (ht0 : 0 ≤ tid) :
    (((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ) =
    (tid % 32) % 8 * 16 := by
  have htmod : Int.tmod tid 32 = tid % 32 := int_tmod_eq_emod_of_nonneg ht0 (by decide)
  rw [htmod]
  have h1 : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (tid % 32 * 16) % 4294967296 = tid % 32 * 16 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1, h2, h2]
  have hN : (tid % 32 * 16).toNat = (tid % 32).toNat * 16 := by omega
  rw [hN, nat_and_112_eq (by omega)]
  omega

/-- Symbolic unswizzle for buffer 0 (`Write0`, `Write2`), site index 0 (`grp = 0`). -/
theorem bmk_tma_unswizzle_0 (tid copy : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 128) (hc0 : 0 ≤ copy) (hc1 : copy < 4) :
    (((BitVec.ofNat 32 ((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ) =
    128 * tid + 4 * copy := by
  rw [lane_mask_112 ht0, copy_pack_eq hc0 hc1]
  have htmod : Int.tmod tid 32 = tid % 32 := int_tmod_eq_emod_of_nonneg ht0 (by decide)
  rw [htmod]; clear htmod
  have h1 : (tid / 32) % 4294967296 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1, h2]; clear h1 h2
  set base : ℤ := (tid / 32) * 4096 + tid % 32 * 128 + (tid % 32) % 8 * 16 + 4 * copy
  have hb0 : 0 ≤ base := by omega
  have hb1 : base < 4294967296 := by omega
  have hbmod : base % 4294967296 = base := Int.emod_eq_of_lt hb0 hb1
  have hdiv : base / 128 = tid := by omega
  have hrow : (base / 128) % 8 * 16 = (tid % 32) % 8 * 16 := by rw [hdiv]; omega
  have hs0 : 0 ≤ (tid % 32) % 8 * 16 := by omega
  have hs1 : (tid % 32) % 8 * 16 < 4294967296 := by omega
  have hsmod : ((tid % 32) % 8 * 16) % 4294967296 = (tid % 32) % 8 * 16 := Int.emod_eq_of_lt hs0 hs1
  rw [hbmod, hbmod, hrow, hsmod, hsmod, bitvec32_xor_toNat_int hb0 hb1 hs0 hs1]
  have hbaseN : base.toNat =
      2 ^ (4 + 3) * tid.toNat + 2 ^ 4 * ((tid % 32) % 8).toNat + (4 * copy).toNat := by omega
  have hsN : ((tid % 32) % 8 * 16).toNat = 2 ^ 4 * ((tid % 32) % 8).toNat := by omega
  rw [hbaseN, hsN]
  have hxor := nat_xor_disjoint_field (k := 4) (m := 3)
    (a := tid.toNat) (s := ((tid % 32) % 8).toNat) (t := ((tid % 32) % 8).toNat)
    (c := (4 * copy).toNat) (by omega) (by omega) (by omega)
  rw [hxor, Nat.xor_self]
  omega

/-- Symbolic unswizzle for buffer 0 (`Write0`, `Write2`), site indices 1–6 (`c = 16 * grp`). -/
theorem bmk_tma_unswizzle_grp (tid copy grp c : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 128) (hc0 : 0 ≤ copy) (hc1 : copy < 4)
    (hg0 : 0 ≤ grp) (hg1 : grp < 8) (hceq : c = 16 * grp) :
    (((BitVec.ofNat 32 ((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ) =
    128 * tid + 16 * grp + 4 * copy := by
  subst hceq
  rw [lane_mask_112 ht0, copy_pack_eq hc0 hc1]
  have htmod : Int.tmod tid 32 = tid % 32 := int_tmod_eq_emod_of_nonneg ht0 (by decide)
  rw [htmod]; clear htmod
  have h1 : (tid / 32) % 4294967296 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have hs0 : 0 ≤ (tid % 32) % 8 * 16 := by omega
  have hs1 : (tid % 32) % 8 * 16 < 4294967296 := by omega
  have hsmod : ((tid % 32) % 8 * 16) % 4294967296 = (tid % 32) % 8 * 16 := Int.emod_eq_of_lt hs0 hs1
  have hg0' : 0 ≤ 16 * grp := by omega
  have hg1' : 16 * grp < 4294967296 := by omega
  have hgmod : (16 * grp) % 4294967296 = 16 * grp := Int.emod_eq_of_lt hg0' hg1'
  rw [h1, h2, hsmod, hgmod, bitvec32_xor_toNat_int hs0 hs1 hg0' hg1']; clear h1 h2 hgmod
  have hsN : ((tid % 32) % 8 * 16).toNat = ((tid % 32) % 8).toNat * 16 := by omega
  have hgN : (16 * grp).toNat = grp.toNat * 16 := by omega
  rw [hsN, hgN]
  have ⟨hinner, hinnerLt⟩ := nat_xor_shift4_lt (s := ((tid % 32) % 8).toNat) (g := grp.toNat) (by omega) (by omega)
  rw [hinner]
  set u : Nat := ((tid % 32) % 8).toNat ^^^ grp.toNat
  set base : ℤ := (tid / 32) * 4096 + tid % 32 * 128 + ((u * 16 : Nat) : ℤ) + 4 * copy
  have hb0 : 0 ≤ base := by omega
  have hb1 : base < 4294967296 := by omega
  have hbmod : base % 4294967296 = base := Int.emod_eq_of_lt hb0 hb1
  have hdiv : base / 128 = tid := by omega
  have hrow : (base / 128) % 8 * 16 = (tid % 32) % 8 * 16 := by rw [hdiv]; omega
  rw [hbmod, hbmod, hrow, hsmod, hsmod, bitvec32_xor_toNat_int hb0 hb1 hs0 hs1]
  have hbaseN : base.toNat =
      2 ^ (4 + 3) * tid.toNat + 2 ^ 4 * u + (4 * copy).toNat := by omega
  have hsN2 : ((tid % 32) % 8 * 16).toNat = 2 ^ 4 * ((tid % 32) % 8).toNat := by omega
  rw [hbaseN, hsN2]
  have hxor := nat_xor_disjoint_field (k := 4) (m := 3)
    (a := tid.toNat) (s := u) (t := ((tid % 32) % 8).toNat)
    (c := (4 * copy).toNat) (by omega) hinnerLt (by omega)
  rw [hxor]
  have hcancel : u ^^^ ((tid % 32) % 8).toNat = grp.toNat := by
    dsimp only [u]
    rw [Nat.xor_comm ((tid % 32) % 8).toNat grp.toNat, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hcancel]
  omega

/-- Symbolic unswizzle for buffer 0 (`Write0`, `Write2`), site index 7 (`c = 112`, outer `+`). -/
theorem bmk_tma_unswizzle_7 (tid copy : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 128) (hc0 : 0 ≤ copy) (hc1 : copy < 4) :
    (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((112 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) + (((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((112 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) =
    128 * tid + 112 + 4 * copy := by
  rw [lane_mask_112 ht0, copy_pack_eq hc0 hc1]
  have htmod : Int.tmod tid 32 = tid % 32 := int_tmod_eq_emod_of_nonneg ht0 (by decide)
  rw [htmod]; clear htmod
  have h1 : (tid / 32) % 4294967296 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have hs0 : 0 ≤ (tid % 32) % 8 * 16 := by omega
  have hs1 : (tid % 32) % 8 * 16 < 4294967296 := by omega
  have hsmod : ((tid % 32) % 8 * 16) % 4294967296 = (tid % 32) % 8 * 16 := Int.emod_eq_of_lt hs0 hs1
  have h112mod : (112 : ℤ) % 4294967296 = 112 := by decide
  rw [h1, h2, hsmod, h112mod, bitvec32_xor_toNat_int hs0 hs1 (by decide) (by decide)]; clear h1 h2 hsmod h112mod
  have hsN : ((tid % 32) % 8 * 16).toNat = ((tid % 32) % 8).toNat * 16 := by omega
  have h112N : (112 : ℤ).toNat = 7 * 16 := by decide
  rw [hsN, h112N]
  have ⟨hinner, hinnerLt⟩ := nat_xor_shift4_lt (s := ((tid % 32) % 8).toNat) (g := 7) (by omega) (by decide)
  rw [hinner]
  have hcomp := nat_xor_complement_7 (s := ((tid % 32) % 8).toNat) (by omega)
  set u : Nat := ((tid % 32) % 8).toNat ^^^ 7
  have hu : (u : ℤ) + (tid % 32) % 8 = 7 := by omega
  set base : ℤ := (tid / 32) * 4096 + tid % 32 * 128 + ((u * 16 : Nat) : ℤ) + 4 * copy
  have hb0 : 0 ≤ base := by omega
  have hb1 : base < 4294967296 := by omega
  have hbmod : base % 4294967296 = base := Int.emod_eq_of_lt hb0 hb1
  have hdiv : base / 128 = tid := by omega
  have hrow : (base / 128) % 8 * 16 = (tid % 32) % 8 * 16 := by rw [hdiv]; omega
  rw [hbmod, hrow]
  omega

/-- Symbolic unswizzle for buffer 1 (`Write1`, `Write3`, `+16384` / `-16384`), site index 0 (`grp = 0`). -/
theorem bmk_tma_unswizzle_buf1_0 (tid copy : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 128) (hc0 : 0 ≤ copy) (hc1 : copy < 4) :
    ((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ)) =
    128 * tid + 4 * copy := by
  rw [lane_mask_112 ht0, copy_pack_eq hc0 hc1]
  have htmod : Int.tmod tid 32 = tid % 32 := int_tmod_eq_emod_of_nonneg ht0 (by decide)
  rw [htmod]; clear htmod
  have h1 : (tid / 32) % 4294967296 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1, h2]; clear h1 h2
  set base : ℤ := (tid / 32) * 4096 + tid % 32 * 128 + (tid % 32) % 8 * 16 + 16384 + 4 * copy
  have hb0 : 0 ≤ base := by omega
  have hb1 : base < 4294967296 := by omega
  have hbmod : base % 4294967296 = base := Int.emod_eq_of_lt hb0 hb1
  have hdiv : base / 128 = tid + 128 := by omega
  have hrow : (base / 128) % 8 * 16 = (tid % 32) % 8 * 16 := by rw [hdiv]; omega
  have hs0 : 0 ≤ (tid % 32) % 8 * 16 := by omega
  have hs1 : (tid % 32) % 8 * 16 < 4294967296 := by omega
  have hsmod : ((tid % 32) % 8 * 16) % 4294967296 = (tid % 32) % 8 * 16 := Int.emod_eq_of_lt hs0 hs1
  rw [hbmod, hbmod, hrow, hsmod, hsmod, bitvec32_xor_toNat_int hb0 hb1 hs0 hs1]
  have hbaseN : base.toNat =
      2 ^ (4 + 3) * (tid + 128).toNat + 2 ^ 4 * ((tid % 32) % 8).toNat + (4 * copy).toNat := by omega
  have hsN : ((tid % 32) % 8 * 16).toNat = 2 ^ 4 * ((tid % 32) % 8).toNat := by omega
  rw [hbaseN, hsN]
  have hxor := nat_xor_disjoint_field (k := 4) (m := 3)
    (a := (tid + 128).toNat) (s := ((tid % 32) % 8).toNat) (t := ((tid % 32) % 8).toNat)
    (c := (4 * copy).toNat) (by omega) (by omega) (by omega)
  rw [hxor, Nat.xor_self]
  omega

/-- Symbolic unswizzle for buffer 1 (`Write1`, `Write3`, `+16384` / `-16384`), site indices 1–6 (`c = 16 * grp`). -/
theorem bmk_tma_unswizzle_buf1_grp (tid copy grp c : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 128) (hc0 : 0 ≤ copy) (hc1 : copy < 4)
    (hg0 : 0 ≤ grp) (hg1 : grp < 8) (hceq : c = 16 * grp) :
    ((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ)) =
    128 * tid + 16 * grp + 4 * copy := by
  subst hceq
  rw [lane_mask_112 ht0, copy_pack_eq hc0 hc1]
  have htmod : Int.tmod tid 32 = tid % 32 := int_tmod_eq_emod_of_nonneg ht0 (by decide)
  rw [htmod]; clear htmod
  have h1 : (tid / 32) % 4294967296 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have hs0 : 0 ≤ (tid % 32) % 8 * 16 := by omega
  have hs1 : (tid % 32) % 8 * 16 < 4294967296 := by omega
  have hsmod : ((tid % 32) % 8 * 16) % 4294967296 = (tid % 32) % 8 * 16 := Int.emod_eq_of_lt hs0 hs1
  have hg0' : 0 ≤ 16 * grp := by omega
  have hg1' : 16 * grp < 4294967296 := by omega
  have hgmod : (16 * grp) % 4294967296 = 16 * grp := Int.emod_eq_of_lt hg0' hg1'
  rw [h1, h2, hsmod, hgmod, bitvec32_xor_toNat_int hs0 hs1 hg0' hg1']; clear h1 h2 hgmod
  have hsN : ((tid % 32) % 8 * 16).toNat = ((tid % 32) % 8).toNat * 16 := by omega
  have hgN : (16 * grp).toNat = grp.toNat * 16 := by omega
  rw [hsN, hgN]
  have ⟨hinner, hinnerLt⟩ := nat_xor_shift4_lt (s := ((tid % 32) % 8).toNat) (g := grp.toNat) (by omega) (by omega)
  rw [hinner]
  set u : Nat := ((tid % 32) % 8).toNat ^^^ grp.toNat
  set base : ℤ := (tid / 32) * 4096 + tid % 32 * 128 + ((u * 16 : Nat) : ℤ) + 16384 + 4 * copy
  have hb0 : 0 ≤ base := by omega
  have hb1 : base < 4294967296 := by omega
  have hbmod : base % 4294967296 = base := Int.emod_eq_of_lt hb0 hb1
  have hdiv : base / 128 = tid + 128 := by omega
  have hrow : (base / 128) % 8 * 16 = (tid % 32) % 8 * 16 := by rw [hdiv]; omega
  rw [hbmod, hbmod, hrow, hsmod, hsmod, bitvec32_xor_toNat_int hb0 hb1 hs0 hs1]
  have hbaseN : base.toNat =
      2 ^ (4 + 3) * (tid + 128).toNat + 2 ^ 4 * u + (4 * copy).toNat := by omega
  have hsN2 : ((tid % 32) % 8 * 16).toNat = 2 ^ 4 * ((tid % 32) % 8).toNat := by omega
  rw [hbaseN, hsN2]
  have hxor := nat_xor_disjoint_field (k := 4) (m := 3)
    (a := (tid + 128).toNat) (s := u) (t := ((tid % 32) % 8).toNat)
    (c := (4 * copy).toNat) (by omega) hinnerLt (by omega)
  rw [hxor]
  have hcancel : u ^^^ ((tid % 32) % 8).toNat = grp.toNat := by
    dsimp only [u]
    rw [Nat.xor_comm ((tid % 32) % 8).toNat grp.toNat, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hcancel]
  omega

/-- Symbolic unswizzle for buffer 1 (`Write1`, `Write3`, `+16384` / `-16384`), site index 7 (`c = 112`). -/
theorem bmk_tma_unswizzle_buf1_7 (tid copy : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 128) (hc0 : 0 ≤ copy) (hc1 : copy < 4) :
    (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((112 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) + ((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((112 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) + (-16384 : ℤ)) % (4294967296 : ℤ)) =
    128 * tid + 112 + 4 * copy := by
  rw [lane_mask_112 ht0, copy_pack_eq hc0 hc1]
  have htmod : Int.tmod tid 32 = tid % 32 := int_tmod_eq_emod_of_nonneg ht0 (by decide)
  rw [htmod]; clear htmod
  have h1 : (tid / 32) % 4294967296 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have hs0 : 0 ≤ (tid % 32) % 8 * 16 := by omega
  have hs1 : (tid % 32) % 8 * 16 < 4294967296 := by omega
  have hsmod : ((tid % 32) % 8 * 16) % 4294967296 = (tid % 32) % 8 * 16 := Int.emod_eq_of_lt hs0 hs1
  have h112mod : (112 : ℤ) % 4294967296 = 112 := by decide
  rw [h1, h2, hsmod, h112mod, bitvec32_xor_toNat_int hs0 hs1 (by decide) (by decide)]; clear h1 h2 hsmod h112mod
  have hsN : ((tid % 32) % 8 * 16).toNat = ((tid % 32) % 8).toNat * 16 := by omega
  have h112N : (112 : ℤ).toNat = 7 * 16 := by decide
  rw [hsN, h112N]
  have ⟨hinner, hinnerLt⟩ := nat_xor_shift4_lt (s := ((tid % 32) % 8).toNat) (g := 7) (by omega) (by decide)
  rw [hinner]
  have hcomp := nat_xor_complement_7 (s := ((tid % 32) % 8).toNat) (by omega)
  set u : Nat := ((tid % 32) % 8).toNat ^^^ 7
  have hu : (u : ℤ) + (tid % 32) % 8 = 7 := by omega
  set base : ℤ := (tid / 32) * 4096 + tid % 32 * 128 + ((u * 16 : Nat) : ℤ) + 16384 + 4 * copy
  have hb0 : 0 ≤ base := by omega
  have hb1 : base < 4294967296 := by omega
  have hbmod : base % 4294967296 = base := Int.emod_eq_of_lt hb0 hb1
  have hdiv : base / 128 = tid + 128 := by omega
  have hrow : (base / 128) % 8 * 16 = (tid % 32) % 8 * 16 := by rw [hdiv]; omega
  rw [hbmod, hrow]
  omega

/-! ## High-Bit Invariance Under Low-Bit XOR (SM100 B-Operand Swizzle Cancellation) -/

/-- XORing a natural number with a mask `< 2^k` leaves the quotient by `2^k` unchanged. -/
private theorem nat_xor_lt_two_pow_div {a b k : Nat} (hb : b < 2 ^ k) :
    (a ^^^ b) / 2 ^ k = a / 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
  have hbf : b.testBit (i + k) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [hbf, Bool.xor_false]

/-- For `0 ≤ a < 2^32` and `0 ≤ b < 2^k` (with `k ≤ 32`), 32-bit XOR does not change `/ 2^k`. -/
theorem bv32_xor_ediv_two_pow' {a b : ℤ} {k : Nat} (hk : k ≤ 32)
    (ha0 : 0 ≤ a) (ha1 : a < 4294967296)
    (hb0 : 0 ≤ b) (hb1 : b < ((2 ^ k : Nat) : ℤ)) :
    (((BitVec.ofNat 32 a.toNat ^^^
       BitVec.ofNat 32 b.toNat).toNat : ℤ) / ((2 ^ k : Nat) : ℤ)) =
    a / ((2 ^ k : Nat) : ℤ) := by
  have hb32 : b < 4294967296 := by
    have hpow : (2 ^ k : Nat) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
    omega
  rw [bitvec32_xor_toNat_int ha0 ha1 hb0 hb32]
  have hdiv : (((a.toNat ^^^ b.toNat : Nat) : ℤ) / ((2 ^ k : Nat) : ℤ)) =
      (((a.toNat ^^^ b.toNat) / 2 ^ k : Nat) : ℤ) := (Int.natCast_ediv _ _).symm
  rw [hdiv, nat_xor_lt_two_pow_div (by omega)]
  have haDiv : ((a.toNat / 2 ^ k : Nat) : ℤ) = (a.toNat : ℤ) / ((2 ^ k : Nat) : ℤ) :=
    Int.natCast_ediv _ _
  rw [haDiv, Int.toNat_of_nonneg ha0]

/-- 32-bit XOR (stripped form) with a mask `< 128` preserves `/ 128`. -/
theorem bv32_xor_ediv_128 {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 4294967296) (hb0 : 0 ≤ b) (hb1 : b < 128) :
    (((BitVec.ofNat 32 a.toNat ^^^ BitVec.ofNat 32 b.toNat).toNat : ℤ) / (128 : ℤ)) = a / 128 :=
  bv32_xor_ediv_two_pow' (k := 7) (by decide) ha0 ha1 hb0 (by omega)

/-- 32-bit XOR (stripped form) with a mask `< 256` preserves `/ 256`. -/
theorem bv32_xor_ediv_256 {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 4294967296) (hb0 : 0 ≤ b) (hb1 : b < 256) :
    (((BitVec.ofNat 32 a.toNat ^^^ BitVec.ofNat 32 b.toNat).toNat : ℤ) / (256 : ℤ)) = a / 256 :=
  bv32_xor_ediv_two_pow' (k := 8) (by decide) ha0 ha1 hb0 (by omega)

/-- 32-bit XOR (stripped form) with a mask `< 512` preserves `/ 512`. -/
theorem bv32_xor_ediv_512 {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 4294967296) (hb0 : 0 ≤ b) (hb1 : b < 512) :
    (((BitVec.ofNat 32 a.toNat ^^^ BitVec.ofNat 32 b.toNat).toNat : ℤ) / (512 : ℤ)) = a / 512 :=
  bv32_xor_ediv_two_pow' (k := 9) (by decide) ha0 ha1 hb0 (by omega)

/-- 32-bit XOR (stripped form) with a mask `< 128` preserves `(/ 2 % 8192) / 64 = (/ 128) % 128`. -/
theorem bv32_xor_ediv2_emod8192_ediv64 {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 4294967296) (hb0 : 0 ≤ b) (hb1 : b < 128) :
    ((((BitVec.ofNat 32 a.toNat ^^^ BitVec.ofNat 32 b.toNat).toNat : ℤ) / (2 : ℤ)) % (8192 : ℤ)) / (64 : ℤ) =
    (a / 128) % 128 := by
  have h128 := bv32_xor_ediv_128 ha0 ha1 hb0 hb1
  set v : ℤ := ((BitVec.ofNat 32 a.toNat ^^^ BitVec.ofNat 32 b.toNat).toNat : ℤ)
  have hv0 : 0 ≤ v := Int.natCast_nonneg _
  omega

/-- For `0 ≤ a < 2^32` and `0 ≤ b < 2^k` (with `k ≤ 32`), 32-bit XOR does not change `/ 2^k`. -/
theorem bv32_xor_ediv_two_pow {a b : ℤ} {k : Nat} (hk : k ≤ 32)
    (ha0 : 0 ≤ a) (ha1 : a < 4294967296)
    (hb0 : 0 ≤ b) (hb1 : b < ((2 ^ k : Nat) : ℤ)) :
    (((BitVec.ofNat 32 (a % 4294967296).toNat ^^^
       BitVec.ofNat 32 (b % 4294967296).toNat).toNat : ℤ) / ((2 ^ k : Nat) : ℤ)) =
    a / ((2 ^ k : Nat) : ℤ) := by
  have hb32 : b < 4294967296 := by
    have hpow : (2 ^ k : Nat) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
    omega
  rw [Int.emod_eq_of_lt ha0 ha1, Int.emod_eq_of_lt hb0 hb32]
  exact bv32_xor_ediv_two_pow' hk ha0 ha1 hb0 hb1

/-- 32-bit XOR with a mask `< 128` preserves `/ 128`. -/
theorem bv32_xor_emod_ediv_128 {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 4294967296) (hb0 : 0 ≤ b) (hb1 : b < 128) :
    (((BitVec.ofNat 32 (a % 4294967296).toNat ^^^
       BitVec.ofNat 32 (b % 4294967296).toNat).toNat : ℤ) / (128 : ℤ)) = a / 128 :=
  bv32_xor_ediv_two_pow (k := 7) (by decide) ha0 ha1 hb0 (by omega)

/-- 32-bit XOR with a mask `< 256` preserves `/ 256`. -/
theorem bv32_xor_emod_ediv_256 {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 4294967296) (hb0 : 0 ≤ b) (hb1 : b < 256) :
    (((BitVec.ofNat 32 (a % 4294967296).toNat ^^^
       BitVec.ofNat 32 (b % 4294967296).toNat).toNat : ℤ) / (256 : ℤ)) = a / 256 :=
  bv32_xor_ediv_two_pow (k := 8) (by decide) ha0 ha1 hb0 (by omega)

/-- 32-bit XOR with a mask `< 512` preserves `/ 512`. -/
theorem bv32_xor_emod_ediv_512 {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 4294967296) (hb0 : 0 ≤ b) (hb1 : b < 512) :
    (((BitVec.ofNat 32 (a % 4294967296).toNat ^^^
       BitVec.ofNat 32 (b % 4294967296).toNat).toNat : ℤ) / (512 : ℤ)) = a / 512 :=
  bv32_xor_ediv_two_pow (k := 9) (by decide) ha0 ha1 hb0 (by omega)

/-- 32-bit XOR with a mask `< 128` preserves `(/ 2 % 8192) / 64 = (/ 128) % 128`. -/
theorem bv32_xor_emod_ediv2_emod8192_ediv64 {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 4294967296) (hb0 : 0 ≤ b) (hb1 : b < 128) :
    ((((BitVec.ofNat 32 (a % 4294967296).toNat ^^^
        BitVec.ofNat 32 (b % 4294967296).toNat).toNat : ℤ) / (2 : ℤ)) % (8192 : ℤ)) / (64 : ℤ) =
    (a / 128) % 128 := by
  have h128 := bv32_xor_emod_ediv_128 ha0 ha1 hb0 hb1
  set v : ℤ := ((BitVec.ofNat 32 (a % 4294967296).toNat ^^^
      BitVec.ofNat 32 (b % 4294967296).toNat).toNat : ℤ)
  have hv0 : 0 ≤ v := Int.natCast_nonneg _
  omega

/-- Exact K-loop upper bound: under the SM100 grid launch precondition `nctaidX < 2^31`,
`toSigned .w64 (max (min ((p_0 * 8 - j_0 * 8) % 2^32) 8 % 2^32) 1 % 2^32) * 64 = 512`. -/
theorem bmk_k_bound_eq_512 {p_0 j_0 nctaidX : ℤ}
    (hp0 : 0 ≤ p_0) (hj0 : 0 ≤ j_0) (hj1 : j_0 < p_0)
    (hnx : nctaidX = 16 * (((p_0 * 8 + 8) - 1) / 8)) (hnx_hi : nctaidX < 2147483648) :
    toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ))) * (64 : ℤ) = 512 := by
  have hdiff_lo : 8 ≤ p_0 * 8 - j_0 * 8 := by omega
  have hdiff_hi : p_0 * 8 - j_0 * 8 < 4294967296 := by omega
  have hmod1 : (p_0 * 8 - j_0 * 8) % 4294967296 = p_0 * 8 - j_0 * 8 :=
    Int.emod_eq_of_lt (by omega) hdiff_hi
  rw [hmod1]
  have hmin : min (p_0 * 8 - j_0 * 8) 8 = 8 := min_eq_right hdiff_lo
  rw [hmin]
  decide

/-- Upper bound `≤ 512` on the K-loop iteration count, independent of `p_0` bounds. -/
theorem bmk_k_bound_le_512 (p_0 j_0 : ℤ) :
    toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ))) * (64 : ℤ) ≤ 512 := by
  have h0 : 0 ≤ (p_0 * 8 - j_0 * 8) % 4294967296 := Int.emod_nonneg _ (by decide)
  have hm0 : 0 ≤ min ((p_0 * 8 - j_0 * 8) % 4294967296) 8 := le_min h0 (by decide)
  have hm8 : min ((p_0 * 8 - j_0 * 8) % 4294967296) 8 ≤ 8 := min_le_right _ _
  have hmod1 : min ((p_0 * 8 - j_0 * 8) % 4294967296) 8 % 4294967296 =
      min ((p_0 * 8 - j_0 * 8) % 4294967296) 8 := Int.emod_eq_of_lt hm0 (by omega)
  rw [hmod1]
  have hx1 : 1 ≤ max (min ((p_0 * 8 - j_0 * 8) % 4294967296) 8) 1 := le_max_right _ _
  have hx8 : max (min ((p_0 * 8 - j_0 * 8) % 4294967296) 8) 1 ≤ 8 := max_le hm8 (by decide)
  have hmod2 : max (min ((p_0 * 8 - j_0 * 8) % 4294967296) 8) 1 % 4294967296 =
      max (min ((p_0 * 8 - j_0 * 8) % 4294967296) 8) 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod2, toSigned_w64_of_bounds (by omega) (by omega)]
  omega

/-! ## Closed-Form Quotients of SM100 B-Operand Swizzle Base Addresses -/

/-- Form 1 (`/ 256`): `(copy * 128 + j % 64 * 2 + j / 64 % 4 * 16384 + C) / 256`. -/
theorem bmk_b_form1_div_256 {copy j C : ℤ} (hC256 : C % 256 = 0) :
    (copy * 128 + j % 64 * 2 + j / 64 % 4 * 16384 + C) / 256 =
    j / 64 % 4 * 64 + C / 256 + copy / 2 := by omega

/-- Form 1 (`/ 512`): `(copy * 128 + j % 64 * 2 + j / 64 % 4 * 16384 + C) / 512`. -/
theorem bmk_b_form1_div_512 {copy j C : ℤ} (hc0 : 0 ≤ copy) (hc1 : copy < 4)
    (hC512 : C % 512 = 0) :
    (copy * 128 + j % 64 * 2 + j / 64 % 4 * 16384 + C) / 512 =
    j / 64 % 4 * 32 + C / 512 := by omega

/-- Form 1b (`/ 256`): `(copy * 128 + (C + j % 64 * 2 + j / 64 % 4 * 16384)) / 256`. -/
theorem bmk_b_form1b_div_256 {copy j C : ℤ} (hC256 : C % 256 = 0) :
    (copy * 128 + (C + j % 64 * 2 + j / 64 % 4 * 16384)) / 256 =
    j / 64 % 4 * 64 + C / 256 + copy / 2 := by omega

/-- Form 1b (`/ 512`): `(copy * 128 + (C + j % 64 * 2 + j / 64 % 4 * 16384)) / 512`. -/
theorem bmk_b_form1b_div_512 {copy j C : ℤ} (hc0 : 0 ≤ copy) (hc1 : copy < 4)
    (hC512 : C % 512 = 0) :
    (copy * 128 + (C + j % 64 * 2 + j / 64 % 4 * 16384)) / 512 =
    j / 64 % 4 * 32 + C / 512 := by omega

/-- Form 2 (`/ 128`): `(j % 64 * 2 + (j / 64 % 4 * 128 + copy + R) * 128) / 128`. -/
theorem bmk_b_form2_div_128 {copy j R : ℤ} :
    (j % 64 * 2 + (j / 64 % 4 * 128 + copy + R) * 128) / 128 =
    j / 64 % 4 * 128 + copy + R := by omega

/-- Form 2 (`/ 256`): `(j % 64 * 2 + (j / 64 % 4 * 128 + copy + R) * 128) / 256`. -/
theorem bmk_b_form2_div_256 {copy j R : ℤ} (hR2 : R % 2 = 0) :
    (j % 64 * 2 + (j / 64 % 4 * 128 + copy + R) * 128) / 256 =
    j / 64 % 4 * 64 + R / 2 + copy / 2 := by omega

/-- Form 2 (`/ 512`): `(j % 64 * 2 + (j / 64 % 4 * 128 + copy + R) * 128) / 512`. -/
theorem bmk_b_form2_div_512 {copy j R : ℤ} (hc0 : 0 ≤ copy) (hc1 : copy < 4)
    (hR4 : R % 4 = 0) :
    (j % 64 * 2 + (j / 64 % 4 * 128 + copy + R) * 128) / 512 =
    j / 64 % 4 * 32 + R / 4 := by omega

/-- Combined `/ 256` quotient for `obl_join_*` directly from the 32-bit XOR form. -/
theorem bmk_bv_b_div_256 (copy j C : ℤ)
    (hc0 : 0 ≤ copy) (hc1 : copy < 4) (hj0 : 0 ≤ j) (hj1 : j < 512)
    (hC0 : 0 ≤ C) (hC1 : C < 200000) (hC256 : C % 256 = 0) :
    (((BitVec.ofNat 32 (((((((((copy) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j) % (64 : ℤ)) * (2 : ℤ))) + ((((((j) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + C)) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ) / (256 : ℤ) =
    j / 64 % 4 * 64 + C / 256 + copy / 2 := by
  rw [bv32_xor_emod_ediv_256 (by omega) (by omega) (by omega) (by omega)]
  simp (config := { zeta := false }) (discharger := omega) only [Int.emod_eq_of_lt]
  exact bmk_b_form1_div_256 hC256

/-- Combined `/ 512` quotient for `obl_join_*` directly from the 32-bit XOR form. -/
theorem bmk_bv_b_div_512 (copy j C : ℤ)
    (hc0 : 0 ≤ copy) (hc1 : copy < 4) (hj0 : 0 ≤ j) (hj1 : j < 512)
    (hC0 : 0 ≤ C) (hC1 : C < 200000) (hC512 : C % 512 = 0) :
    (((BitVec.ofNat 32 (((((((((copy) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j) % (64 : ℤ)) * (2 : ℤ))) + ((((((j) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + C)) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ) / (512 : ℤ) =
    j / 64 % 4 * 32 + C / 512 := by
  rw [bv32_xor_emod_ediv_512 (by omega) (by omega) (by omega) (by omega)]
  simp (config := { zeta := false }) (discharger := omega) only [Int.emod_eq_of_lt]
  exact bmk_b_form1_div_512 hc0 hc1 hC512

/-- Unrolled `e_input_b * e_input_a` congruence helper for SM100 `stage_k_*` steps. -/
theorem bmk_mul_b_a_congr {fB fA : List ℤ → ℝ} {a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : ℤ}
    (hb0 : a0 = b0) (hb1 : a1 = b1) (hb2 : a2 = b2)
    (ha0 : c0 = d0) (ha1 : c1 = d1) (ha2 : c2 = d2) :
    fB [a0, a1, a2] * fA [c0, c1, c2] = fB [b0, b1, b2] * fA [d0, d1, d2] := by
  subst hb0; subst hb1; subst hb2; subst ha0; subst ha1; subst ha2; rfl

/-- Commuted `e_input_a * e_input_b = e_input_b * e_input_a` congruence helper for `stage_k_0`. -/
theorem bmk_mul_a_b_comm_congr {fA fB : List ℤ → ℝ} {c0 c1 c2 d0 d1 d2 a0 a1 a2 b0 b1 b2 : ℤ}
    (ha0 : c0 = d0) (ha1 : c1 = d1) (ha2 : c2 = d2)
    (hb0 : a0 = b0) (hb1 : a1 = b1) (hb2 : a2 = b2) :
    fA [c0, c1, c2] * fB [a0, a1, a2] = fB [b0, b1, b2] * fA [d0, d1, d2] := by
  subst ha0; subst ha1; subst ha2; subst hb0; subst hb1; subst hb2; exact mul_comm _ _

/-- `e_state` 2D index congruence helper. -/
theorem bmk_state_congr {fS : List ℤ → ℝ} {r1 r2 c1 c2 : ℤ} (hr : r1 = r2) (hc : c1 = c2) :
    fS [r1, c1] = fS [r2, c2] := by
  subst hr; subst hc; rfl

/-- Exact equality `max (min _ 8 % 2^32) 1 % 2^32 * 64 = toSigned .w64 (...) * 64` for `stage_k_0`. -/
theorem bmk_k_bound_toSigned (p_0 j_0 : ℤ) :
    (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)) * (64 : ℤ)) =
    toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ))) * (64 : ℤ) := by
  have h0 : 0 ≤ (p_0 * 8 - j_0 * 8) % 4294967296 := Int.emod_nonneg _ (by decide)
  have hm0 : 0 ≤ min ((p_0 * 8 - j_0 * 8) % 4294967296) 8 := le_min h0 (by decide)
  have hm8 : min ((p_0 * 8 - j_0 * 8) % 4294967296) 8 ≤ 8 := min_le_right _ _
  have hmod1 : min ((p_0 * 8 - j_0 * 8) % 4294967296) 8 % 4294967296 =
      min ((p_0 * 8 - j_0 * 8) % 4294967296) 8 := Int.emod_eq_of_lt hm0 (by omega)
  rw [hmod1]
  have hx1 : 1 ≤ max (min ((p_0 * 8 - j_0 * 8) % 4294967296) 8) 1 := le_max_right _ _
  have hx8 : max (min ((p_0 * 8 - j_0 * 8) % 4294967296) 8) 1 ≤ 8 := max_le hm8 (by decide)
  have hmod2 : max (min ((p_0 * 8 - j_0 * 8) % 4294967296) 8) 1 % 4294967296 =
      max (min ((p_0 * 8 - j_0 * 8) % 4294967296) 8) 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod2, toSigned_w64_of_bounds (by omega) (by omega)]

/-- Close an SM100 B-operand swizzled index equality by stripping in-range moduli,
eliminating low-mask 32-bit XORs, applying closed-form `/128`, `/256`, `/512` quotients, and `omega`. -/
macro "bmk_close_b_idx" : tactic =>
  `(tactic| (
    try simp (config := { zeta := false }) (discharger := omega) only
      [Int.emod_eq_of_lt]
    try simp (config := { zeta := false }) (discharger := omega) only
      [bv32_xor_ediv2_emod8192_ediv64, bv32_xor_ediv_128,
       bv32_xor_ediv_256, bv32_xor_ediv_512]
    try simp (config := { zeta := false }) (discharger := omega) only
      [bmk_b_form1_div_256, bmk_b_form1_div_512,
       bmk_b_form1b_div_256, bmk_b_form1b_div_512,
       bmk_b_form2_div_128, bmk_b_form2_div_256, bmk_b_form2_div_512]
    all_goals omega))

end DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Functional.Common
