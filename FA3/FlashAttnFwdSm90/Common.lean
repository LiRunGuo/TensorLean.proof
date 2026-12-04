import Reconstruct.StructuralReplay
import Reconstruct.StructuralTactic
import Reconstruct.SummaryTactic
import CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90

/-! ProofCore-only 5D TMA, persistent tile scheduler, and LSE thread-row lemmas for `FA-3/FlashAttnFwdSm90`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace FA_3.FlashAttnFwdSm90.Common

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay

/-- General 5D TMA descriptor facts parameterized by element width (`w16` for bf16/fp16, `w8` for e4m3). -/
structure TMap5FactsW {𝕜 : Type} (L : Launch 𝕜) (elemW : Width) (off d0 d1 d2 d3 d4 : Nat)
    (m : TensorMap) (s0 s1 s2 s3 : Nat) : Prop where
  htmap : L.tmaps off = some m
  helem : m.elem = elemW
  hdims : m.dims = [d0, d1, d2, d3, d4]
  hbase : m.base < 2 ^ 64
  hstr  : m.strides = [s0, s1, s2, s3]
  hs0m  : s0 % 16 = 0
  hs0   : s0 < 2 ^ 40
  hs1m  : s1 % 16 = 0
  hs1   : s1 < 2 ^ 40
  hs2m  : s2 % 16 = 0
  hs2   : s2 < 2 ^ 40
  hs3m  : s3 % 16 = 0
  hs3   : s3 < 2 ^ 40

theorem extract_tmap5W_of_box5 {𝕜 : Type} {L : Launch 𝕜} (hT : TmaMapsFit L)
    {elemW : Width} {off d0 d1 d2 d3 d4 : Nat} {m : TensorMap}
    (hm : L.tmaps off = some m) (helem : m.elem = elemW) (hbox : m.box.length = 5)
    (hd0 : m.dims[0]? = some d0) (hd1 : m.dims[1]? = some d1)
    (hd2 : m.dims[2]? = some d2) (hd3 : m.dims[3]? = some d3) (hd4 : m.dims[4]? = some d4) :
    ∃ s0 s1 s2 s3, TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3 := by
  have hmw := hT off m hm
  have hwf := hmw.1
  have hdlen : m.dims.length = 5 := by
    unfold TensorMap.wellFormed at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    omega
  have hdims : m.dims = [d0, d1, d2, d3, d4] := by
    cases hd : m.dims with
    | nil => simp [hd] at hdlen
    | cons a0 r1 =>
      cases r1 with
      | nil => simp [hd] at hdlen
      | cons a1 r2 =>
        cases r2 with
        | nil => simp [hd] at hdlen
        | cons a2 r3 =>
          cases r3 with
          | nil => simp [hd] at hdlen
          | cons a3 r4 =>
            cases r4 with
            | nil => simp [hd] at hdlen
            | cons a4 r5 =>
              cases r5 with
              | nil =>
                simp only [hd, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hd0 hd1 hd2 hd3 hd4
                rw [hd0, hd1, hd2, hd3, hd4]
              | cons _ _ => simp [hd] at hdlen
  obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
  rw [hdims] at hslen
  cases hs : m.strides with
  | nil => simp [hs] at hslen
  | cons s0 r1 =>
    cases r1 with
    | nil => simp [hs] at hslen
    | cons s1 r2 =>
      cases r2 with
      | nil => simp [hs] at hslen
      | cons s2 r3 =>
        cases r3 with
        | nil => simp [hs] at hslen
        | cons s3 r4 =>
          cases r4 with
          | nil =>
            have f0 := hsf s0 (by simp [hs])
            have f1 := hsf s1 (by simp [hs])
            have f2 := hsf s2 (by simp [hs])
            have f3 := hsf s3 (by simp [hs])
            exact ⟨s0, s1, s2, s3, ⟨hm, helem, hdims, hmw.2.1, hs, f0.1, f0.2, f1.1, f1.2, f2.1, f2.2, f3.1, f3.2⟩⟩
          | cons _ _ => simp [hs] at hslen

section TMap5Eval
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem TMap5FactsW.eval_base {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 d4 : Nat}
    {m : TensorMap} {s0 s1 s2 s3 : Nat} (tm : TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapBase off) = launchEnv L (.tmapBase off)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapBase off)) = some (m.base : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap]

theorem TMap5FactsW.eval_dim0 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 d4 : Nat}
    {m : TensorMap} {s0 s1 s2 s3 : Nat} (tm : TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapDim off 0) = launchEnv L (.tmapDim off 0)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapDim off 0)) = some (d0 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hdims]

theorem TMap5FactsW.eval_dim1 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 d4 : Nat}
    {m : TensorMap} {s0 s1 s2 s3 : Nat} (tm : TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapDim off 1) = launchEnv L (.tmapDim off 1)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapDim off 1)) = some (d1 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hdims]

theorem TMap5FactsW.eval_dim2 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 d4 : Nat}
    {m : TensorMap} {s0 s1 s2 s3 : Nat} (tm : TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapDim off 2) = launchEnv L (.tmapDim off 2)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapDim off 2)) = some (d2 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hdims]

theorem TMap5FactsW.eval_dim3 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 d4 : Nat}
    {m : TensorMap} {s0 s1 s2 s3 : Nat} (tm : TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapDim off 3) = launchEnv L (.tmapDim off 3)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapDim off 3)) = some (d3 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hdims]

theorem TMap5FactsW.eval_dim4 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 d4 : Nat}
    {m : TensorMap} {s0 s1 s2 s3 : Nat} (tm : TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapDim off 4) = launchEnv L (.tmapDim off 4)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapDim off 4)) = some (d4 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hdims]

theorem TMap5FactsW.eval_stride1 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 d4 : Nat}
    {m : TensorMap} {s0 s1 s2 s3 : Nat} (tm : TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapStride off 1) = launchEnv L (.tmapStride off 1)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapStride off 1)) = some (s0 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hstr]

theorem TMap5FactsW.eval_stride2 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 d4 : Nat}
    {m : TensorMap} {s0 s1 s2 s3 : Nat} (tm : TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapStride off 2) = launchEnv L (.tmapStride off 2)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapStride off 2)) = some (s1 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hstr]

theorem TMap5FactsW.eval_stride3 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 d4 : Nat}
    {m : TensorMap} {s0 s1 s2 s3 : Nat} (tm : TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapStride off 3) = launchEnv L (.tmapStride off 3)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapStride off 3)) = some (s2 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hstr]

theorem TMap5FactsW.eval_stride4 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 d4 : Nat}
    {m : TensorMap} {s0 s1 s2 s3 : Nat} (tm : TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapStride off 4) = launchEnv L (.tmapStride off 4)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapStride off 4)) = some (s3 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hstr]

end TMap5Eval

theorem mod64_tma5_zero4_addr (bytes base c0 c1 c2 c3 s0 s1 s2 s3 : ℤ)
    (hs0 : s0 % bytes = 0) (hs1 : s1 % bytes = 0) (hs2 : s2 % bytes = 0) :
    (base + c0 * bytes + c1 * (s0 / bytes * bytes) + c2 * (s1 / bytes * bytes) +
      c3 * (s2 / bytes * bytes) + 0 * (s3 / bytes * bytes)) % 2 ^ 64 =
      (base + (c3 * (s2 / bytes) + c1 * (s0 / bytes) + c2 * (s1 / bytes) + c0) * bytes) % 2 ^ 64 := by
  congr 1
  have h0 : s0 / bytes * bytes = s0 := by
    have := Int.emod_add_mul_ediv s0 bytes; rw [hs0, zero_add, mul_comm] at this; exact this
  have h1 : s1 / bytes * bytes = s1 := by
    have := Int.emod_add_mul_ediv s1 bytes; rw [hs1, zero_add, mul_comm] at this; exact this
  have h2 : s2 / bytes * bytes = s2 := by
    have := Int.emod_add_mul_ediv s2 bytes; rw [hs2, zero_add, mul_comm] at this; exact this
  linarith

/-- Static persistent scheduler bijection: `(b, h, m)` ↔ `(cid, iter)` with `idx = cid + iter * G < M * H * B`. -/
theorem persistent_tile_encode {M H B G b h m : ℤ}
    (hM : 0 < M) (hH : 0 < H) (hB : 0 < B) (hG : 0 < G)
    (hb : 0 ≤ b ∧ b < B) (hh : 0 ≤ h ∧ h < H) (hm : 0 ≤ m ∧ m < M) :
    let idx := (b * H + h) * M + m
    0 ≤ idx ∧ idx < M * H * B ∧
    idx % M = m ∧ idx / M % H = h ∧ idx / M / H = b ∧
    0 ≤ idx % G ∧ idx % G < G ∧ 0 ≤ idx / G ∧ idx % G + (idx / G) * G = idx := by
  dsimp only
  have hbh0 : 0 ≤ b * H + h := by nlinarith
  have hbh_lt : b * H + h < B * H := by nlinarith
  have hidx0 : 0 ≤ (b * H + h) * M + m := by nlinarith
  have hidx_lt : (b * H + h) * M + m < M * H * B := by nlinarith
  have hmodM : ((b * H + h) * M + m) % M = m := by
    rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hm.1 hm.2]
  have hdivM : ((b * H + h) * M + m) / M = b * H + h := by
    rw [Int.mul_add_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hm.1 hm.2, add_zero]
  have hmodH : (b * H + h) % H = h := by
    rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hh.1 hh.2]
  have hdivH : (b * H + h) / H = b := by
    rw [Int.mul_add_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hh.1 hh.2, add_zero]
  refine ⟨hidx0, hidx_lt, hmodM, by rw [hdivM, hmodH], by rw [hdivM, hdivH],
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hG, Int.ediv_nonneg hidx0 (by omega), ?_⟩
  have := Int.emod_add_mul_ediv ((b * H + h) * M + m) G
  linarith

theorem persistent_tile_decode {M H B idx : ℤ} (hM : 0 < M) (hH : 0 < H)
    (hidx0 : 0 ≤ idx) (hidx_lt : idx < M * H * B) :
    0 ≤ idx % M ∧ idx % M < M ∧
    0 ≤ idx / M % H ∧ idx / M % H < H ∧
    0 ≤ idx / M / H ∧ idx / M / H < B ∧
    (idx / M / H * H + idx / M % H) * M + idx % M = idx := by
  have hq0 : 0 ≤ idx / M := Int.ediv_nonneg hidx0 (by omega)
  have hq_lt : idx / M < H * B := by
    have h1 := Int.emod_add_mul_ediv idx M
    have h2 := Int.emod_nonneg idx (by omega : M ≠ 0)
    nlinarith
  have hb0 : 0 ≤ idx / M / H := Int.ediv_nonneg hq0 (by omega)
  have hb_lt : idx / M / H < B := by
    have h1 := Int.emod_add_mul_ediv (idx / M) H
    have h2 := Int.emod_nonneg (idx / M) (by omega : H ≠ 0)
    nlinarith
  have hre1 := Int.emod_add_mul_ediv idx M
  have hre2 := Int.emod_add_mul_ediv (idx / M) H
  refine ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM,
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hH, hb0, hb_lt, ?_⟩
  nlinarith

theorem persistent_tile_inj {M H G c1 it1 c2 it2 : ℤ}
    (hM : 0 < M) (hH : 0 < H) (hG : 0 < G)
    (hc1 : 0 ≤ c1 ∧ c1 < G) (hc2 : 0 ≤ c2 ∧ c2 < G)
    (h1 : (c1 + it1 * G) % M = (c2 + it2 * G) % M)
    (h2 : (c1 + it1 * G) / M % H = (c2 + it2 * G) / M % H)
    (h3 : (c1 + it1 * G) / M / H = (c2 + it2 * G) / M / H) :
    c1 = c2 ∧ it1 = it2 := by
  have heq1 := Int.emod_add_mul_ediv (c1 + it1 * G) M
  have heq2 := Int.emod_add_mul_ediv (c2 + it2 * G) M
  have hq1 := Int.emod_add_mul_ediv ((c1 + it1 * G) / M) H
  have hq2 := Int.emod_add_mul_ediv ((c2 + it2 * G) / M) H
  have hq_eq : (c1 + it1 * G) / M = (c2 + it2 * G) / M := by rw [← hq1, ← hq2, h2, h3]
  have hidx : c1 + it1 * G = c2 + it2 * G := by rw [← heq1, ← heq2, h1, hq_eq]
  have hit : it1 = it2 := by nlinarith
  exact ⟨by nlinarith, hit⟩

/-- Persistent loop trips formula: `iter < max 0 ((total - (cid + G) + (G - 1)) / G) + 1 ↔ cid + iter * G < total`. -/
theorem persistent_trips_iff {total cid G iter : ℤ}
    (hG : 0 < G) (hcid0 : 0 ≤ cid) (hcid_lt : cid < total) (hiter0 : 0 ≤ iter) :
    iter < max 0 ((total - (cid + G) + (G - 1)) / G) + 1 ↔ cid + iter * G < total := by
  have hrem := Int.emod_add_mul_ediv (total - (cid + G) + (G - 1)) G
  have hr0 := Int.emod_nonneg (total - (cid + G) + (G - 1)) (by omega : G ≠ 0)
  have hrlt := Int.emod_lt_of_pos (total - (cid + G) + (G - 1)) hG
  constructor
  · intro h
    by_cases h0 : (total - (cid + G) + (G - 1)) / G ≤ 0
    · have hm : max 0 ((total - (cid + G) + (G - 1)) / G) = 0 := max_eq_left h0
      rw [hm] at h
      have hit0 : iter = 0 := by omega
      subst hit0; linarith
    · have hm : max 0 ((total - (cid + G) + (G - 1)) / G) = (total - (cid + G) + (G - 1)) / G := max_eq_right (by omega)
      rw [hm] at h
      nlinarith
  · intro h
    by_cases hit0 : iter = 0
    · subst hit0; have := le_max_left 0 ((total - (cid + G) + (G - 1)) / G); omega
    · have hq : iter ≤ (total - (cid + G) + (G - 1)) / G := by nlinarith
      have := le_max_right 0 ((total - (cid + G) + (G - 1)) / G)
      omega

/-- LSE row within 128-row tile written by MMA thread `t ∈ [128, 384)` with `t % 4 = 0`. -/
def lseRowOfThread (t : ℤ) (hi : Bool) : ℤ :=
  (t - 128) % 128 / 4 % 8 + (t - 128) % 128 / 32 * 16 + (t - 128) / 128 * 64 + if hi then 8 else 0

theorem lseRowOfThread_range {t : ℤ} {hi : Bool} (ht0 : 128 ≤ t) (ht1 : t < 384) :
    0 ≤ lseRowOfThread t hi ∧ lseRowOfThread t hi < 128 := by
  unfold lseRowOfThread; cases hi <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem lseRowOfThread_inj {t1 t2 : ℤ} {hi1 hi2 : Bool}
    (ht1 : 128 ≤ t1 ∧ t1 < 384 ∧ t1 % 4 = 0)
    (ht2 : 128 ≤ t2 ∧ t2 < 384 ∧ t2 % 4 = 0)
    (heq : lseRowOfThread t1 hi1 = lseRowOfThread t2 hi2) :
    t1 = t2 ∧ hi1 = hi2 := by
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℤ, t1 = 128 + 4 * k1 := ⟨(t1 - 128) / 4, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k2 : ℤ, t2 = 128 + 4 * k2 := ⟨(t2 - 128) / 4, by omega⟩
  subst hk1; subst hk2
  have he1 : (128 + 4 * k1 - 128) % 128 / 4 % 8 = k1 % 8 ∧
      (128 + 4 * k1 - 128) % 128 / 32 = k1 % 32 / 8 ∧
      (128 + 4 * k1 - 128) / 128 = k1 / 32 := by omega
  have he2 : (128 + 4 * k2 - 128) % 128 / 4 % 8 = k2 % 8 ∧
      (128 + 4 * k2 - 128) % 128 / 32 = k2 % 32 / 8 ∧
      (128 + 4 * k2 - 128) / 128 = k2 / 32 := by omega
  unfold lseRowOfThread at heq
  rw [he1.1, he1.2.1, he1.2.2, he2.1, he2.2.1, he2.2.2] at heq
  clear he1 he2
  have hk1_r : 0 ≤ k1 ∧ k1 < 64 := by omega
  have hk2_r : 0 ≤ k2 ∧ k2 < 64 := by omega
  have hq1 : k1 = 32 * (k1 / 32) + 8 * (k1 % 32 / 8) + k1 % 8 := by omega
  have hq2 : k2 = 32 * (k2 / 32) + 8 * (k2 % 32 / 8) + k2 % 8 := by omega
  have hb1 : 0 ≤ k1 % 8 ∧ k1 % 8 < 8 ∧ 0 ≤ k1 % 32 / 8 ∧ k1 % 32 / 8 < 4 ∧ 0 ≤ k1 / 32 ∧ k1 / 32 < 2 := by omega
  have hb2 : 0 ≤ k2 % 8 ∧ k2 % 8 < 8 ∧ 0 ≤ k2 % 32 / 8 ∧ k2 % 32 / 8 < 4 ∧ 0 ≤ k2 / 32 ∧ k2 / 32 < 2 := by omega
  generalize k1 % 8 = a1, k1 % 32 / 8 = b1, k1 / 32 = c1, k2 % 8 = a2, k2 % 32 / 8 = b2, k2 / 32 = c2 at heq hq1 hq2 hb1 hb2
  cases hi1 <;> cases hi2 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at heq
  · exact ⟨by omega, rfl⟩
  · omega
  · omega
  · exact ⟨by omega, rfl⟩

theorem lseRowOfThread_surj {r : ℤ} (hr0 : 0 ≤ r) (hr1 : r < 128) :
    let t := 128 + r / 64 * 128 + r % 64 / 16 * 32 + r % 8 * 4
    let hi := decide (r % 16 ≥ 8)
    128 ≤ t ∧ t < 384 ∧ t % 4 = 0 ∧ lseRowOfThread t hi = r := by
  dsimp only [lseRowOfThread]
  by_cases h : r % 16 ≥ 8
  · simp only [decide_eq_true_eq.mpr h, ite_true]; omega
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false]; omega

/-- Signed 32-bit compiler magic division by 176 (`mul.hi.s32 x, 780903145 >> 5`). -/
theorem magic_div176 {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    (x * 780903145 / 2 ^ 32) / 32 = x / 176 := by
  have h1 : x * 780903145 / 2 ^ 32 / 32 = x * 780903145 / 2 ^ 37 := by omega
  rw [h1]; omega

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
      have h2 : (1 : ℤ) ≤ 2 ^ (sn + 1) := by exact one_le_pow₀ (by norm_num)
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

def EvalTrue {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (b : Binding) (ps : List Param) (L : Launch 𝕜) (M : Mem 𝕜)
    (e : Spec.Layout.Expr) : Prop :=
  ∃ z : ℤ, (eval b ps L M e).bind Spec.Lowering.SrcValue.toInt = some z ∧ z ≠ 0

theorem evalTrue_of_eq_one {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e : Spec.Layout.Expr} (h : eval b ps L M e = some (.int 1)) : EvalTrue b ps L M e :=
  ⟨1, by simp [h, Spec.Lowering.SrcValue.toInt], one_ne_zero⟩

theorem evalTrue_and {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e1 e2 : Spec.Layout.Expr} (h : EvalTrue b ps L M (.and e1 e2)) :
    EvalTrue b ps L M e1 ∧ EvalTrue b ps L M e2 := by
  obtain ⟨z, he, hz⟩ := h
  dsimp only [Spec.Lowering.eval] at he
  cases h1 : eval b ps L M e1 with
  | none => simp [h1] at he
  | some v1 =>
    rw [h1] at he
    cases ht1 : v1.toInt with
    | none => simp [ht1] at he
    | some z1 =>
      simp only [Option.bind_eq_bind, Option.bind_some, ht1] at he
      by_cases h10 : z1 = 0
      · simp [h10, Spec.Lowering.SrcValue.toInt] at he; exact absurd he.symm hz
      · simp only [h10, ite_false] at he
        cases h2 : eval b ps L M e2 with
        | none => simp [h2] at he
        | some v2 =>
          rw [h2] at he
          cases ht2 : v2.toInt with
          | none => simp [ht2] at he
          | some z2 =>
            simp only [Option.bind_eq_bind, Option.bind_some, ht2] at he
            by_cases h20 : z2 = 0
            · simp [h20, Spec.Lowering.SrcValue.toInt] at he; exact absurd he.symm hz
            · exact ⟨⟨z1, by simp [h1, ht1], h10⟩, ⟨z2, by simp [h2, ht2], h20⟩⟩

theorem evalTrue_eq_int {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e1 e2 : Spec.Layout.Expr} (h : EvalTrue b ps L M (.eq e1 e2)) :
    ∃ a : ℤ, (eval b ps L M e1).bind Spec.Lowering.SrcValue.toInt = some a ∧
      (eval b ps L M e2).bind Spec.Lowering.SrcValue.toInt = some a := by
  obtain ⟨z, he, hz⟩ := h
  dsimp only [Spec.Lowering.eval, Spec.Lowering.intOp] at he
  cases h1 : eval b ps L M e1 with
  | none => simp [h1] at he
  | some v1 =>
    cases h2 : eval b ps L M e2 with
    | none => simp [h1, h2] at he
    | some v2 =>
      rw [h1, h2] at he
      cases ht1 : v1.toInt with
      | none => simp [ht1] at he
      | some a1 =>
        cases ht2 : v2.toInt with
        | none => simp [ht1, ht2] at he
        | some a2 =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, ht1, ht2] at he
          by_cases ha : a1 = a2
          · exact ⟨a1, by simp [h1, ht1], by simp [h2, ht2, ha]⟩
          · simp [ha, Spec.Lowering.SrcValue.toInt] at he; exact absurd he.symm hz

theorem evalTrue_lt_of_ints {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e1 e2 : Spec.Layout.Expr} {a1 a2 : ℤ}
    (h1 : (eval b ps L M e1).bind Spec.Lowering.SrcValue.toInt = some a1)
    (h2 : (eval b ps L M e2).bind Spec.Lowering.SrcValue.toInt = some a2)
    (h : EvalTrue b ps L M (.lt e1 e2)) : a1 < a2 := by
  obtain ⟨z, he, hz⟩ := h
  dsimp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp] at he
  cases hv1 : eval b ps L M e1 with
  | none => simp [hv1] at h1
  | some v1 =>
    cases hv2 : eval b ps L M e2 with
    | none => simp [hv2] at h2
    | some v2 =>
      rw [hv1] at h1 he; rw [hv2] at h2 he
      simp only [Option.bind_some] at h1 h2
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, h1, h2] at he
      by_cases ha : a1 < a2
      · exact ha
      · simp [ha, Spec.Lowering.SrcValue.toInt] at he; exact absurd he.symm hz

theorem evalTrue_le_of_ints {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e1 e2 : Spec.Layout.Expr} {a1 a2 : ℤ}
    (h1 : (eval b ps L M e1).bind Spec.Lowering.SrcValue.toInt = some a1)
    (h2 : (eval b ps L M e2).bind Spec.Lowering.SrcValue.toInt = some a2)
    (h : EvalTrue b ps L M (.le e1 e2)) : a1 ≤ a2 := by
  obtain ⟨z, he, hz⟩ := h
  dsimp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp] at he
  cases hv1 : eval b ps L M e1 with
  | none => simp [hv1] at h1
  | some v1 =>
    cases hv2 : eval b ps L M e2 with
    | none => simp [hv2] at h2
    | some v2 =>
      rw [hv1] at h1 he; rw [hv2] at h2 he
      simp only [Option.bind_some] at h1 h2
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, h1, h2] at he
      by_cases ha : a1 ≤ a2
      · exact ha
      · simp [ha, Spec.Lowering.SrcValue.toInt] at he; exact absurd he.symm hz

theorem evalTrue_ite_false {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {c e1 e2 : Spec.Layout.Expr}
    (hc : (eval b ps L M c).bind Spec.Lowering.SrcValue.toInt = some 0)
    (h : EvalTrue b ps L M (.ite c e1 e2)) : EvalTrue b ps L M e2 := by
  obtain ⟨z, he, hz⟩ := h
  dsimp only [Spec.Lowering.eval] at he
  cases h1 : eval b ps L M c with
  | none => simp [h1] at hc
  | some vc =>
    rw [h1] at hc he
    cases vc <;> simp [Spec.Lowering.SrcValue.toInt] at hc
    · subst hc
      simp only [Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, ite_false] at he
      exact ⟨z, he, hz⟩
    · subst hc
      simp only [Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, ite_false] at he
      exact ⟨z, he, hz⟩

theorem evalTrue_ite_true {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {c e1 e2 : Spec.Layout.Expr} {v : ℤ}
    (hc : (eval b ps L M c).bind Spec.Lowering.SrcValue.toInt = some v) (hv : v ≠ 0)
    (h : EvalTrue b ps L M (.ite c e1 e2)) : EvalTrue b ps L M e1 := by
  obtain ⟨z, he, hz⟩ := h
  dsimp only [Spec.Lowering.eval] at he
  cases h1 : eval b ps L M c with
  | none => simp [h1] at hc
  | some vc =>
    rw [h1] at hc he
    cases vc <;> simp [Spec.Lowering.SrcValue.toInt] at hc
    · subst hc
      simp only [Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, ne_eq, hv, not_false_eq_true, ite_true] at he
      exact ⟨z, he, hz⟩
    · subst hc
      simp only [Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, ne_eq, hv, not_false_eq_true, ite_true] at he
      exact ⟨z, he, hz⟩

theorem evalTrue_fastDivmod {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {x : String} {d m s : ℤ}
    (hd : eval b ps L M (.var (x ++ ".divisor")) = some (.int d))
    (hm : eval b ps L M (.var (x ++ ".multiplier")) = some (.int m))
    (hs : eval b ps L M (.var (x ++ ".shift_right")) = some (.int s))
    (hs0 : 0 ≤ s)
    (h : EvalTrue b ps L M (Spec.Layout.Expr.fastDivmod (.var x))) :
    ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < d →
      (if d = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / d := by
  intro n hn0 hn1 hd_pos
  by_cases hd1 : d = 1
  · simp [hd1]
  · simp only [hd1, ite_false]
    dsimp only [Spec.Layout.Expr.fastDivmod] at h
    have hvd : srcVar b ps L (x ++ ".divisor") = some (.int d) := hd
    have hvs : srcVar b ps L (x ++ ".shift_right") = some (.int s) := hs
    have hle0 : (eval b ps L M (.le (.var (x ++ ".divisor")) 1)).bind Spec.Lowering.SrcValue.toInt = some 0 := by
      have : ¬(d ≤ 1) := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        hvd, this, Spec.Lowering.SrcValue.toInt]
    have hbranch := evalTrue_ite_false hle0 h
    obtain ⟨hbounds, hmeq⟩ := evalTrue_and hbranch
    obtain ⟨_, hdle⟩ := evalTrue_and hbounds
    have hpow_s1 : (eval b ps L M (.pow 2 (.add (.var (x ++ ".shift_right")) 1))).bind
        Spec.Lowering.SrcValue.toInt = some (2 ^ (s.toNat + 1)) := by
      have hs1 : 0 ≤ s + 1 := by omega
      have hnat : (s + 1).toNat = s.toNat + 1 := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, hvs, hs1, hnat, Spec.Lowering.SrcValue.toInt]
    have hd_le_pow : d ≤ 2 ^ (s.toNat + 1) :=
      evalTrue_le_of_ints (by simp [hd, Spec.Lowering.SrcValue.toInt]) hpow_s1 hdle
    have hm_rhs : (eval b ps L M (.div (.sub (.add (.pow 2 (.add 32 (.var (x ++ ".shift_right"))))
        (.var (x ++ ".divisor"))) 1) (.var (x ++ ".divisor")))).bind Spec.Lowering.SrcValue.toInt =
        some ((2 ^ (32 + s.toNat) + d - 1) / d) := by
      have hs32 : 0 ≤ 32 + s := by omega
      have hnat : (32 + s).toNat = 32 + s.toNat := by omega
      have hdnz : d ≠ 0 := by omega
      have hnn : 0 ≤ (2 : ℤ) ^ (32 + s.toNat) + d - 1 := by
        have : (1 : ℤ) ≤ 2 ^ (32 + s.toNat) := one_le_pow₀ (by norm_num)
        omega
      have htdiv : (2 ^ (32 + s.toNat) + d - 1 : ℤ).tdiv d = (2 ^ (32 + s.toNat) + d - 1) / d :=
        Int.tdiv_eq_ediv_of_nonneg hnn
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub,
        hvs, hvd, hs32, hnat, hdnz, htdiv, Spec.Lowering.SrcValue.toInt]
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hmeq
    simp only [hm, Option.bind_some, Spec.Lowering.SrcValue.toInt, Option.some.injEq] at ha1
    rw [hm_rhs, Option.some.injEq] at ha2
    exact fastDivmod_quotient_pure (by omega) hs0 hd_le_pow (ha1.trans ha2.symm) hn0 hn1

end FA_3.FlashAttnFwdSm90.Common
