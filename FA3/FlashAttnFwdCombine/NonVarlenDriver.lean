import FA3.FlashAttnFwdCombine.NonVarlen

/-! Parameterized `ProofCore`-only replay driver for all 27 non-varlen `FlashAttnFwdCombine`
instantiations (`BM ∈ {16, 8}`, `BK ∈ {64, 128}`, `logS ∈ {4..8}`, `oFmt ∈ {fp32, fp16, bf16}`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 2400000

namespace FA_3.FlashAttnFwdCombine.NonVarlenDriver

open Lean Meta Elab Tactic
open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open PtxSem.Symbolic.Reconstruct.StructuralTactic
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)
open FA_3.FlashAttnFwdCombine.Common
open FA_3.FlashAttnFwdCombine.NonVarlen

section Helpers

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

abbrev signedTerm (e : SymTerm) : SymTerm :=
  .app3 .selp (.app2 (.zcmp .le) (.const 2147483648) e)
    (.app2 (.zbin .sub .int) e (.const 4294967296)) e

theorem mod64_eq_of_signed3 {p s1 s2 s3 a1 a2 a3 c k : ℤ} :
    (p + (a1 * s1 + a2 * s2 + a3 * s3 + c) * k) % 2 ^ 64 =
      (p + (a1 * signedBits .w64 s1 + a2 * signedBits .w64 s2 + a3 * signedBits .w64 s3 + c) * k) % 2 ^ 64 := by
  set u1 := signedBits .w64 s1; set u2 := signedBits .w64 s2; set u3 := signedBits .w64 s3
  obtain ⟨k1, hk1⟩ := signedBits_w64_exists s1
  obtain ⟨k2, hk2⟩ := signedBits_w64_exists s2
  obtain ⟨k3, hk3⟩ := signedBits_w64_exists s3
  change s1 = u1 + k1 * 2 ^ 64 at hk1
  change s2 = u2 + k2 * 2 ^ 64 at hk2
  change s3 = u3 + k3 * 2 ^ 64 at hk3
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    ⟨(a1 * k1 + a2 * k2 + a3 * k3) * k, ?_⟩)
  rw [hk1, hk2, hk3]; ring

theorem mod64_eq_of_signed2 {p s1 s2 a1 a2 c k : ℤ} :
    (p + (a1 * s1 + a2 * s2 + c) * k) % 2 ^ 64 =
      (p + (a1 * signedBits .w64 s1 + a2 * signedBits .w64 s2 + c) * k) % 2 ^ 64 := by
  set u1 := signedBits .w64 s1; set u2 := signedBits .w64 s2
  obtain ⟨k1, hk1⟩ := signedBits_w64_exists s1
  obtain ⟨k2, hk2⟩ := signedBits_w64_exists s2
  change s1 = u1 + k1 * 2 ^ 64 at hk1
  change s2 = u2 + k2 * 2 ^ 64 at hk2
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    ⟨(a1 * k1 + a2 * k2) * k, ?_⟩)
  rw [hk1, hk2]; ring

theorem mod64_eq_of_signed4 {p s1 s2 s3 s4 a1 a2 a3 a4 c k : ℤ} :
    (p + (a1 * s1 + a2 * s2 + a3 * s3 + a4 * s4 + c) * k) % 2 ^ 64 =
      (p + (a1 * signedBits .w64 s1 + a2 * signedBits .w64 s2 +
            a3 * signedBits .w64 s3 + a4 * signedBits .w64 s4 + c) * k) % 2 ^ 64 := by
  set u1 := signedBits .w64 s1; set u2 := signedBits .w64 s2
  set u3 := signedBits .w64 s3; set u4 := signedBits .w64 s4
  obtain ⟨k1, hk1⟩ := signedBits_w64_exists s1
  obtain ⟨k2, hk2⟩ := signedBits_w64_exists s2
  obtain ⟨k3, hk3⟩ := signedBits_w64_exists s3
  obtain ⟨k4, hk4⟩ := signedBits_w64_exists s4
  change s1 = u1 + k1 * 2 ^ 64 at hk1
  change s2 = u2 + k2 * 2 ^ 64 at hk2
  change s3 = u3 + k3 * 2 ^ 64 at hk3
  change s4 = u4 + k4 * 2 ^ 64 at hk4
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    ⟨(a1 * k1 + a2 * k2 + a3 * k3 + a4 * k4) * k, ?_⟩)
  rw [hk1, hk2, hk3, hk4]; ring

theorem div_add_mul_lt_of_lt {a b m : ℤ} (hm : 0 < m) (ha : a < (b + m - 1) / m) :
    a * m < b := by
  have h1 : a + 1 ≤ (b + m - 1) / m := by omega
  have h2 : (a + 1) * m ≤ b + m - 1 := by
    have := Int.ediv_mul_le (b + m - 1) (by omega : m ≠ 0)
    nlinarith
  nlinarith

theorem div_lt_of_mul_lt {row seq H : ℤ} (hseq : 0 < seq) (hrow0 : 0 ≤ row) (hrow : row < H * seq) :
    0 ≤ row / seq ∧ row / seq < H ∧ 0 ≤ row % seq ∧ row % seq < seq := by
  refine ⟨Int.ediv_nonneg hrow0 (by omega), ?_, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hseq⟩
  by_contra hge
  have h1 : H * seq ≤ (row / seq) * seq := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h2 : (row / seq) * seq ≤ row := by
    have := Int.emod_add_mul_ediv row seq
    have := Int.emod_nonneg row (by omega : seq ≠ 0)
    nlinarith
  omega

theorem mul_lt_of_div_lt {h i seq H : ℤ} (hseq : 0 < seq) (hh0 : 0 ≤ h) (hh : h < H) (hi0 : 0 ≤ i) (hi : i < seq) :
    0 ≤ h * seq + i ∧ h * seq + i < H * seq := by
  refine ⟨by nlinarith, ?_⟩
  have : (h + 1) * seq ≤ H * seq := mul_le_mul_of_nonneg_right (by omega) (by omega)
  nlinarith

theorem cta_row_lt_grid {h i seq H BM : ℤ} (hBM : 0 < BM) (hseq : 0 < seq)
    (hh0 : 0 ≤ h) (hh : h < H) (hi0 : 0 ≤ i) (hi : i < seq) :
    (h * seq + i) / BM < (seq * H + (BM - 1)) / BM := by
  have ⟨_, hlt⟩ := mul_lt_of_div_lt hseq hh0 hh hi0 hi
  have h1 : h * seq + i + BM ≤ seq * H + (BM - 1) := by nlinarith
  have h2 : (h * seq + i) / BM + 1 = (h * seq + i + BM) / BM := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl BM), Int.ediv_self (by omega)]
  have h3 : (h * seq + i + BM) / BM ≤ (seq * H + (BM - 1)) / BM := Int.ediv_le_ediv hBM h1
  omega

theorem cta_col_lt_grid {d Dv BK : ℤ} (hBK : 0 < BK) (hd0 : 0 ≤ d) (hd : d < Dv) :
    d / BK < (Dv + (BK - 1)) / BK := by
  have h1 : d + BK ≤ Dv + (BK - 1) := by omega
  have h2 : d / BK + 1 = (d + BK) / BK := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl BK), Int.ediv_self (by omega)]
  have h3 : (d + BK) / BK ≤ (Dv + (BK - 1)) / BK := Int.ediv_le_ediv hBK h1
  omega

theorem evalIntRV_nv_ns {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tZ : SymTerm}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (htZ : evalIntRV rv env M₀ tZ = some (b : ℤ)) :
    let t6 := SymTerm.app2 (.mulWide ⟨.s, .w32⟩) tZ (.const 4)
    let t5 := SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0)
    let t7 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64)) t6
    evalIntRV rv env M₀ (.app3 .selp t5 (.var (.param 84 .w32)) (.app1 (.initCell .w32) t7)) =
      some (numSplits b : ℤ) := by
  have hp216 := evalIntRV_env_param (rv := rv) he M₀ F.hload_216
  have hp84 := evalIntRV_env_param (rv := rv) he M₀ F.hload_84
  have h5 := evalIntRV_setp_s64 (c := .eq) hp216 (evalIntRV_const _ _ _ 0)
  by_cases h216 : paramInt L 216 .w64 = 0
  · rw [h216] at h5; simp only [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, decide_true, ↓reduceIte] at h5
    dsimp only; rw [evalIntRV, evalRunVal_selp_true h5, ← evalIntRV, hp84, ((F.hns_mem b).1 h216).1]
  · have hneq : toSigned .w64 (paramInt L 216 .w64) ≠ 0 := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
      have := F.hp216_b; split_ifs <;> omega
    simp only [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, hneq, decide_false, ↓reduceIte] at h5
    have h6 : evalIntRV rv env M₀ (.app2 (.mulWide ⟨.s, .w32⟩) tZ (.const 4)) = some ((b : ℤ) * 4) := by
      have h := evalIntRV_mulWide (t := ⟨.s, .w32⟩) (by decide) htZ (evalIntRV_const _ _ _ 4)
      simp only [ITy.read, Width.dbl, Width.bits, ↓reduceIte,
        toSigned_w32_of_lt (by have := F.hB_lt; omega : (b : ℤ) < 2 ^ 31),
        toSigned_w32_of_lt (by norm_num : (4 : ℤ) < 2 ^ 31)] at h
      rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by have := F.hB_lt; omega)]
    have hcap := F.hp216_cap h216
    have h7 := evalIntRV_add64_exact (bas := .s) hp216 h6 (by have := F.hp216_b; omega) (by omega)
    have hload := ((F.hns_mem b).2 h216).1
    have hcell := evalIntRV_initCell (rv := rv) h7 (by have := F.hp216_b; omega) hload
    dsimp only; rw [evalIntRV, evalRunVal_selp_false h5 (by decide), ← evalIntRV, hcell]

theorem evalIntRV_nv_bMem_selp {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tZ : SymTerm}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (htZ : evalIntRV rv env M₀ tZ = some (b : ℤ)) :
    let t6 := SymTerm.app2 (.mulWide ⟨.s, .w32⟩) tZ (.const 4)
    let t22 := SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)
    let t23 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 224 .w64)) t6
    evalIntRV rv env M₀ (.app3 .selp t22 tZ (.app1 (.initCell .w32) t23)) =
      some (bMemOf L M₀ b) := by
  have hp224 := evalIntRV_env_param (rv := rv) he M₀ F.hload_224
  have h22 := evalIntRV_setp_s64 (c := .eq) hp224 (evalIntRV_const _ _ _ 0)
  by_cases h224 : paramInt L 224 .w64 = 0
  · rw [h224] at h22; simp only [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, decide_true, ↓reduceIte] at h22
    dsimp only; rw [evalIntRV, evalRunVal_selp_true h22, ← evalIntRV, htZ, F.hbMem_eq0 b h224]
  · have hneq : toSigned .w64 (paramInt L 224 .w64) ≠ 0 := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
      have := F.hp224_b; split_ifs <;> omega
    simp only [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, hneq, decide_false, ↓reduceIte] at h22
    have h6 : evalIntRV rv env M₀ (.app2 (.mulWide ⟨.s, .w32⟩) tZ (.const 4)) = some ((b : ℤ) * 4) := by
      have h := evalIntRV_mulWide (t := ⟨.s, .w32⟩) (by decide) htZ (evalIntRV_const _ _ _ 4)
      simp only [ITy.read, Width.dbl, Width.bits, ↓reduceIte,
        toSigned_w32_of_lt (by have := F.hB_lt; omega : (b : ℤ) < 2 ^ 31),
        toSigned_w32_of_lt (by norm_num : (4 : ℤ) < 2 ^ 31)] at h
      rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by have := F.hB_lt; omega)]
    have hcap := F.hp224_cap h224
    have h23 := evalIntRV_add64_exact (bas := .s) hp224 h6 (by have := F.hp224_b; omega) (by omega)
    have hload := (F.hbMem_eqnz b h224).1
    have hcell := evalIntRV_initCell (rv := rv) h23 (by have := F.hp224_b; omega) hload
    dsimp only; rw [evalIntRV, evalRunVal_selp_false h22 (by decide), ← evalIntRV, hcell]

theorem evalIntRV_nv_bMem {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tZ : SymTerm}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (htZ : evalIntRV rv env M₀ tZ = some (b : ℤ)) :
    let t6 := SymTerm.app2 (.mulWide ⟨.s, .w32⟩) tZ (.const 4)
    let t22 := SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)
    let t23 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 224 .w64)) t6
    evalIntRV rv env M₀
      (.app1 (.cvt true .w32 true .w64 .w64) (.app3 .selp t22 tZ (.app1 (.initCell .w32) t23))) =
      some (bMemOf L M₀ b) := by
  have hsel := evalIntRV_nv_bMem_selp F he b htZ
  have hbm := F.hbMem_b b; have hB := F.hB_lt
  exact evalIntRV_cvt_s32_64 (ds := true) hsel (by omega) (by omega)

theorem holdsInRV_pbin_or_right_of_zero {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm}
    (hor : HoldsInRV rv env M₀ (.app2 (.pbin .or) a b))
    (ha : evalIntRV rv env M₀ a = some 0) :
    HoldsInRV rv env M₀ b := by
  unfold HoldsInRV at hor ⊢
  simp only [evalRunVal, evalRunVal_of_evalIntRV ha] at hor
  cases hb : evalRunVal rv env M₀ b with
  | none => simp [hb] at hor
  | some vb =>
    cases vb with
    | int z =>
      simp only [hb, Fn2.evalVal, Fn2.isData, Fn2.eval, Bool.false_eq_true, ↓reduceIte,
        Option.map_some, Option.some.injEq, Val.int.injEq] at hor
      have hz : z = 1 := by
        by_cases h1 : z = 1
        · exact h1
        · simp [h1] at hor
      rw [hz]
    | num _ _ | pair _ _ =>
      simp only [hb, Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, exec, Thread.eval,
        Scratch.thread, Scratch.regs, Scratch.r, RegFile.get, withSome,
        Thread.set, RegFile.set, Thread.next, upd,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Nat.reduceSub, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
        Bool.false_or, Bool.or_false, beq_iff_eq, reduceCtorEq, Val.int.injEq,
        Option.some.injEq, zero_ne_one] at hor
      simp [BEq.beq] at hor

theorem eval_cut_bcast_bounds {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {ctaE tidE : SymTerm} {s : ℕ} {cta : ℤ} {t : ℕ} {maxS ns : ℤ}
    {tAct tRowGe tNs t4 t5 t6 : SymTerm}
    (hcta : evalIntRV rv env M₀ ctaE = some cta)
    (htid : evalIntRV rv env M₀ tidE = some (t : ℤ))
    (hcf0 : HoldsInRV rv env M₀ (.app2 (.pbin .and)
      (.app2 (.zcmp .le) (.const 0) (.app2 (.cutValue s .w32) ctaE tidE))
      (.app2 (.zcmp .lt) (.app2 (.cutValue s .w32) ctaE tidE) (.const 4294967296))))
    (hact : evalIntRV rv env M₀ tAct = some 1)
    (hrow : evalIntRV rv env M₀ tRowGe = some 0)
    (hns : evalIntRV rv env M₀ tNs = some ns)
    (hcf1 : HoldsInRV rv env M₀ (.app2 (.pbin .or) (.app1 .pnot tAct)
      (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and)
        (.app2 (.zcmp .le) (.const (-1)) (signedTerm (.app2 (.cutValue s .w32) ctaE tidE)))
        (.app2 (.zcmp .lt) (signedTerm (.app2 (.cutValue s .w32) ctaE tidE)) (.const maxS)))
        (.app2 (.pbin .or) tRowGe (.app2 (.zcmp .lt) (signedTerm (.app2 (.cutValue s .w32) ctaE tidE)) tNs)))
        t4) t5) t6))) :
    0 ≤ rv.cuts s cta t ∧ rv.cuts s cta t < 2 ^ 32 ∧
      -1 ≤ toSigned .w32 (rv.cuts s cta t) ∧ toSigned .w32 (rv.cuts s cta t) < maxS ∧
      toSigned .w32 (rv.cuts s cta t) < ns := by
  have hcv := evalIntRV_cutValue (s := s) (w := .w32) hcta htid
  have ⟨hc0a, hc0b⟩ := holdsInRV_pbin_and_elim hcf0
  have h0 : 0 ≤ rv.cuts s cta t := by
    have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ 0) hcv
    rw [holdsInRV_iff_evalIntRV h] at hc0a; simp only [Cmp.eval, decide_eq_true_eq] at hc0a; split_ifs at hc0a <;> omega
  have h32 : rv.cuts s cta t < 2 ^ 32 := by
    have h := evalIntRV_zcmp (c := .lt) hcv (evalIntRV_const _ _ _ 4294967296)
    rw [holdsInRV_iff_evalIntRV h] at hc0b; simp only [Cmp.eval, decide_eq_true_eq] at hc0b; split_ifs at hc0b <;> omega
  have hnot0 : evalIntRV rv env M₀ (.app1 .pnot tAct) = some 0 := by rw [evalIntRV_pnot hact]; rfl
  have hbody := holdsInRV_pbin_or_right_of_zero hcf1 hnot0
  have h3 := (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hbody).1).1).1
  have ⟨h12, hns_or⟩ := holdsInRV_pbin_and_elim h3
  have ⟨hm1, hmax⟩ := holdsInRV_pbin_and_elim h12
  have hs := evalIntRV_signed32_selp hcv
  have hrm1 : -1 ≤ toSigned .w32 (rv.cuts s cta t) := by
    have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) hs
    rw [holdsInRV_iff_evalIntRV h] at hm1; simp only [Cmp.eval, decide_eq_true_eq] at hm1; split_ifs at hm1 <;> omega
  have hrmax : toSigned .w32 (rv.cuts s cta t) < maxS := by
    have h := evalIntRV_zcmp (c := .lt) hs (evalIntRV_const _ _ _ maxS)
    rw [holdsInRV_iff_evalIntRV h] at hmax; simp only [Cmp.eval, decide_eq_true_eq] at hmax; split_ifs at hmax <;> omega
  have hrns : toSigned .w32 (rv.cuts s cta t) < ns := by
    have hlt := holdsInRV_pbin_or_right_of_zero hns_or hrow
    have h := evalIntRV_zcmp (c := .lt) hs hns
    rw [holdsInRV_iff_evalIntRV h] at hlt; simp only [Cmp.eval, decide_eq_true_eq] at hlt; split_ifs at hlt <;> omega
  exact ⟨h0, h32, hrm1, hrmax, hrns⟩

theorem holdsInRV_mvi_cut_body {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {valE tRowGe tNs : SymTerm} {v maxS ns : ℤ}
    (hv : evalIntRV rv env M₀ valE = some v)
    (hrow : evalIntRV rv env M₀ tRowGe = some 0 ∨ evalIntRV rv env M₀ tRowGe = some 1)
    (hns : evalIntRV rv env M₀ tNs = some ns)
    (hm1 : -1 ≤ toSigned .w32 v) (hmax : toSigned .w32 v < maxS)
    (hrns : evalIntRV rv env M₀ tRowGe = some 0 → toSigned .w32 v < ns) :
    HoldsInRV rv env M₀
      (.app2 (.pbin .and) (.app2 (.pbin .and)
        (.app2 (.zcmp .le) (.const (-1)) (signedTerm valE))
        (.app2 (.zcmp .lt) (signedTerm valE) (.const maxS)))
        (.app2 (.pbin .or) tRowGe (.app2 (.zcmp .lt) (signedTerm valE) tNs))) := by
  have hs := evalIntRV_signed32_selp hv
  have h1 : evalIntRV rv env M₀ (.app2 (.zcmp .le) (.const (-1)) (signedTerm valE)) = some 1 := by
    simpa [Cmp.eval, hm1] using evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) hs
  have h2 : evalIntRV rv env M₀ (.app2 (.zcmp .lt) (signedTerm valE) (.const maxS)) = some 1 := by
    simpa [Cmp.eval, hmax] using evalIntRV_zcmp (c := .lt) hs (evalIntRV_const _ _ _ maxS)
  have h3 : evalIntRV rv env M₀ (.app2 (.pbin .or) tRowGe (.app2 (.zcmp .lt) (signedTerm valE) tNs)) = some 1 := by
    rcases hrow with h0 | h1r
    · have hlt : evalIntRV rv env M₀ (.app2 (.zcmp .lt) (signedTerm valE) tNs) = some 1 := by
        simpa [Cmp.eval, hrns h0] using evalIntRV_zcmp (c := .lt) hs hns
      rw [evalIntRV_pbin_or h0 hlt]; rfl
    · exact evalIntRV_pbin_or_left h1r
  rw [holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and h1 h2) h3)]; rfl

theorem holdsInRV_bcast_cut_body {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {valE tRowGe tNs tActB : SymTerm} {v maxS ns : ℤ}
    (hv : evalIntRV rv env M₀ valE = some v)
    (hrow : evalIntRV rv env M₀ tRowGe = some 0 ∨ evalIntRV rv env M₀ tRowGe = some 1)
    (hns : evalIntRV rv env M₀ tNs = some ns)
    (hactB : evalIntRV rv env M₀ tActB = some 1)
    (hm1 : -1 ≤ toSigned .w32 v) (hmax : toSigned .w32 v < maxS)
    (hrns : evalIntRV rv env M₀ tRowGe = some 0 → toSigned .w32 v < ns) :
    let sv := signedTerm valE
    let sv1 := SymTerm.app2 (.zbin .add .int) sv (.const 1)
    let rem4 := SymTerm.app2 (.zbin .emod .int) sv1 (.const 4)
    HoldsInRV rv env M₀
      (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and)
        (.app2 (.zcmp .le) (.const (-1)) sv)
        (.app2 (.zcmp .lt) sv (.const maxS)))
        (.app2 (.pbin .or) tRowGe (.app2 (.zcmp .lt) sv tNs)))
        (.app2 (.pbin .or) tRowGe (.app2 (.zcmp .le) rem4 tNs)))
        (.app2 (.pbin .or) tRowGe (.app2 (.zcmp .le)
          (.app2 (.zbin .add .int) (.app2 (.zbin .mul .int) (.const 4) (.app2 (.zbin .ediv .int) sv1 (.const 4))) rem4) tNs)))
        tActB) := by
  have hs := evalIntRV_signed32_selp hv
  have h1 : evalIntRV rv env M₀ (.app2 (.zcmp .le) (.const (-1)) (signedTerm valE)) = some 1 := by
    simpa [Cmp.eval, hm1] using evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) hs
  have h2 : evalIntRV rv env M₀ (.app2 (.zcmp .lt) (signedTerm valE) (.const maxS)) = some 1 := by
    simpa [Cmp.eval, hmax] using evalIntRV_zcmp (c := .lt) hs (evalIntRV_const _ _ _ maxS)
  have hsv1 := evalIntRV_zbin_add hs (evalIntRV_const _ _ _ 1)
  have hrem := evalIntRV_zbin_emod hsv1 (evalIntRV_const _ _ _ 4)
  have hdiv := evalIntRV_zbin_ediv hsv1 (evalIntRV_const _ _ _ 4)
  have hsum := evalIntRV_zbin_add (evalIntRV_zbin_mul (evalIntRV_const _ _ _ 4) hdiv) hrem
  have h345 :
      evalIntRV rv env M₀ (.app2 (.pbin .or) tRowGe (.app2 (.zcmp .lt) (signedTerm valE) tNs)) = some 1 ∧
      evalIntRV rv env M₀ (.app2 (.pbin .or) tRowGe (.app2 (.zcmp .le) (.app2 (.zbin .emod .int) (.app2 (.zbin .add .int) (signedTerm valE) (.const 1)) (.const 4)) tNs)) = some 1 ∧
      evalIntRV rv env M₀ (.app2 (.pbin .or) tRowGe (.app2 (.zcmp .le)
        (.app2 (.zbin .add .int) (.app2 (.zbin .mul .int) (.const 4) (.app2 (.zbin .ediv .int) (.app2 (.zbin .add .int) (signedTerm valE) (.const 1)) (.const 4)))
          (.app2 (.zbin .emod .int) (.app2 (.zbin .add .int) (signedTerm valE) (.const 1)) (.const 4))) tNs)) = some 1 := by
    rcases hrow with h0 | h1r
    · have hlt := hrns h0
      have hc3 := evalIntRV_zcmp (c := .lt) hs hns
      simp only [Cmp.eval, hlt, decide_true, ↓reduceIte] at hc3
      have hc4 := evalIntRV_zcmp (c := .le) hrem hns
      simp only [Cmp.eval, show (toSigned .w32 v + 1) % 4 ≤ ns by omega, decide_true, ↓reduceIte] at hc4
      have hc5 := evalIntRV_zcmp (c := .le) hsum hns
      simp only [Cmp.eval, show 4 * ((toSigned .w32 v + 1) / 4) + (toSigned .w32 v + 1) % 4 ≤ ns by omega, decide_true, ↓reduceIte] at hc5
      exact ⟨by rw [evalIntRV_pbin_or h0 hc3]; rfl, by rw [evalIntRV_pbin_or h0 hc4]; rfl, by rw [evalIntRV_pbin_or h0 hc5]; rfl⟩
    · exact ⟨evalIntRV_pbin_or_left h1r, evalIntRV_pbin_or_left h1r, evalIntRV_pbin_or_left h1r⟩
  rw [holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and h1 h2) h345.1) h345.2.1) h345.2.2) hactB)]
  rfl

theorem evalIntRV_tid_shr31_zero {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalIntRV rv env M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) = some 0 := by
  have h := evalIntRV_shr_s32_of_lt (rv := rv) (M := M₀) (k := 31)
    (evalIntRV_env_tid he) (evalIntRV_const rv env M₀ 31)
    (by decide) (by omega) (by omega)
  rw [h, Option.some.injEq]
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

theorem evalIntRV_nv_t0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (hcz_lt : cid.z < L.nctaid.z) :
    evalIntRV rv env M₀
      (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.var (.param 0 .w32)))) =
      some (if cid.z < B then 1 else 0) := by
  have hB := F.hB_lt; have hBe := F.hB_eq; have hgz := F.hgz
  have hcz : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := evalIntRV_env_ctaidZ he
  have hp0 := evalIntRV_env_param (rv := rv) he M₀ F.hload_0
  have hge := evalIntRV_setp_s32 (c := .ge) hcz hp0
  rw [hBe, toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by omega)] at hge
  rw [evalIntRV_pnot hge, Option.some.injEq]; simp [Cmp.eval]; split_ifs <;> omega

theorem evalIntRV_nv_t0_elim {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (hcz_lt : cid.z < L.nctaid.z)
    (h0 : HoldsInRV rv env M₀
      (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.var (.param 0 .w32))))) :
    cid.z < B := by
  rw [holdsInRV_iff_evalIntRV (evalIntRV_nv_t0 F he hcz_lt)] at h0
  split_ifs at h0 <;> omega

theorem evalIntRV_nv_t10_elim {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {t3 : SymTerm}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (hBM : 0 < BM) (hBK : 0 < BK) (hmaxS_lt : maxS < 2 ^ 31)
    (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t)
    (h10 : HoldsInRV rv env M₀
      (.app2 (.pbin .and)
        (.app2 (.pbin .and)
          (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.var (.param 0 .w32))))
          t3)
        (.app1 .pnot (.app2 (.setp .lt ⟨.s, .w32⟩)
          (.app3 .selp (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0))
            (.var (.param 84 .w32))
            (.app1 (.initCell .w32)
              (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64))
                (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const 4)))))
          (.const 2))))) :
    ∃ b : Fin B, cid.z = b ∧ 2 ≤ (numSplits b : ℤ) ∧ (numSplits b : ℤ) ≤ maxS ∧
      (cid.x : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ) ∧
      0 < (seqlen_q b : ℤ) ∧
      (cid.x : ℤ) < 2 ^ 31 ∧ (cid.y : ℤ) < 2 ^ 31 ∧ (cid.z : ℤ) < 2 ^ 31 ∧
      evalIntRV rv env M₀
        (.app3 .selp (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0))
          (.var (.param 84 .w32))
          (.app1 (.initCell .w32)
            (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64))
              (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const 4))))) =
        some (numSplits b : ℤ) ∧
      evalIntRV rv env M₀
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app3 .selp (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0))
            (.var (.sreg .ctaidZ))
            (.app1 (.initCell .w32)
              (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 224 .w64))
                (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const 4)))))) =
        some (bMemOf L M₀ b) ∧
      evalIntRV rv env M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) = some 0 := by
  obtain ⟨h4, h9⟩ := holdsInRV_pbin_and_elim h10
  obtain ⟨h0, _⟩ := holdsInRV_pbin_and_elim h4
  have hcz_lt : cid.z < B := evalIntRV_nv_t0_elim F he hg.2.2.1 h0
  let b : Fin B := ⟨cid.z, hcz_lt⟩
  have hZ : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (b : ℤ) := evalIntRV_env_ctaidZ he
  have ht8 := evalIntRV_nv_ns F he b hZ
  have ht24 := evalIntRV_nv_bMem F he b hZ
  have hns_le : (numSplits b : ℤ) ≤ maxS := F.hns_lt b
  have hns_ge2 : 2 ≤ (numSplits b : ℤ) := by
    have hlt := evalIntRV_setp_s32 (c := .lt) ht8 (evalIntRV_const _ _ _ 2)
    rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by norm_num)] at hlt
    rw [holdsInRV_iff_evalIntRV (evalIntRV_pnot hlt)] at h9
    simp [Cmp.eval] at h9; omega
  have hseq := F.hseq_eq b
  have hml := F.hml_of_b b
  have hgx := F.hgx_of_b b
  have hcx_grid : (cid.x : ℤ) < ((H : ℤ) * (seqlen_q b : ℤ) + (BM : ℤ) - 1) / (BM : ℤ) := by
    have h1 : (cid.x : ℤ) < (L.nctaid.x : ℤ) := by exact_mod_cast hg.1
    rw [hgx, ← hseq.1, mul_comm] at h1
    have heq : (H : ℤ) * (seqlen_q b : ℤ) + ((BM - 1 : ℕ) : ℤ) = (H : ℤ) * (seqlen_q b : ℤ) + (BM : ℤ) - 1 := by omega
    rw [heq] at h1; exact h1
  have hcx_lt : (cid.x : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ) :=
    div_add_mul_lt_of_lt (by omega) hcx_grid
  have hseq_pos : 0 < (seqlen_q b : ℤ) := by
    by_contra h
    have h0' : (seqlen_q b : ℤ) = 0 := by omega
    rw [h0', mul_zero] at hcx_lt; nlinarith
  have hcx_lt31 : (cid.x : ℤ) < 2 ^ 31 := by
    have : (H : ℤ) * (seqlen_q b : ℤ) < 2 ^ 31 := F.hmax_idx_lt b
    have : (cid.x : ℤ) * 1 ≤ (cid.x : ℤ) * BM := mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
    omega
  have hcy_lt31 : (cid.y : ℤ) < 2 ^ 31 := by
    have h1 : (cid.y : ℤ) < (L.nctaid.y : ℤ) := by exact_mod_cast hg.2.1
    rw [F.hgy] at h1
    have h2 : (cid.y : ℤ) * BK < (Dv : ℤ) := div_add_mul_lt_of_lt (by omega) (by
      have heq : (Dv : ℤ) + ((BK - 1 : ℕ) : ℤ) = (Dv : ℤ) + (BK : ℤ) - 1 := by omega
      rw [← heq]; exact h1)
    have h3 := F.hDv_lt
    have : (cid.y : ℤ) * 1 ≤ (cid.y : ℤ) * BK := mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
    omega
  have hcz_lt31 : (cid.z : ℤ) < 2 ^ 31 := by have := F.hB_lt; omega
  exact ⟨b, rfl, hns_ge2, hns_le, hcx_lt, hseq_pos, hcx_lt31, hcy_lt31, hcz_lt31,
    ht8, ht24, evalIntRV_tid_shr31_zero he hg.2.2.2⟩

theorem evalIntRV_nv_t10_intro {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B) (hb : cid.z = b)
    (hBM_cases : BM = 16 ∨ BM = 8)
    (hns_gt1 : 1 < numSplits b) (hmaxS_lt : maxS < 2 ^ 31)
    (hcx_lt : (cid.x : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ))
    (hmlBM : (H : ℤ) * (seqlen_q b : ℤ) + (BM - 1 : ℕ) < 2 ^ 31) :
    let t0 := SymTerm.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.var (.param 0 .w32)))
    let t1 := SymTerm.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 88 .w32)) (.var (.param 80 .w32))
    let t2 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) t1 (.const ((BM - 1 : ℕ) : ℤ))
    let sh : ℤ := if BM = 16 then 4 else 3
    let ush : ℤ := if BM = 16 then 28 else 29
    let t3 := SymTerm.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.var (.sreg .ctaidX))
      (.app2 (.shr ⟨.s, .w32⟩)
        (.app2 (.ibin .add ⟨.s, .w32⟩) t2
          (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t2 (.const 31)) (.const ush)))
        (.const sh)))
    let t6 := SymTerm.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const 4)
    let t5 := SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0)
    let t7 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64)) t6
    let t8 := SymTerm.app3 .selp t5 (.var (.param 84 .w32)) (.app1 (.initCell .w32) t7)
    let t9 := SymTerm.app1 .pnot (.app2 (.setp .lt ⟨.s, .w32⟩) t8 (.const 2))
    evalIntRV rv env M₀ (.app2 (.pbin .and) (.app2 (.pbin .and) t0 t3) t9) = some 1 := by
  intro t0 t1 t2 sh ush t3 t6 t5 t7 t8 t9
  have hB := F.hB_lt; have hH := F.hH_lt; have hseq := F.hseq_eq b
  have hZ : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (b : ℤ) := by
    simpa [hb] using evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) he
  have ht0 : evalIntRV rv env M₀ t0 = some 1 := by
    have h := evalIntRV_nv_t0 (rv := rv) F he (by rw [F.hgz, hb]; exact b.isLt)
    simp only [hb, b.isLt, ↓reduceIte] at h; exact h
  have hp88 := evalIntRV_env_param (rv := rv) he M₀ F.hload_88
  have hp80 := evalIntRV_env_param (rv := rv) he M₀ F.hload_80
  have ht1 : evalIntRV rv env M₀ t1 = some ((H : ℤ) * (seqlen_q b : ℤ)) := by
    dsimp only [t1]
    have h := evalIntRV_mulLo32_exact (bas := .s) hp88 hp80
      (by rw [F.hH_eq, ← hseq.1]; positivity) (by rw [F.hH_eq, ← hseq.1]; omega)
    rw [h, F.hH_eq, ← hseq.1]
  have ht2 : evalIntRV rv env M₀ t2 = some ((H : ℤ) * (seqlen_q b : ℤ) + (BM - 1 : ℕ)) := by
    dsimp only [t2]
    exact evalIntRV_add32_exact (bas := .s) ht1 (evalIntRV_const _ _ _ _) (by positivity) (by omega)
  have hsh31 := evalIntRV_shr_s32_of_lt (k := 31) ht2 (evalIntRV_const _ _ _ 31) (by decide) (by positivity) (by omega)
  rw [Int.ediv_eq_zero_of_lt (by positivity) (by omega)] at hsh31
  have ht3 : evalIntRV rv env M₀ t3 = some 1 := by
    dsimp only [t3, sh, ush]
    rcases hBM_cases with rfl | rfl
    · simp only [↓reduceIte]
      have hsh28 := evalIntRV_shr_u32 (k := 28) hsh31 (evalIntRV_const _ _ _ 28) (by decide) (by omega) (by omega)
      have hadd := evalIntRV_add32_exact (bas := .s) ht2 hsh28 (by positivity) (by omega)
      simp only [Int.zero_ediv, add_zero] at hadd
      have hdiv := evalIntRV_shr_s32_of_lt (k := 4) hadd (evalIntRV_const _ _ _ 4) (by decide) (by positivity) (by omega)
      have hge := evalIntRV_setp_s32 (c := .ge) (evalIntRV_env_ctaidX he) hdiv
      simp only [Nat.reduceSub, Nat.cast_ofNat] at hge
      have hge0 : evalIntRV rv env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) (.var (.sreg .ctaidX))
          (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t2
            (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t2 (.const 31)) (.const 28))) (.const 4))) = some 0 := by
        simp only [hge, toSigned_w32_of_lt (by omega : (cid.x : ℤ) < 2 ^ 31),
            toSigned_w32_of_lt (by omega : ((H : ℤ) * (seqlen_q b : ℤ) + 15) / 2 ^ 4 < 2 ^ 31),
            Cmp.eval, show ¬((cid.x : ℤ) ≥ ((H : ℤ) * (seqlen_q b : ℤ) + 15) / 2 ^ 4) by omega,
            decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [evalIntRV_pnot hge0]; rfl
    · simp only [show (8 : ℕ) ≠ 16 by decide, ↓reduceIte]
      have hsh29 := evalIntRV_shr_u32 (k := 29) hsh31 (evalIntRV_const _ _ _ 29) (by decide) (by omega) (by omega)
      have hadd := evalIntRV_add32_exact (bas := .s) ht2 hsh29 (by positivity) (by omega)
      simp only [Int.zero_ediv, add_zero] at hadd
      have hdiv := evalIntRV_shr_s32_of_lt (k := 3) hadd (evalIntRV_const _ _ _ 3) (by decide) (by positivity) (by omega)
      have hge := evalIntRV_setp_s32 (c := .ge) (evalIntRV_env_ctaidX he) hdiv
      simp only [Nat.reduceSub, Nat.cast_ofNat] at hge
      have hge0 : evalIntRV rv env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) (.var (.sreg .ctaidX))
          (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t2
            (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t2 (.const 31)) (.const 29))) (.const 3))) = some 0 := by
        simp only [hge, toSigned_w32_of_lt (by omega : (cid.x : ℤ) < 2 ^ 31),
            toSigned_w32_of_lt (by omega : ((H : ℤ) * (seqlen_q b : ℤ) + 7) / 2 ^ 3 < 2 ^ 31),
            Cmp.eval, show ¬((cid.x : ℤ) ≥ ((H : ℤ) * (seqlen_q b : ℤ) + 7) / 2 ^ 3) by omega,
            decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [evalIntRV_pnot hge0]; rfl
  have ht8 : evalIntRV rv env M₀ t8 = some (numSplits b : ℤ) := evalIntRV_nv_ns F he b hZ
  have hns_le := F.hns_lt b
  have ht9 : evalIntRV rv env M₀ t9 = some 1 := by
    dsimp only [t9]
    have hlt := evalIntRV_setp_s32 (c := .lt) ht8 (evalIntRV_const _ _ _ 2)
    rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by norm_num)] at hlt
    rw [evalIntRV_pnot hlt, Option.some.injEq]
    simp [Cmp.eval, show ¬((numSplits b : ℤ) < 2) by omega]
  rw [evalIntRV_pbin_and (evalIntRV_pbin_and ht0 ht3) ht9]; rfl

def ctaKeyVal (cid : Dim3) : ℤ :=
  ((cid.z : ℤ) * 140737488355328 + (cid.y : ℤ) * 2147483648 + (cid.x : ℤ)) % 2 ^ 64

theorem evalIntRV_cta_id_nv {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) :
    evalIntRV rv env M₀
      (.app2 (.ibin .add ⟨.u, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.var (.sreg .ctaidZ)) (.const 140737488355328))
        (.app2 (.ibin .add ⟨.u, .w64⟩)
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.var (.sreg .ctaidY)) (.const 2147483648))
          (.var (.sreg .ctaidX)))) =
      some (ctaKeyVal cid) := by
  have hm1 := evalIntRV_mulLo64 (rv := rv) (M := M₀) (bas := .u) (evalIntRV_env_ctaidY he) (evalIntRV_const rv env M₀ 2147483648)
  have ha1 := evalIntRV_add64 (rv := rv) (M := M₀) (bas := .u) hm1 (evalIntRV_env_ctaidX he)
  have hm2 := evalIntRV_mulLo64 (rv := rv) (M := M₀) (bas := .u) (evalIntRV_env_ctaidZ he) (evalIntRV_const rv env M₀ 140737488355328)
  have ha2 := evalIntRV_add64 (rv := rv) (M := M₀) (bas := .u) hm2 ha1
  rw [ha2, Option.some.injEq]
  unfold ctaKeyVal
  rw [Int.emod_add_emod, Int.add_emod_emod]
  rw [show (cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) =
      (cid.y : ℤ) * 2147483648 % 2 ^ 64 + ((cid.z : ℤ) * 140737488355328 + (cid.x : ℤ)) by ring,
    Int.emod_add_emod]
  exact congrArg (· % 2 ^ 64) (by ring)

theorem eval_nv_mainloop_setup {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tMvi : SymTerm} {mvi : ℤ}
    (hmvi_ev : evalIntRV rv env M₀ tMvi = some mvi)
    (hmvi_ge3 : 3 ≤ mvi) (hmvi_lt : mvi < 2 ^ 30) :
    let t84 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) tMvi (.const 1)
    let t85 := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) t84 (.const 3)
    let t86 := SymTerm.app1 (.cvt true .w32 true .w64 .w64)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t84 t85) (.const 4294967292))
    let t87 := SymTerm.app2 (.ibin .div ⟨.s, .w64⟩) t86 (.const 4)
    let t88 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) t87 (.const 1)
    let t89 := SymTerm.app2 (.pbin .and)
      (.app2 (.pbin .and)
        (.app2 (.setp .ge ⟨.s, .w64⟩) t86 (.const 0))
        (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t86 (.const 4)) (.const 0)))
      (.app2 (.setp .ge ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) t86 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-4)) t87))
        (.const (-2147483648)))
    evalIntRV rv env M₀ t85 = some ((mvi + 1) % 4) ∧
    evalIntRV rv env M₀ t86 = some (4 * ((mvi + 1) / 4 - 1)) ∧
    evalIntRV rv env M₀ t87 = some ((mvi + 1) / 4 - 1) ∧
    evalIntRV rv env M₀ t88 = some ((mvi + 1) / 4) ∧
    HoldsInRV rv env M₀ t89 := by
  intro t84 t85 t86 t87 t88 t89
  have h84 : evalIntRV rv env M₀ t84 = some (mvi + 1) :=
    evalIntRV_add32_exact (bas := .s) hmvi_ev (evalIntRV_const _ _ _ 1) (by omega) (by omega)
  have h85 : evalIntRV rv env M₀ t85 = some ((mvi + 1) % 4) := by
    have h := evalIntRV_and32 (bas := .b) h84 (evalIntRV_const _ _ _ 3) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]
    have h3 : (3 : ℤ).toNat = 2 ^ 2 - 1 := rfl
    rw [h3, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hsub : evalIntRV rv env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t84 t85) = some (4 * ((mvi + 1) / 4)) := by
    have h := evalIntRV_sub32_exact (bas := .s) h84 h85 (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have hsub4 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t84 t85) (.const 4294967292)) =
      some (4 * ((mvi + 1) / 4 - 1)) := by
    have h := evalIntRV_add32 (bas := .s) hsub (evalIntRV_const _ _ _ 4294967292)
    rw [h, Option.some.injEq]; omega
  have h86 : evalIntRV rv env M₀ t86 = some (4 * ((mvi + 1) / 4 - 1)) :=
    evalIntRV_cvt_s32_64 (ds := true) hsub4 (by omega) (by omega)
  have h87 : evalIntRV rv env M₀ t87 = some ((mvi + 1) / 4 - 1) := by
    have h := evalIntRV_div_s64 h86 (evalIntRV_const _ _ _ 4) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; omega
  have h88 : evalIntRV rv env M₀ t88 = some ((mvi + 1) / 4) := by
    have h := evalIntRV_add64_exact (bas := .s) h87 (evalIntRV_const _ _ _ 1) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have h89 : HoldsInRV rv env M₀ t89 := by
    have hc1 : evalIntRV rv env M₀ (.app2 (.setp .ge ⟨.s, .w64⟩) t86 (.const 0)) = some 1 := by
      have h := evalIntRV_setp_s64 (c := .ge) h86 (evalIntRV_const _ _ _ 0)
      rw [toSigned_w64_of_lt (by omega), toSigned_w64_of_lt (by norm_num)] at h
      simpa [Cmp.eval, show (0 : ℤ) ≤ 4 * ((mvi + 1) / 4 - 1) by omega] using h
    have hrem : evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t86 (.const 4)) = some 0 := by
      have h := evalIntRV_rem_s64 h86 (evalIntRV_const _ _ _ 4) (by omega) (by omega) (by norm_num) (by norm_num)
      rw [h, Option.some.injEq]; omega
    have hc2 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t86 (.const 4)) (.const 0)) = some 1 := by
      have h := evalIntRV_setp_s64 (c := .eq) hrem (evalIntRV_const _ _ _ 0)
      simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval] using h
    have hmul := evalIntRV_mulLo64 (bas := .s) (evalIntRV_const _ _ _ (-4)) h87
    have hadd := evalIntRV_add64 (bas := .s) h86 hmul
    have hadd0 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t86 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-4)) t87)) = some 0 := by
      rw [hadd, Option.some.injEq, Int.add_emod_emod]
      have : 4 * ((mvi + 1) / 4 - 1) + -4 * ((mvi + 1) / 4 - 1) = 0 := by ring
      rw [this]; rfl
    have hc3 : evalIntRV rv env M₀ (.app2 (.setp .ge ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) t86 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-4)) t87)) (.const (-2147483648))) = some 1 := by
      have h := evalIntRV_setp_s64 (c := .ge) hadd0 (evalIntRV_const _ _ _ (-2147483648))
      rw [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), toSigned_w64_of_lt (by norm_num : (-2147483648 : ℤ) < 2 ^ 63)] at h
      simpa [Cmp.eval] using h
    rw [holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and hc1 hc2) hc3)]; rfl
  exact ⟨h85, h86, h87, h88, h89⟩

theorem eval_nv_remloop_setup {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tMvi : SymTerm} {mvi : ℤ}
    (hmvi_ev : evalIntRV rv env M₀ tMvi = some mvi)
    (hmvi_ge0 : 0 ≤ mvi) (hmvi_lt : mvi < 2 ^ 30) (hrem_nz : (mvi + 1) % 4 ≠ 0) :
    let t84 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) tMvi (.const 1)
    let t85 := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) t84 (.const 3)
    let t96 := SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) t85 (.const 4294967295))
    let trips := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) t96 (.const 1)
    let tripsHold := SymTerm.app2 (.pbin .and)
      (.app2 (.pbin .and)
        (.app2 (.setp .ge ⟨.s, .w64⟩) t96 (.const 0))
        (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t96 (.const 1)) (.const 0)))
      (.app2 (.setp .ge ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) t96 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-1)) t96))
        (.const (-2147483648)))
    evalIntRV rv env M₀ t85 = some ((mvi + 1) % 4) ∧
    evalIntRV rv env M₀ t96 = some ((mvi + 1) % 4 - 1) ∧
    evalIntRV rv env M₀ trips = some ((mvi + 1) % 4) ∧
    HoldsInRV rv env M₀ tripsHold := by
  intro t84 t85 t96 trips tripsHold
  have h84 : evalIntRV rv env M₀ t84 = some (mvi + 1) :=
    evalIntRV_add32_exact (bas := .s) hmvi_ev (evalIntRV_const _ _ _ 1) (by omega) (by omega)
  have h85 : evalIntRV rv env M₀ t85 = some ((mvi + 1) % 4) := by
    have h := evalIntRV_and32 (bas := .b) h84 (evalIntRV_const _ _ _ 3) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]
    have h3 : (3 : ℤ).toNat = 2 ^ 2 - 1 := rfl
    rw [h3, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hsub1 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t85 (.const 4294967295)) = some ((mvi + 1) % 4 - 1) := by
    have h := evalIntRV_add32 (bas := .s) h85 (evalIntRV_const _ _ _ 4294967295)
    rw [h, Option.some.injEq]; omega
  have h96 : evalIntRV rv env M₀ t96 = some ((mvi + 1) % 4 - 1) :=
    evalIntRV_cvt_s32_64 (ds := true) hsub1 (by omega) (by omega)
  have htr : evalIntRV rv env M₀ trips = some ((mvi + 1) % 4) := by
    have h := evalIntRV_add64_exact (bas := .s) h96 (evalIntRV_const _ _ _ 1) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have hth : HoldsInRV rv env M₀ tripsHold := by
    have hc1 : evalIntRV rv env M₀ (.app2 (.setp .ge ⟨.s, .w64⟩) t96 (.const 0)) = some 1 := by
      have h := evalIntRV_setp_s64 (c := .ge) h96 (evalIntRV_const _ _ _ 0)
      rw [toSigned_w64_of_lt (by omega), toSigned_w64_of_lt (by norm_num)] at h
      simpa [Cmp.eval, show (1 : ℤ) ≤ (mvi + 1) % 4 by omega] using h
    have hrem : evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t96 (.const 1)) = some 0 := by
      have h := evalIntRV_rem_s64 h96 (evalIntRV_const _ _ _ 1) (by omega) (by omega) (by norm_num) (by norm_num)
      rw [h, Option.some.injEq]; omega
    have hc2 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t96 (.const 1)) (.const 0)) = some 1 := by
      have h := evalIntRV_setp_s64 (c := .eq) hrem (evalIntRV_const _ _ _ 0)
      simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval] using h
    have hmul := evalIntRV_mulLo64 (bas := .s) (evalIntRV_const _ _ _ (-1)) h96
    have hadd := evalIntRV_add64 (bas := .s) h96 hmul
    have hadd0 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t96 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-1)) t96)) = some 0 := by
      rw [hadd, Option.some.injEq, Int.add_emod_emod]
      have : ((mvi + 1) % 4 - 1) + -1 * ((mvi + 1) % 4 - 1) = 0 := by ring
      rw [this]; rfl
    have hc3 : evalIntRV rv env M₀ (.app2 (.setp .ge ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) t96 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-1)) t96)) (.const (-2147483648))) = some 1 := by
      have h := evalIntRV_setp_s64 (c := .ge) hadd0 (evalIntRV_const _ _ _ (-2147483648))
      rw [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), toSigned_w64_of_lt (by norm_num : (-2147483648 : ℤ) < 2 ^ 63)] at h
      simpa [Cmp.eval] using h
    rw [holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and hc1 hc2) hc3)]; rfl
  exact ⟨h85, h96, htr, hth⟩

theorem eval_nv_bcast16_val {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tRow t0 t3 t9 t10 tCta : SymTerm} {off s_wmax t : ℕ} {cta : ℤ}
    (hrow : evalIntRV rv env M₀ tRow = some ((t / 16 : ℕ) : ℤ))
    (h0 : evalIntRV rv env M₀ t0 = some 1) (h3 : evalIntRV rv env M₀ t3 = some 1)
    (h9 : evalIntRV rv env M₀ t9 = some 1) (h10 : evalIntRV rv env M₀ t10 = some 1)
    (hcta : evalIntRV rv env M₀ tCta = some cta)
    (ht : t < 256) (hoff : off % 64 = 0) (hoff_lt : off + 64 < 2 ^ 31) :
    let addr := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tRow (.const 2)) (.const (off : ℤ))
    let v := SymTerm.app2 (.ibin .xor ⟨.u, .w32⟩) addr (.const (off : ℤ))
    let p0 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 2)) (.const 1)) (.const 4)
    let p1 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 3)) (.const 1)) (.const 5)
    let p2 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 4)) (.const 1)) (.const 6)
    let p3 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 5)) (.const 1)) (.const 7)
    let tL := SymTerm.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) p0 p1) p2) p3
    let tAdj := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) tL (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tL (.const 31)) (.const 28))
    let tCond := SymTerm.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) t10
      (.app1 .pnot (.app2 (.pbin .or)
        (.app2 (.setp .gt ⟨.s, .w32⟩) tL (.const 255))
        (.app2 (.setp .ne ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) tL (.app2 (.ibin .and ⟨.b, .w32⟩) tAdj (.const 4294967280))) (.const 0)))))
      (.app2 (.setp .lt ⟨.u, .w64⟩) tL (.const 256)))
      (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tAdj (.const 4)) (.const 2)) (.const (off : ℤ))) addr)
    let tSel := SymTerm.app3 .selp
      (.app2 (.pbin .or)
        (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.zcmp .le) t10 t10) t0) t3) t9) tCond)
        (.app2 (.pbin .and) (.app2 (.setp .eq ⟨.s, .w64⟩) tL (.var .tid)) tCond))
      (.app2 (.cutValue s_wmax .w32) tCta tL)
      (.app1 (.initShared .w32) addr)
    evalIntRV rv env M₀ tSel = some (rv.cuts s_wmax cta ((t / 16) * 16)) := by
  intro addr v p0 p1 p2 p3 tL tAdj tCond tSel
  obtain ⟨haddr, htL⟩ := evalIntRV_row_bcast16_leader hrow ht hoff hoff_lt
  set L0 : ℕ := (t / 16) * 16
  have hL0_lt : L0 < 256 := by omega
  have hsh31 := evalIntRV_shr_s32_of_lt (k := 31) htL (evalIntRV_const _ _ _ 31) (by decide) (by omega) (by omega)
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)] at hsh31
  have hsh28 := evalIntRV_shr_u32 (k := 28) hsh31 (evalIntRV_const _ _ _ 28) (by decide) (by omega) (by omega)
  have htAdj : evalIntRV rv env M₀ tAdj = some (L0 : ℤ) := by
    have h := evalIntRV_add32_exact (bas := .s) htL hsh28 (by omega) (by omega)
    simpa using h
  have hgt : evalIntRV rv env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) tL (.const 255)) = some 0 := by
    have h := evalIntRV_setp_s32 (c := .gt) htL (evalIntRV_const _ _ _ 255)
    rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by norm_num)] at h
    simpa [Cmp.eval, show ¬((L0 : ℤ) > 255) by omega] using h
  have hand : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) tAdj (.const 4294967280)) = some (L0 : ℤ) := by
    have h := evalIntRV_and32 (bas := .b) htAdj (evalIntRV_const _ _ _ 4294967280) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]
    have : ∀ r : Fin 16, ((r.val * 16) &&& 4294967280) = r.val * 16 := by decide
    have h1 := this ⟨t / 16, by omega⟩
    exact_mod_cast h1
  have hsub : evalIntRV rv env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) tL (.app2 (.ibin .and ⟨.b, .w32⟩) tAdj (.const 4294967280))) = some 0 := by
    have h := evalIntRV_sub32_exact (bas := .s) htL hand (by omega) (by omega)
    simpa using h
  have hne : evalIntRV rv env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩)
      (.app2 (.ibin .sub ⟨.s, .w32⟩) tL (.app2 (.ibin .and ⟨.b, .w32⟩) tAdj (.const 4294967280))) (.const 0)) = some 0 := by
    have h := evalIntRV_setp_s32 (c := .ne) hsub (evalIntRV_const _ _ _ 0)
    simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using h
  have hnot : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.pbin .or)
      (.app2 (.setp .gt ⟨.s, .w32⟩) tL (.const 255))
      (.app2 (.setp .ne ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) tL (.app2 (.ibin .and ⟨.b, .w32⟩) tAdj (.const 4294967280))) (.const 0)))) = some 1 := by
    rw [evalIntRV_pnot (evalIntRV_pbin_or hgt hne)]; rfl
  have hlt256 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.u, .w64⟩) tL (.const 256)) = some 1 := by
    have h := evalIntRV_setp_u64 (c := .lt) htL (evalIntRV_const _ _ _ 256)
    simpa [Cmp.eval, show (L0 : ℤ) < 256 by omega] using h
  have hshr4 : evalIntRV rv env M₀ (.app2 (.shr ⟨.s, .w32⟩) tAdj (.const 4)) = some ((t / 16 : ℕ) : ℤ) := by
    have h := evalIntRV_shr_s32_of_lt (k := 4) htAdj (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; dsimp only [L0]; omega
  have hshl2 := evalIntRV_shl32_exact (bas := .b) (k := 2) hshr4 (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  have haddOff : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tAdj (.const 4)) (.const 2)) (.const (off : ℤ))) =
      some (((t / 16) * 4 + off : ℕ) : ℤ) := by
    have h := evalIntRV_add32_exact (bas := .s) hshl2 (evalIntRV_const _ _ _ (off : ℤ)) (by omega) (by omega)
    rw [h, Option.some.injEq]; push_cast; ring
  have heqAddr : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tAdj (.const 4)) (.const 2)) (.const (off : ℤ))) addr) = some 1 := by
    have h := evalIntRV_setp_s64 (c := .eq) haddOff haddr
    simpa [Cmp.eval] using h
  have htCond : evalIntRV rv env M₀ tCond = some 1 := by
    rw [evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and h10 hnot) hlt256) heqAddr]; rfl
  have hle10 : evalIntRV rv env M₀ (.app2 (.zcmp .le) t10 t10) = some 1 := by
    simpa [Cmp.eval] using evalIntRV_zcmp (c := .le) h10 h10
  have hleft : evalIntRV rv env M₀
      (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.zcmp .le) t10 t10) t0) t3) t9) tCond) = some 1 := by
    rw [evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and hle10 h0) h3) h9) htCond]; rfl
  have hor := evalIntRV_pbin_or_left (b := .app2 (.pbin .and) (.app2 (.setp .eq ⟨.s, .w64⟩) tL (.var .tid)) tCond) hleft
  dsimp only [tSel]
  rw [evalIntRV, evalRunVal_selp_true hor, ← evalIntRV]
  exact evalIntRV_cutValue hcta htL

theorem eval_nv_bcast8_val {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tRow t0 t3 t9 t10 tCta : SymTerm} {off s_wmax t : ℕ} {cta : ℤ}
    (hrow : evalIntRV rv env M₀ tRow = some ((t / 32 : ℕ) : ℤ))
    (h0 : evalIntRV rv env M₀ t0 = some 1) (h3 : evalIntRV rv env M₀ t3 = some 1)
    (h9 : evalIntRV rv env M₀ t9 = some 1) (h10 : evalIntRV rv env M₀ t10 = some 1)
    (hcta : evalIntRV rv env M₀ tCta = some cta)
    (ht : t < 256) (hoff : off % 32 = 0) (hoff_lt : off + 32 < 2 ^ 31) :
    let addr := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tRow (.const 2)) (.const (off : ℤ))
    let v := SymTerm.app2 (.ibin .xor ⟨.u, .w32⟩) addr (.const (off : ℤ))
    let p0 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 2)) (.const 1)) (.const 5)
    let p1 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 3)) (.const 1)) (.const 6)
    let p2 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 4)) (.const 1)) (.const 7)
    let tL := SymTerm.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) p0 p1) p2
    let tAdj := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) tL (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tL (.const 31)) (.const 27))
    let tCond := SymTerm.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) t10
      (.app1 .pnot (.app2 (.pbin .or)
        (.app2 (.setp .gt ⟨.s, .w32⟩) tL (.const 255))
        (.app2 (.setp .ne ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) tL (.app2 (.ibin .and ⟨.b, .w32⟩) tAdj (.const 4294967264))) (.const 0)))))
      (.app2 (.setp .lt ⟨.u, .w64⟩) tL (.const 256)))
      (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tAdj (.const 5)) (.const 2)) (.const (off : ℤ))) addr)
    let tSel := SymTerm.app3 .selp
      (.app2 (.pbin .or)
        (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.zcmp .le) t10 t10) t0) t3) t9) tCond)
        (.app2 (.pbin .and) (.app2 (.setp .eq ⟨.s, .w64⟩) tL (.var .tid)) tCond))
      (.app2 (.cutValue s_wmax .w32) tCta tL)
      (.app1 (.initShared .w32) addr)
    evalIntRV rv env M₀ tSel = some (rv.cuts s_wmax cta ((t / 32) * 32)) := by
  intro addr v p0 p1 p2 tL tAdj tCond tSel
  obtain ⟨haddr, htL⟩ := evalIntRV_row_bcast8_leader hrow ht hoff hoff_lt
  set L0 : ℕ := (t / 32) * 32
  have hL0_lt : L0 < 256 := by omega
  have hsh31 := evalIntRV_shr_s32_of_lt (k := 31) htL (evalIntRV_const _ _ _ 31) (by decide) (by omega) (by omega)
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)] at hsh31
  have hsh27 := evalIntRV_shr_u32 (k := 27) hsh31 (evalIntRV_const _ _ _ 27) (by decide) (by omega) (by omega)
  have htAdj : evalIntRV rv env M₀ tAdj = some (L0 : ℤ) := by
    have h := evalIntRV_add32_exact (bas := .s) htL hsh27 (by omega) (by omega)
    simpa using h
  have hgt : evalIntRV rv env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) tL (.const 255)) = some 0 := by
    have h := evalIntRV_setp_s32 (c := .gt) htL (evalIntRV_const _ _ _ 255)
    rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by norm_num)] at h
    simpa [Cmp.eval, show ¬((L0 : ℤ) > 255) by omega] using h
  have hand : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) tAdj (.const 4294967264)) = some (L0 : ℤ) := by
    have h := evalIntRV_and32 (bas := .b) htAdj (evalIntRV_const _ _ _ 4294967264) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]
    have : ∀ r : Fin 8, ((r.val * 32) &&& 4294967264) = r.val * 32 := by decide
    have h1 := this ⟨t / 32, by omega⟩
    exact_mod_cast h1
  have hsub : evalIntRV rv env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) tL (.app2 (.ibin .and ⟨.b, .w32⟩) tAdj (.const 4294967264))) = some 0 := by
    have h := evalIntRV_sub32_exact (bas := .s) htL hand (by omega) (by omega)
    simpa using h
  have hne : evalIntRV rv env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩)
      (.app2 (.ibin .sub ⟨.s, .w32⟩) tL (.app2 (.ibin .and ⟨.b, .w32⟩) tAdj (.const 4294967264))) (.const 0)) = some 0 := by
    have h := evalIntRV_setp_s32 (c := .ne) hsub (evalIntRV_const _ _ _ 0)
    simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using h
  have hnot : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.pbin .or)
      (.app2 (.setp .gt ⟨.s, .w32⟩) tL (.const 255))
      (.app2 (.setp .ne ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) tL (.app2 (.ibin .and ⟨.b, .w32⟩) tAdj (.const 4294967264))) (.const 0)))) = some 1 := by
    rw [evalIntRV_pnot (evalIntRV_pbin_or hgt hne)]; rfl
  have hlt256 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.u, .w64⟩) tL (.const 256)) = some 1 := by
    have h := evalIntRV_setp_u64 (c := .lt) htL (evalIntRV_const _ _ _ 256)
    simpa [Cmp.eval, show (L0 : ℤ) < 256 by omega] using h
  have hshr5 : evalIntRV rv env M₀ (.app2 (.shr ⟨.s, .w32⟩) tAdj (.const 5)) = some ((t / 32 : ℕ) : ℤ) := by
    have h := evalIntRV_shr_s32_of_lt (k := 5) htAdj (evalIntRV_const _ _ _ 5) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; dsimp only [L0]; omega
  have hshl2 := evalIntRV_shl32_exact (bas := .b) (k := 2) hshr5 (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  have haddOff : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tAdj (.const 5)) (.const 2)) (.const (off : ℤ))) =
      some (((t / 32) * 4 + off : ℕ) : ℤ) := by
    have h := evalIntRV_add32_exact (bas := .s) hshl2 (evalIntRV_const _ _ _ (off : ℤ)) (by omega) (by omega)
    rw [h, Option.some.injEq]; push_cast; ring
  have heqAddr : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tAdj (.const 5)) (.const 2)) (.const (off : ℤ))) addr) = some 1 := by
    have h := evalIntRV_setp_s64 (c := .eq) haddOff haddr
    simpa [Cmp.eval] using h
  have htCond : evalIntRV rv env M₀ tCond = some 1 := by
    rw [evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and h10 hnot) hlt256) heqAddr]; rfl
  have hle10 : evalIntRV rv env M₀ (.app2 (.zcmp .le) t10 t10) = some 1 := by
    simpa [Cmp.eval] using evalIntRV_zcmp (c := .le) h10 h10
  have hleft : evalIntRV rv env M₀
      (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.zcmp .le) t10 t10) t0) t3) t9) tCond) = some 1 := by
    rw [evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and hle10 h0) h3) h9) htCond]; rfl
  have hor := evalIntRV_pbin_or_left (b := .app2 (.pbin .and) (.app2 (.setp .eq ⟨.s, .w64⟩) tL (.var .tid)) tCond) hleft
  dsimp only [tSel]
  rw [evalIntRV, evalRunVal_selp_true hor, ← evalIntRV]
  exact evalIntRV_cutValue hcta htL

theorem eval_nv_bcast_tail_active {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tRow tMax : SymTerm} {row : ℤ}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B) (hb : cid.z = b)
    (hrow : evalIntRV rv env M₀ tRow = some row)
    (hmax : evalIntRV rv env M₀ tMax = some ((H : ℤ) * (seqlen_q b : ℤ)))
    (hrow0 : 0 ≤ row) (hrow_lt31 : row < 2 ^ 31) :
    let tZ := signedTerm (.var (.sreg .ctaidZ))
    let tRowGe := SymTerm.app1 .pnot (.app2 (.zcmp .lt) tRow tMax)
    evalIntRV rv env M₀
      (.app2 (.pbin .or)
        (.app1 .pnot (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const 0) tZ) (.app2 (.zcmp .lt) tZ (.var (.param 0 .w32)))))
        (.app2 (.pbin .or) tRowGe
          (.app2 (.zcmp .lt) tRow (.app2 (.zbin .mul .int) (.var (.param 80 .w32)) (.var (.param 88 .w32)))))) = some 1 := by
  intro tZ tRowGe
  have hp80 := evalIntRV_env_param (rv := rv) he M₀ F.hload_80
  have hp88 := evalIntRV_env_param (rv := rv) he M₀ F.hload_88
  have hmul : evalIntRV rv env M₀ (.app2 (.zbin .mul .int) (.var (.param 80 .w32)) (.var (.param 88 .w32))) =
      some ((H : ℤ) * (seqlen_q b : ℤ)) := by
    have h := evalIntRV_zbin_mul hp80 hp88
    rw [h, Option.some.injEq, ← (F.hseq_eq b).1, F.hH_eq]; ring
  have hlt1 := evalIntRV_zcmp (c := .lt) hrow hmax
  have hlt2 := evalIntRV_zcmp (c := .lt) hrow hmul
  by_cases hlt : row < (H : ℤ) * (seqlen_q b : ℤ)
  · simp only [Cmp.eval, hlt, decide_true, ↓reduceIte] at hlt2
    exact evalIntRV_pbin_or_right (evalIntRV_pbin_or_right hlt2)
  · simp only [Cmp.eval, hlt, decide_false, ↓reduceIte] at hlt1
    have hge1 : evalIntRV rv env M₀ tRowGe = some 1 := by rw [evalIntRV_pnot hlt1]; rfl
    exact evalIntRV_pbin_or_right (evalIntRV_pbin_or_left hge1)

theorem eval_nv_lse_writer {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (b : Fin B) (h_f : Fin H) (i_f : Fin (seqlen_q b))
    (hBM : BM = 16 ∨ BM = 8) :
    let oidx : List ℤ := [(b : ℤ), (h_f : ℤ), (i_f : ℤ)]
    let row : ℕ := (h_f : ℕ) * seqlen_q b + (i_f : ℕ)
    let rowW : ℕ := if BM = 16 then 16 else 32
    let modC : ℤ := if BM = 16 then 64 else 32
    let maskC : ℤ := if BM = 16 then 15 else 7
    let shC : ℤ := if BM = 16 then 4 else 5
    let t33 := SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 4)) (.const 4)
    let t34 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.const 4))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 1)) (.var (.param 176 .w32))) (.const 4))
    let t35 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) t34 (.const modC)
    let t36 := SymTerm.app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t35 (.const 2)) (.const maskC)) (.const shC)))
      (.const 0)
    evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t33 = some (b : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) oidx) M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t34 (.const modC)) = some ((row / BM : ℕ) : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t36 = some (((row % BM) * rowW : ℕ) : ℤ) := by
  intro oidx row rowW modC maskC shC t33 t34 t35 t36
  have hB := F.hB_lt; have hH := F.hH_lt; have hseq := F.hseq_lt b; have hml := F.hmax_idx_lt b
  have hh_lt : (h_f : ℤ) < (H : ℤ) := Nat.cast_lt.mpr h_f.isLt
  have hi_lt : (i_f : ℤ) < (seqlen_q b : ℤ) := Nat.cast_lt.mpr i_f.isLt
  have hrow_lt : (row : ℤ) < (H : ℤ) * (seqlen_q b : ℤ) := by
    have : ((h_f : ℤ) + 1) * (seqlen_q b : ℤ) ≤ (H : ℤ) * (seqlen_q b : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
    dsimp only [row]; push_cast; nlinarith
  have ho0 := evalIntRV_outIndex (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) (k := 0) rfl
  have ho1 := evalIntRV_outIndex (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) (k := 1) rfl
  have ho2 := evalIntRV_outIndex (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) (k := 2) rfl
  have hp176 := evalIntRV_param_atIndices (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) F.hload_176
  rw [F.h176_of_b b, ← (F.hseq_eq b).1] at hp176
  have ht33 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t33 = some (b : ℤ) := by
    have hm := evalIntRV_mulLo64_exact (bas := .s) ho0 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have hd := evalIntRV_div_u64 hm (evalIntRV_const _ _ _ 4) (by omega) (by omega) (by norm_num)
    rw [hd, Option.some.injEq]; omega
  have ht34 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t34 = some ((row : ℤ) * 4) := by
    have hm1 := evalIntRV_mulLo64_exact (bas := .s) ho1 hp176 (by positivity) (by nlinarith)
    have hm2 := evalIntRV_mulLo64_exact (bas := .s) hm1 (evalIntRV_const _ _ _ 4) (by positivity) (by nlinarith)
    have hm3 := evalIntRV_mulLo64_exact (bas := .s) ho2 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have ha := evalIntRV_add64_exact (bas := .s) hm3 hm2 (by positivity) (by nlinarith)
    rw [ha, Option.some.injEq]; dsimp only [row]; push_cast; ring
  refine ⟨ht33, ?_, ?_⟩
  · rcases hBM with rfl | rfl
    · dsimp only [modC]; simp only [↓reduceIte]
      have hd := evalIntRV_div_u64 ht34 (evalIntRV_const _ _ _ 64) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
    · dsimp only [modC]; simp only [show (8 : ℕ) ≠ 16 by decide, ↓reduceIte]
      have hd := evalIntRV_div_u64 ht34 (evalIntRV_const _ _ _ 32) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
  · rcases hBM with rfl | rfl
    · dsimp only [t36, t35, rowW, modC, maskC, shC]; simp only [↓reduceIte]
      have hr := evalIntRV_rem_u64 ht34 (evalIntRV_const _ _ _ 64) (by omega) (by norm_num) (by norm_num)
      have hr_eq : (row : ℤ) * 4 % 64 = ((row % 16 : ℕ) : ℤ) * 4 := by omega
      rw [hr_eq] at hr
      have hsh := evalIntRV_shr_u64 (k := 2) hr (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
      have hq : ((row % 16 : ℕ) : ℤ) * 4 / 2 ^ 2 = ((row % 16 : ℕ) : ℤ) := by omega
      rw [hq] at hsh
      have ha := evalIntRV_and64 (bas := .u) hsh (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
      have ha_eq : (((row % 16 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat) = row % 16 := by
        rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 from rfl]
        have : ∀ n : Fin 16, (n.val &&& 15) = n.val := by decide
        exact this ⟨row % 16, Nat.mod_lt _ (by decide)⟩
      rw [ha_eq] at ha
      have hsl := evalIntRV_shl64 (bas := .u) (k := 4) ha (evalIntRV_const _ _ _ 4) (by decide)
      have hsl_eq : (((row % 16 : ℕ) : ℤ) * 2 ^ 4 % 2 ^ 64) = (((row % 16) * 16 : ℕ) : ℤ) := by omega
      rw [hsl_eq] at hsl
      have ho1' := evalIntRV_or64 (bas := .u) (evalIntRV_const _ _ _ 0) hsl (by norm_num) (by norm_num) (by omega) (by omega)
      simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at ho1'
      have ho2' := evalIntRV_or64 (bas := .u) ho1' (evalIntRV_const _ _ _ 0) (by omega) (by omega) (by norm_num) (by norm_num)
      rw [Int.toNat_natCast, Int.toNat_zero, Nat.or_zero] at ho2'; exact ho2'
    · dsimp only [t36, t35, rowW, modC, maskC, shC]; simp only [show (8 : ℕ) ≠ 16 by decide, ↓reduceIte]
      have hr := evalIntRV_rem_u64 ht34 (evalIntRV_const _ _ _ 32) (by omega) (by norm_num) (by norm_num)
      have hr_eq : (row : ℤ) * 4 % 32 = ((row % 8 : ℕ) : ℤ) * 4 := by omega
      rw [hr_eq] at hr
      have hsh := evalIntRV_shr_u64 (k := 2) hr (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
      have hq : ((row % 8 : ℕ) : ℤ) * 4 / 2 ^ 2 = ((row % 8 : ℕ) : ℤ) := by omega
      rw [hq] at hsh
      have ha := evalIntRV_and64 (bas := .u) hsh (evalIntRV_const _ _ _ 7) (by omega) (by omega) (by norm_num) (by norm_num)
      have ha_eq : (((row % 8 : ℕ) : ℤ).toNat &&& (7 : ℤ).toNat) = row % 8 := by
        rw [Int.toNat_natCast, show (7 : ℤ).toNat = 7 from rfl]
        have : ∀ n : Fin 8, (n.val &&& 7) = n.val := by decide
        exact this ⟨row % 8, Nat.mod_lt _ (by decide)⟩
      rw [ha_eq] at ha
      have hsl := evalIntRV_shl64 (bas := .u) (k := 5) ha (evalIntRV_const _ _ _ 5) (by decide)
      have hsl_eq : (((row % 8 : ℕ) : ℤ) * 2 ^ 5 % 2 ^ 64) = (((row % 8) * 32 : ℕ) : ℤ) := by omega
      rw [hsl_eq] at hsl
      have ho1' := evalIntRV_or64 (bas := .u) (evalIntRV_const _ _ _ 0) hsl (by norm_num) (by norm_num) (by omega) (by omega)
      simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at ho1'
      have ho2' := evalIntRV_or64 (bas := .u) ho1' (evalIntRV_const _ _ _ 0) (by omega) (by omega) (by norm_num) (by norm_num)
      rw [Int.toNat_natCast, Int.toNat_zero, Nat.or_zero] at ho2'; exact ho2'

theorem eval_nv_o_writer_f16 {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) (d_f : Fin Dv)
    (hBMBK : (BM = 16 ∧ BK = 64) ∨ (BM = 8 ∧ BK = 128)) :
    let oidx : List ℤ := [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]
    let row : ℕ := (h_f : ℕ) * seqlen_q b + (i_f : ℕ)
    let rowW : ℕ := if BM = 16 then 16 else 32
    let modD : ℤ := if BM = 16 then 128 else 256
    let modR : ℤ := if BM = 16 then 32 else 16
    let maskD : ℤ := if BM = 16 then 15 else 31
    let maskR : ℤ := if BM = 16 then 15 else 7
    let shR : ℤ := if BM = 16 then 4 else 5
    let t22 := SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)
    let t33 := SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 4)) (.const 4)
    let t52 := SymTerm.app3 .selp t22
      (.app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 2)) (.const 2)) t33
    let t53 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.zbin .emod .int) (.var (.outIndex 3)) (.const 2)) (.const (-2)))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 3)) (.const 2))
    let t54 := SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) t53 (.const modD)
    let t55 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.var (.param 176 .w32))) (.const 2))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 1)) (.const 2))
    let t56 := SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) t55 (.const modR)
    let t57 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) t53 (.const modD)
    let t58 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) t55 (.const modR)
    let t59 := SymTerm.app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩)
        (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
          (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t57 (.const 3)) (.const maskD)) (.const 0)))
        (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t58 (.const 1)) (.const maskR)) (.const shR)))
      (.const 0)
    evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t52 = some (b : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t54 = some (((d_f : ℕ) / BK : ℕ) : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t56 = some ((row / BM : ℕ) : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t59 = some (((row % BM) * rowW + ((d_f : ℕ) % BK) / 4 : ℕ) : ℤ) := by
  intro oidx row rowW modD modR maskD maskR shR t22 t33 t52 t53 t54 t55 t56 t57 t58 t59
  have hB := F.hB_lt; have hH := F.hH_lt; have hseq := F.hseq_lt b; have hDv := F.hDv_lt; have hml := F.hmax_idx_lt b
  have hh_lt : (h_f : ℤ) < (H : ℤ) := Nat.cast_lt.mpr h_f.isLt
  have hi_lt : (i_f : ℤ) < (seqlen_q b : ℤ) := Nat.cast_lt.mpr i_f.isLt
  have hd_lt : (d_f : ℤ) < (Dv : ℤ) := Nat.cast_lt.mpr d_f.isLt
  have hrow_lt : (row : ℤ) < (H : ℤ) * (seqlen_q b : ℤ) := by
    have : ((h_f : ℤ) + 1) * (seqlen_q b : ℤ) ≤ (H : ℤ) * (seqlen_q b : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
    dsimp only [row]; push_cast; nlinarith
  have ho0 := evalIntRV_outIndex (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) (k := 0) rfl
  have ho1 := evalIntRV_outIndex (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) (k := 1) rfl
  have ho2 := evalIntRV_outIndex (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) (k := 2) rfl
  have ho3 := evalIntRV_outIndex (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) (k := 3) rfl
  have hp176 := evalIntRV_param_atIndices (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) F.hload_176
  rw [F.h176_of_b b, ← (F.hseq_eq b).1] at hp176
  have ht52 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t52 = some (b : ℤ) := by
    have hp224 := evalIntRV_param_atIndices (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) F.hload_224
    have h22 := evalIntRV_setp_s64 (c := .eq) hp224 (evalIntRV_const _ _ _ 0)
    have hbr1 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀
        (.app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 2)) (.const 2)) = some (b : ℤ) := by
      have hm := evalIntRV_mulLo64_exact (bas := .s) ho0 (evalIntRV_const _ _ _ 2) (by omega) (by omega)
      have hd := evalIntRV_div_u64 hm (evalIntRV_const _ _ _ 2) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
    have hbr2 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t33 = some (b : ℤ) := by
      have hm := evalIntRV_mulLo64_exact (bas := .s) ho0 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
      have hd := evalIntRV_div_u64 hm (evalIntRV_const _ _ _ 4) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
    by_cases hcond : Cmp.eval .eq (toSigned .w64 (paramInt L 224 .w64)) (toSigned .w64 0) = true
    · simp only [hcond, ↓reduceIte] at h22
      dsimp only [t52]; rw [evalIntRV, evalRunVal_selp_true h22, ← evalIntRV]; exact hbr1
    · rw [Bool.not_eq_true] at hcond; simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h22
      dsimp only [t52]; rw [evalIntRV, evalRunVal_selp_false h22 (by decide), ← evalIntRV]; exact hbr2
  have ht53 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t53 = some (((d_f : ℕ) / 2 : ℕ) * 4 : ℤ) := by
    have hmod := evalIntRV_zbin_emod ho3 (evalIntRV_const _ _ _ 2)
    have hm1 := evalIntRV_mulLo64 (bas := .s) hmod (evalIntRV_const _ _ _ (-2))
    have hm2 := evalIntRV_mulLo64_exact (bas := .s) ho3 (evalIntRV_const _ _ _ 2) (by omega) (by omega)
    have ha := evalIntRV_add64 (bas := .s) hm1 hm2
    rw [ha, Option.some.injEq, Int.emod_add_emod]
    have hval : (d_f : ℤ) % 2 * -2 + (d_f : ℤ) * 2 = (((d_f : ℕ) / 2 : ℕ) : ℤ) * 4 := by omega
    rw [hval, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht55 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t55 = some ((row : ℤ) * 2) := by
    have hm1 := evalIntRV_mulLo64_exact (bas := .s) ho2 hp176 (by positivity) (by nlinarith)
    have hm2 := evalIntRV_mulLo64_exact (bas := .s) hm1 (evalIntRV_const _ _ _ 2) (by positivity) (by nlinarith)
    have hm3 := evalIntRV_mulLo64_exact (bas := .s) ho1 (evalIntRV_const _ _ _ 2) (by omega) (by omega)
    have ha := evalIntRV_add64_exact (bas := .s) hm2 hm3 (by positivity) (by nlinarith)
    rw [ha, Option.some.injEq]; dsimp only [row]; push_cast; ring
  rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only [t54, t56, t57, t58, t59, rowW, modD, modR, maskD, maskR, shR]; simp only [↓reduceIte]
    have ht54 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t53 (.const 128)) =
        some (((d_f : ℕ) / 64 : ℕ) : ℤ) := by
      have hd := evalIntRV_div_u64 ht53 (evalIntRV_const _ _ _ 128) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
    have ht56 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t55 (.const 32)) =
        some ((row / 16 : ℕ) : ℤ) := by
      have hd := evalIntRV_div_u64 ht55 (evalIntRV_const _ _ _ 32) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
    have hremD := evalIntRV_rem_u64 ht53 (evalIntRV_const _ _ _ 128) (by omega) (by norm_num) (by norm_num)
    have hremD_eq : (((d_f : ℕ) / 2 : ℕ) * 4 : ℤ) % 128 = ((((d_f : ℕ) % 64) / 2 : ℕ) : ℤ) * 4 := by omega
    rw [hremD_eq] at hremD
    have hshD := evalIntRV_shr_u64 (k := 3) hremD (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
    have hqD : ((((d_f : ℕ) % 64) / 2 : ℕ) : ℤ) * 4 / 2 ^ 3 = ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) := by omega
    rw [hqD] at hshD
    have haD := evalIntRV_and64 (bas := .u) hshD (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
    have haD_eq : (((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat) = ((d_f : ℕ) % 64) / 4 := by
      rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 from rfl]
      have : ∀ n : Fin 16, (n.val &&& 15) = n.val := by decide
      exact this ⟨((d_f : ℕ) % 64) / 4, by omega⟩
    rw [haD_eq] at haD
    have hslD := evalIntRV_shl64 (bas := .u) (k := 0) haD (evalIntRV_const _ _ _ 0) (by decide)
    have hslD_eq : ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) * 2 ^ 0 % 2 ^ 64 = ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) := by omega
    rw [hslD_eq] at hslD
    have hremR := evalIntRV_rem_u64 ht55 (evalIntRV_const _ _ _ 32) (by omega) (by norm_num) (by norm_num)
    have hremR_eq : (row : ℤ) * 2 % 32 = ((row % 16 : ℕ) : ℤ) * 2 := by omega
    rw [hremR_eq] at hremR
    have hshR := evalIntRV_shr_u64 (k := 1) hremR (evalIntRV_const _ _ _ 1) (by decide) (by omega) (by omega)
    have hqR : ((row % 16 : ℕ) : ℤ) * 2 / 2 ^ 1 = ((row % 16 : ℕ) : ℤ) := by omega
    rw [hqR] at hshR
    have haR := evalIntRV_and64 (bas := .u) hshR (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
    have haR_eq : (((row % 16 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat) = row % 16 := by
      rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 from rfl]
      have : ∀ n : Fin 16, (n.val &&& 15) = n.val := by decide
      exact this ⟨row % 16, Nat.mod_lt _ (by decide)⟩
    rw [haR_eq] at haR
    have hslR := evalIntRV_shl64 (bas := .u) (k := 4) haR (evalIntRV_const _ _ _ 4) (by decide)
    have hslR_eq : ((row % 16 : ℕ) : ℤ) * 2 ^ 4 % 2 ^ 64 = (((row % 16) * 16 : ℕ) : ℤ) := by omega
    rw [hslR_eq] at hslR
    have ho1' := evalIntRV_or64 (bas := .u) (evalIntRV_const _ _ _ 0) hslD (by norm_num) (by norm_num) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at ho1'
    have ho2' := evalIntRV_or64 (bas := .u) ho1' hslR (by omega) (by omega) (by omega) (by omega)
    have hor_eq : ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ).toNat ||| (((row % 16) * 16 : ℕ) : ℤ).toNat =
        (row % 16) * 16 + ((d_f : ℕ) % 64) / 4 := by
      simp only [Int.toNat_natCast]
      have : ∀ a b : Fin 16, (a.val ||| (b.val * 16)) = b.val * 16 + a.val := by decide
      exact this ⟨((d_f : ℕ) % 64) / 4, by omega⟩ ⟨row % 16, Nat.mod_lt _ (by decide)⟩
    rw [hor_eq] at ho2'
    have ho3' := evalIntRV_or64 (bas := .u) ho2' (evalIntRV_const _ _ _ 0) (by omega) (by omega) (by norm_num) (by norm_num)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at ho3'
    exact ⟨ht52, ht54, ht56, ho3'⟩
  · dsimp only [t54, t56, t57, t58, t59, rowW, modD, modR, maskD, maskR, shR]
    simp only [show (8 : ℕ) ≠ 16 by decide, ↓reduceIte]
    have ht54 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t53 (.const 256)) =
        some (((d_f : ℕ) / 128 : ℕ) : ℤ) := by
      have hd := evalIntRV_div_u64 ht53 (evalIntRV_const _ _ _ 256) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
    have ht56 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t55 (.const 16)) =
        some ((row / 8 : ℕ) : ℤ) := by
      have hd := evalIntRV_div_u64 ht55 (evalIntRV_const _ _ _ 16) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
    have hremD := evalIntRV_rem_u64 ht53 (evalIntRV_const _ _ _ 256) (by omega) (by norm_num) (by norm_num)
    have hremD_eq : (((d_f : ℕ) / 2 : ℕ) * 4 : ℤ) % 256 = ((((d_f : ℕ) % 128) / 2 : ℕ) : ℤ) * 4 := by omega
    rw [hremD_eq] at hremD
    have hshD := evalIntRV_shr_u64 (k := 3) hremD (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
    have hqD : ((((d_f : ℕ) % 128) / 2 : ℕ) : ℤ) * 4 / 2 ^ 3 = ((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ) := by omega
    rw [hqD] at hshD
    have haD := evalIntRV_and64 (bas := .u) hshD (evalIntRV_const _ _ _ 31) (by omega) (by omega) (by norm_num) (by norm_num)
    have haD_eq : (((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ).toNat &&& (31 : ℤ).toNat) = ((d_f : ℕ) % 128) / 4 := by
      rw [Int.toNat_natCast, show (31 : ℤ).toNat = 31 from rfl]
      have : ∀ n : Fin 32, (n.val &&& 31) = n.val := by decide
      exact this ⟨((d_f : ℕ) % 128) / 4, by omega⟩
    rw [haD_eq] at haD
    have hslD := evalIntRV_shl64 (bas := .u) (k := 0) haD (evalIntRV_const _ _ _ 0) (by decide)
    have hslD_eq : ((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ) * 2 ^ 0 % 2 ^ 64 = ((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ) := by omega
    rw [hslD_eq] at hslD
    have hremR := evalIntRV_rem_u64 ht55 (evalIntRV_const _ _ _ 16) (by omega) (by norm_num) (by norm_num)
    have hremR_eq : (row : ℤ) * 2 % 16 = ((row % 8 : ℕ) : ℤ) * 2 := by omega
    rw [hremR_eq] at hremR
    have hshR := evalIntRV_shr_u64 (k := 1) hremR (evalIntRV_const _ _ _ 1) (by decide) (by omega) (by omega)
    have hqR : ((row % 8 : ℕ) : ℤ) * 2 / 2 ^ 1 = ((row % 8 : ℕ) : ℤ) := by omega
    rw [hqR] at hshR
    have haR := evalIntRV_and64 (bas := .u) hshR (evalIntRV_const _ _ _ 7) (by omega) (by omega) (by norm_num) (by norm_num)
    have haR_eq : (((row % 8 : ℕ) : ℤ).toNat &&& (7 : ℤ).toNat) = row % 8 := by
      rw [Int.toNat_natCast, show (7 : ℤ).toNat = 7 from rfl]
      have : ∀ n : Fin 8, (n.val &&& 7) = n.val := by decide
      exact this ⟨row % 8, Nat.mod_lt _ (by decide)⟩
    rw [haR_eq] at haR
    have hslR := evalIntRV_shl64 (bas := .u) (k := 5) haR (evalIntRV_const _ _ _ 5) (by decide)
    have hslR_eq : ((row % 8 : ℕ) : ℤ) * 2 ^ 5 % 2 ^ 64 = (((row % 8) * 32 : ℕ) : ℤ) := by omega
    rw [hslR_eq] at hslR
    have ho1' := evalIntRV_or64 (bas := .u) (evalIntRV_const _ _ _ 0) hslD (by norm_num) (by norm_num) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at ho1'
    have ho2' := evalIntRV_or64 (bas := .u) ho1' hslR (by omega) (by omega) (by omega) (by omega)
    have hor_eq : ((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ).toNat ||| (((row % 8) * 32 : ℕ) : ℤ).toNat =
        (row % 8) * 32 + ((d_f : ℕ) % 128) / 4 := by
      simp only [Int.toNat_natCast]
      have : ∀ (a : Fin 32) (b : Fin 8), (a.val ||| (b.val * 32)) = b.val * 32 + a.val := by decide
      exact this ⟨((d_f : ℕ) % 128) / 4, by omega⟩ ⟨row % 8, Nat.mod_lt _ (by decide)⟩
    rw [hor_eq] at ho2'
    have ho3' := evalIntRV_or64 (bas := .u) ho2' (evalIntRV_const _ _ _ 0) (by omega) (by omega) (by norm_num) (by norm_num)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at ho3'
    exact ⟨ht52, ht54, ht56, ho3'⟩

theorem eval_nv_o_writer_fp32 {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) (d_f : Fin Dv)
    (hBMBK : (BM = 16 ∧ BK = 64) ∨ (BM = 8 ∧ BK = 128)) :
    let oidx : List ℤ := [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]
    let row : ℕ := (h_f : ℕ) * seqlen_q b + (i_f : ℕ)
    let rowW : ℕ := if BM = 16 then 16 else 32
    let modD : ℤ := if BM = 16 then 256 else 512
    let modR : ℤ := if BM = 16 then 64 else 32
    let maskD : ℤ := if BM = 16 then 15 else 31
    let maskR : ℤ := if BM = 16 then 15 else 7
    let shR : ℤ := if BM = 16 then 4 else 5
    let t33 := SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 4)) (.const 4)
    let t52 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 3)) (.const 4))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-4)) (.app2 (.zbin .emod .int) (.var (.outIndex 3)) (.const 4)))
    let t53 := SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) t52 (.const modD)
    let t54 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.var (.param 176 .w32))) (.const 4))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 1)) (.const 4))
    let t55 := SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) t54 (.const modR)
    let t56 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) t52 (.const modD)
    let t57 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) t54 (.const modR)
    let t58 := SymTerm.app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩)
        (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
          (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t56 (.const 4)) (.const maskD)) (.const 0)))
        (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t57 (.const 2)) (.const maskR)) (.const shR)))
      (.const 0)
    evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t33 = some (b : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t53 = some (((d_f : ℕ) / BK : ℕ) : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t55 = some ((row / BM : ℕ) : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t58 = some (((row % BM) * rowW + ((d_f : ℕ) % BK) / 4 : ℕ) : ℤ) := by
  intro oidx row rowW modD modR maskD maskR shR t33 t52 t53 t54 t55 t56 t57 t58
  have hB := F.hB_lt; have hH := F.hH_lt; have hseq := F.hseq_lt b; have hDv := F.hDv_lt; have hml := F.hmax_idx_lt b
  have hh_lt : (h_f : ℤ) < (H : ℤ) := Nat.cast_lt.mpr h_f.isLt
  have hi_lt : (i_f : ℤ) < (seqlen_q b : ℤ) := Nat.cast_lt.mpr i_f.isLt
  have hd_lt : (d_f : ℤ) < (Dv : ℤ) := Nat.cast_lt.mpr d_f.isLt
  have hrow_lt : (row : ℤ) < (H : ℤ) * (seqlen_q b : ℤ) := by
    have : ((h_f : ℤ) + 1) * (seqlen_q b : ℤ) ≤ (H : ℤ) * (seqlen_q b : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
    dsimp only [row]; push_cast; nlinarith
  have ho0 := evalIntRV_outIndex (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) (k := 0) rfl
  have ho1 := evalIntRV_outIndex (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) (k := 1) rfl
  have ho2 := evalIntRV_outIndex (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) (k := 2) rfl
  have ho3 := evalIntRV_outIndex (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) (k := 3) rfl
  have hp176 := evalIntRV_param_atIndices (rv := rv) (L := L) (M₀ := M₀) (idx := oidx) F.hload_176
  rw [F.h176_of_b b, ← (F.hseq_eq b).1] at hp176
  have ht33 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t33 = some (b : ℤ) := by
    have hm := evalIntRV_mulLo64_exact (bas := .s) ho0 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have hd := evalIntRV_div_u64 hm (evalIntRV_const _ _ _ 4) (by omega) (by omega) (by norm_num)
    rw [hd, Option.some.injEq]; omega
  have ht52 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t52 = some (((d_f : ℕ) / 4 : ℕ) * 16 : ℤ) := by
    have hm1 := evalIntRV_mulLo64_exact (bas := .s) ho3 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have hmod := evalIntRV_zbin_emod ho3 (evalIntRV_const _ _ _ 4)
    have hm2 := evalIntRV_mulLo64 (bas := .s) (evalIntRV_const _ _ _ (-4)) hmod
    have ha := evalIntRV_add64 (bas := .s) hm1 hm2
    rw [ha, Option.some.injEq, Int.add_emod_emod]
    have hval : (d_f : ℤ) * 4 + -4 * ((d_f : ℤ) % 4) = (((d_f : ℕ) / 4 : ℕ) : ℤ) * 16 := by omega
    rw [hval, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht54 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ t54 = some ((row : ℤ) * 4) := by
    have hm1 := evalIntRV_mulLo64_exact (bas := .s) ho2 hp176 (by positivity) (by nlinarith)
    have hm2 := evalIntRV_mulLo64_exact (bas := .s) hm1 (evalIntRV_const _ _ _ 4) (by positivity) (by nlinarith)
    have hm3 := evalIntRV_mulLo64_exact (bas := .s) ho1 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have ha := evalIntRV_add64_exact (bas := .s) hm2 hm3 (by positivity) (by nlinarith)
    rw [ha, Option.some.injEq]; dsimp only [row]; push_cast; ring
  rcases hBMBK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only [t53, t55, t56, t57, t58, rowW, modD, modR, maskD, maskR, shR]; simp only [↓reduceIte]
    have ht53 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t52 (.const 256)) =
        some (((d_f : ℕ) / 64 : ℕ) : ℤ) := by
      have hd := evalIntRV_div_u64 ht52 (evalIntRV_const _ _ _ 256) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
    have ht55 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t54 (.const 64)) =
        some ((row / 16 : ℕ) : ℤ) := by
      have hd := evalIntRV_div_u64 ht54 (evalIntRV_const _ _ _ 64) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
    have hremD := evalIntRV_rem_u64 ht52 (evalIntRV_const _ _ _ 256) (by omega) (by norm_num) (by norm_num)
    have hremD_eq : (((d_f : ℕ) / 4 : ℕ) * 16 : ℤ) % 256 = ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) * 16 := by omega
    rw [hremD_eq] at hremD
    have hshD := evalIntRV_shr_u64 (k := 4) hremD (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    have hqD : ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) * 16 / 2 ^ 4 = ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) := by omega
    rw [hqD] at hshD
    have haD := evalIntRV_and64 (bas := .u) hshD (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
    have haD_eq : (((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat) = ((d_f : ℕ) % 64) / 4 := by
      rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 from rfl]
      have : ∀ n : Fin 16, (n.val &&& 15) = n.val := by decide
      exact this ⟨((d_f : ℕ) % 64) / 4, by omega⟩
    rw [haD_eq] at haD
    have hslD := evalIntRV_shl64 (bas := .u) (k := 0) haD (evalIntRV_const _ _ _ 0) (by decide)
    have hslD_eq : ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) * 2 ^ 0 % 2 ^ 64 = ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) := by omega
    rw [hslD_eq] at hslD
    have hremR := evalIntRV_rem_u64 ht54 (evalIntRV_const _ _ _ 64) (by omega) (by norm_num) (by norm_num)
    have hremR_eq : (row : ℤ) * 4 % 64 = ((row % 16 : ℕ) : ℤ) * 4 := by omega
    rw [hremR_eq] at hremR
    have hshR := evalIntRV_shr_u64 (k := 2) hremR (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
    have hqR : ((row % 16 : ℕ) : ℤ) * 4 / 2 ^ 2 = ((row % 16 : ℕ) : ℤ) := by omega
    rw [hqR] at hshR
    have haR := evalIntRV_and64 (bas := .u) hshR (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
    have haR_eq : (((row % 16 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat) = row % 16 := by
      rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 from rfl]
      have : ∀ n : Fin 16, (n.val &&& 15) = n.val := by decide
      exact this ⟨row % 16, Nat.mod_lt _ (by decide)⟩
    rw [haR_eq] at haR
    have hslR := evalIntRV_shl64 (bas := .u) (k := 4) haR (evalIntRV_const _ _ _ 4) (by decide)
    have hslR_eq : ((row % 16 : ℕ) : ℤ) * 2 ^ 4 % 2 ^ 64 = (((row % 16) * 16 : ℕ) : ℤ) := by omega
    rw [hslR_eq] at hslR
    have ho1' := evalIntRV_or64 (bas := .u) (evalIntRV_const _ _ _ 0) hslD (by norm_num) (by norm_num) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at ho1'
    have ho2' := evalIntRV_or64 (bas := .u) ho1' hslR (by omega) (by omega) (by omega) (by omega)
    have hor_eq : ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ).toNat ||| (((row % 16) * 16 : ℕ) : ℤ).toNat =
        (row % 16) * 16 + ((d_f : ℕ) % 64) / 4 := by
      simp only [Int.toNat_natCast]
      have : ∀ a b : Fin 16, (a.val ||| (b.val * 16)) = b.val * 16 + a.val := by decide
      exact this ⟨((d_f : ℕ) % 64) / 4, by omega⟩ ⟨row % 16, Nat.mod_lt _ (by decide)⟩
    rw [hor_eq] at ho2'
    have ho3' := evalIntRV_or64 (bas := .u) ho2' (evalIntRV_const _ _ _ 0) (by omega) (by omega) (by norm_num) (by norm_num)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at ho3'
    exact ⟨ht33, ht53, ht55, ho3'⟩
  · dsimp only [t53, t55, t56, t57, t58, rowW, modD, modR, maskD, maskR, shR]
    simp only [show (8 : ℕ) ≠ 16 by decide, ↓reduceIte]
    have ht53 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t52 (.const 512)) =
        some (((d_f : ℕ) / 128 : ℕ) : ℤ) := by
      have hd := evalIntRV_div_u64 ht52 (evalIntRV_const _ _ _ 512) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
    have ht55 : evalIntRV rv (atIndices (launchEnv L) oidx) M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t54 (.const 32)) =
        some ((row / 8 : ℕ) : ℤ) := by
      have hd := evalIntRV_div_u64 ht54 (evalIntRV_const _ _ _ 32) (by omega) (by omega) (by norm_num)
      rw [hd, Option.some.injEq]; omega
    have hremD := evalIntRV_rem_u64 ht52 (evalIntRV_const _ _ _ 512) (by omega) (by norm_num) (by norm_num)
    have hremD_eq : (((d_f : ℕ) / 4 : ℕ) * 16 : ℤ) % 512 = ((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ) * 16 := by omega
    rw [hremD_eq] at hremD
    have hshD := evalIntRV_shr_u64 (k := 4) hremD (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    have hqD : ((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ) * 16 / 2 ^ 4 = ((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ) := by omega
    rw [hqD] at hshD
    have haD := evalIntRV_and64 (bas := .u) hshD (evalIntRV_const _ _ _ 31) (by omega) (by omega) (by norm_num) (by norm_num)
    have haD_eq : (((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ).toNat &&& (31 : ℤ).toNat) = ((d_f : ℕ) % 128) / 4 := by
      rw [Int.toNat_natCast, show (31 : ℤ).toNat = 31 from rfl]
      have : ∀ n : Fin 32, (n.val &&& 31) = n.val := by decide
      exact this ⟨((d_f : ℕ) % 128) / 4, by omega⟩
    rw [haD_eq] at haD
    have hslD := evalIntRV_shl64 (bas := .u) (k := 0) haD (evalIntRV_const _ _ _ 0) (by decide)
    have hslD_eq : ((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ) * 2 ^ 0 % 2 ^ 64 = ((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ) := by omega
    rw [hslD_eq] at hslD
    have hremR := evalIntRV_rem_u64 ht54 (evalIntRV_const _ _ _ 32) (by omega) (by norm_num) (by norm_num)
    have hremR_eq : (row : ℤ) * 4 % 32 = ((row % 8 : ℕ) : ℤ) * 4 := by omega
    rw [hremR_eq] at hremR
    have hshR := evalIntRV_shr_u64 (k := 2) hremR (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
    have hqR : ((row % 8 : ℕ) : ℤ) * 4 / 2 ^ 2 = ((row % 8 : ℕ) : ℤ) := by omega
    rw [hqR] at hshR
    have haR := evalIntRV_and64 (bas := .u) hshR (evalIntRV_const _ _ _ 7) (by omega) (by omega) (by norm_num) (by norm_num)
    have haR_eq : (((row % 8 : ℕ) : ℤ).toNat &&& (7 : ℤ).toNat) = row % 8 := by
      rw [Int.toNat_natCast, show (7 : ℤ).toNat = 7 from rfl]
      have : ∀ n : Fin 8, (n.val &&& 7) = n.val := by decide
      exact this ⟨row % 8, Nat.mod_lt _ (by decide)⟩
    rw [haR_eq] at haR
    have hslR := evalIntRV_shl64 (bas := .u) (k := 5) haR (evalIntRV_const _ _ _ 5) (by decide)
    have hslR_eq : ((row % 8 : ℕ) : ℤ) * 2 ^ 5 % 2 ^ 64 = (((row % 8) * 32 : ℕ) : ℤ) := by omega
    rw [hslR_eq] at hslR
    have ho1' := evalIntRV_or64 (bas := .u) (evalIntRV_const _ _ _ 0) hslD (by norm_num) (by norm_num) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at ho1'
    have ho2' := evalIntRV_or64 (bas := .u) ho1' hslR (by omega) (by omega) (by omega) (by omega)
    have hor_eq : ((((d_f : ℕ) % 128) / 4 : ℕ) : ℤ).toNat ||| (((row % 8) * 32 : ℕ) : ℤ).toNat =
        (row % 8) * 32 + ((d_f : ℕ) % 128) / 4 := by
      simp only [Int.toNat_natCast]
      have : ∀ (a : Fin 32) (b : Fin 8), (a.val ||| (b.val * 32)) = b.val * 32 + a.val := by decide
      exact this ⟨((d_f : ℕ) % 128) / 4, by omega⟩ ⟨row % 8, Nat.mod_lt _ (by decide)⟩
    rw [hor_eq] at ho2'
    have ho3' := evalIntRV_or64 (bas := .u) ho2' (evalIntRV_const _ _ _ 0) (by omega) (by omega) (by norm_num) (by norm_num)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.or_zero] at ho3'
    exact ⟨ht33, ht53, ht55, ho3'⟩

theorem holdsInRV_pnot_or_elim {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (h : HoldsInRV rv env M (.app1 .pnot (.app2 (.pbin .or) a b))) :
    evalIntRV rv env M a ≠ some 1 ∧ evalIntRV rv env M b ≠ some 1 :=
  ⟨fun ha => by rw [holdsInRV_pnot_iff (evalIntRV_pbin_or_left ha)] at h; omega,
   fun hb => by rw [holdsInRV_pnot_iff (evalIntRV_pbin_or_right hb)] at h; omega⟩

theorem evalIntRV_nv_divmod_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rowE : SymTerm} {row : ℤ}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (hrowE : evalIntRV rv env M₀ rowE = some row)
    (hseq_pos : 0 < (seqlen_q b : ℤ)) (hrow0 : 0 ≤ row) (hrow_lt : row < (H : ℤ) * (seqlen_q b : ℤ)) :
    let tSeq := SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 176 .w32))
    let tS := signedTerm rowE
    evalIntRV rv env M₀ tSeq = some (seqlen_q b : ℤ) ∧
    evalIntRV rv env M₀ (.app2 (.zbin .ediv .int) tS tSeq) = some (row / (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ (.app2 (.zbin .emod .int) tS tSeq) = some (row % (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.zbin .ediv .int) tS tSeq)) =
      some (row / (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.zbin .emod .int) tS tSeq)) =
      some (row % (seqlen_q b : ℤ)) := by
  intro tSeq tS
  have hml := F.hmax_idx_lt b; have hH := F.hH_lt; have hseq_lt := F.hseq_lt b
  have hp176 := evalIntRV_env_param (rv := rv) he M₀ F.hload_176
  rw [F.h176_of_b b, ← (F.hseq_eq b).1] at hp176
  have htSeq : evalIntRV rv env M₀ tSeq = some (seqlen_q b : ℤ) :=
    evalIntRV_cvt_s32_64 (ds := true) hp176 (by omega) (by omega)
  have htS : evalIntRV rv env M₀ tS = some row := by
    have hs := evalIntRV_signed32_selp hrowE
    rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
  have hdiv := evalIntRV_zbin_ediv htS htSeq
  have hmod := evalIntRV_zbin_emod htS htSeq
  obtain ⟨hh0, hh_lt, hi0, hi_lt⟩ := div_lt_of_mul_lt hseq_pos hrow0 hrow_lt
  have hdiv_u := evalIntRV_cvt_s32_64 (ds := false) hdiv hh0 (by omega)
  have hmod_u := evalIntRV_cvt_s32_64 (ds := false) hmod hi0 (by omega)
  exact ⟨htSeq, hdiv, hmod, hdiv_u, hmod_u⟩

theorem evalIntRV_nv_hidx_lr {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {rowE maxE divE : SymTerm} {row mx h : ℤ}
    (hrowE : evalIntRV rv env M₀ rowE = some row)
    (hmaxE : evalIntRV rv env M₀ maxE = some mx)
    (hdivE : evalIntRV rv env M₀ divE = some h)
    (hrow_lt : row < mx) (hrow31 : row < 2 ^ 31) (hmx31 : mx < 2 ^ 31)
    (hh0 : 0 ≤ h) (hh64 : h < 2 ^ 64) :
    let tlt := SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) rowE maxE
    evalIntRV rv env M₀
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app3 .selp tlt (.const 0) (.const 1)) (.const (-1)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app3 .selp tlt (.const 1) (.const 0)) divE)) = some h ∧
    evalIntRV rv env M₀
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app3 .selp tlt (.const 1) (.const 0)) divE)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app3 .selp tlt (.const 0) (.const 1)) (.const (-1)))) = some h := by
  intro tlt
  have hlt1 : evalIntRV rv env M₀ tlt = some 1 := by
    have h1 := evalIntRV_setp_s32 (c := .lt) hrowE hmaxE
    simp only [toSigned_w32_of_lt hrow31, toSigned_w32_of_lt hmx31, Cmp.eval, hrow_lt, decide_true, ↓reduceIte] at h1
    exact h1
  have hs0 : evalIntRV rv env M₀ (.app3 .selp tlt (.const 0) (.const 1)) = some 0 := by
    rw [evalIntRV, evalRunVal_selp_true hlt1]; rfl
  have hs1 : evalIntRV rv env M₀ (.app3 .selp tlt (.const 1) (.const 0)) = some 1 := by
    rw [evalIntRV, evalRunVal_selp_true hlt1]; rfl
  have hm0 : evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app3 .selp tlt (.const 0) (.const 1)) (.const (-1))) = some 0 := by
    have h := evalIntRV_mulLo64 (bas := .s) hs0 (evalIntRV_const _ _ _ (-1)); simpa using h
  have hm1 : evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app3 .selp tlt (.const 1) (.const 0)) divE) = some h := by
    have h := evalIntRV_mulLo64_exact (bas := .s) hs1 hdivE (by omega) (by omega); simpa using h
  constructor
  · have h := evalIntRV_add64_exact (bas := .s) hm0 hm1 (by omega) (by omega); simpa using h
  · have h := evalIntRV_add64_exact (bas := .s) hm1 hm0 (by omega) (by omega); simpa using h

theorem evalIntRV_nv_tid_rowcol {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalIntRV rv env M₀ (.app2 (.ibin .div ⟨.s, .w32⟩) (.var .tid) (.const 16)) = some ((t / 16 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w32⟩) (.var .tid) (.const 16)) = some ((t % 16 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ (.app2 (.ibin .div ⟨.s, .w32⟩) (.var .tid) (.const 32)) = some ((t / 32 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w32⟩) (.var .tid) (.const 32)) = some ((t % 32 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ (.app2 (.ibin .div ⟨.s, .w32⟩) (.var .tid) (.const 8)) = some ((t / 8 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w32⟩) (.var .tid) (.const 8)) = some ((t % 8 : ℕ) : ℤ) := by
  have htid := evalIntRV_env_tid (rv := rv) (M₀ := M₀) he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := evalIntRV_div_s32 htid (evalIntRV_const _ _ _ 16) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; omega
  · have h := evalIntRV_rem_s32 htid (evalIntRV_const _ _ _ 16) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; omega
  · have h := evalIntRV_div_s32 htid (evalIntRV_const _ _ _ 32) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; omega
  · have h := evalIntRV_rem_s32 htid (evalIntRV_const _ _ _ 32) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; omega
  · have h := evalIntRV_div_s32 htid (evalIntRV_const _ _ _ 8) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; omega
  · have h := evalIntRV_rem_s32 htid (evalIntRV_const _ _ _ 8) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; omega

theorem evalIntRV_nv_tid_shift_parts16 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) (ht : t < 256) :
    let t12 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid)
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) (.const 28))
    let t13 := SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid)
      (.app2 (.ibin .and ⟨.b, .w32⟩) t12 (.const 4294967280))
    let t16 := SymTerm.app2 (.shr ⟨.s, .w32⟩) t12 (.const 4)
    evalIntRV rv env M₀ t12 = some (t : ℤ) ∧
    evalIntRV rv env M₀ t13 = some ((t % 16 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t16 = some ((t / 16 : ℕ) : ℤ) := by
  intro t12 t13 t16
  have htid := evalIntRV_env_tid (rv := rv) (M₀ := M₀) he
  have hsh31 := evalIntRV_tid_shr31_zero (rv := rv) (M₀ := M₀) he ht
  have hsh28 := evalIntRV_shr_u32 (k := 28) hsh31 (evalIntRV_const _ _ _ 28) (by decide) (by omega) (by omega)
  have ht12 : evalIntRV rv env M₀ t12 = some (t : ℤ) := by
    have h := evalIntRV_add32_exact (bas := .s) htid hsh28 (by omega) (by omega); simpa using h
  have hand : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t12 (.const 4294967280)) = some (((t / 16) * 16 : ℕ) : ℤ) := by
    have h := evalIntRV_and32 (bas := .b) ht12 (evalIntRV_const _ _ _ 4294967280) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]
    have : ∀ n : Fin 256, (n.val &&& 4294967280) = (n.val / 16) * 16 := by decide
    have h1 := this ⟨t, ht⟩
    rw [Int.toNat_natCast]; exact_mod_cast h1
  have ht13 : evalIntRV rv env M₀ t13 = some ((t % 16 : ℕ) : ℤ) := by
    have h := evalIntRV_sub32_exact (bas := .s) htid hand (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have ht16 : evalIntRV rv env M₀ t16 = some ((t / 16 : ℕ) : ℤ) := by
    have h := evalIntRV_shr_s32_of_lt (k := 4) ht12 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  exact ⟨ht12, ht13, ht16⟩

theorem evalIntRV_nv_tid_shift_parts8 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) (ht : t < 256) :
    let t12 := SymTerm.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)
    let t13 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.app2 (.shr ⟨.u, .w32⟩) t12 (.const 27))
    let t14 := SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid) (.app2 (.ibin .and ⟨.b, .w32⟩) t13 (.const 4294967264))
    let t17 := SymTerm.app2 (.shr ⟨.s, .w32⟩) t13 (.const 5)
    let t62 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.app2 (.shr ⟨.u, .w32⟩) t12 (.const 29))
    let t64 := SymTerm.app2 (.shr ⟨.s, .w32⟩) t62 (.const 3)
    evalIntRV rv env M₀ t13 = some (t : ℤ) ∧
    evalIntRV rv env M₀ t14 = some ((t % 32 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t17 = some ((t / 32 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t62 = some (t : ℤ) ∧
    evalIntRV rv env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid) (.app2 (.ibin .and ⟨.b, .w32⟩) t62 (.const 4294967288))) = some ((t % 8 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t64 = some ((t / 8 : ℕ) : ℤ) := by
  intro t12 t13 t14 t17 t62 t64
  have htid := evalIntRV_env_tid (rv := rv) (M₀ := M₀) he
  have hsh31 := evalIntRV_tid_shr31_zero (rv := rv) (M₀ := M₀) he ht
  have hsh27 := evalIntRV_shr_u32 (k := 27) hsh31 (evalIntRV_const _ _ _ 27) (by decide) (by omega) (by omega)
  have ht13 : evalIntRV rv env M₀ t13 = some (t : ℤ) := by
    have h := evalIntRV_add32_exact (bas := .s) htid hsh27 (by omega) (by omega); simpa using h
  have hand32 : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t13 (.const 4294967264)) = some (((t / 32) * 32 : ℕ) : ℤ) := by
    have h := evalIntRV_and32 (bas := .b) ht13 (evalIntRV_const _ _ _ 4294967264) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]
    have : ∀ n : Fin 256, (n.val &&& 4294967264) = (n.val / 32) * 32 := by decide
    have h1 := this ⟨t, ht⟩
    rw [Int.toNat_natCast]; exact_mod_cast h1
  have ht14 : evalIntRV rv env M₀ t14 = some ((t % 32 : ℕ) : ℤ) := by
    have h := evalIntRV_sub32_exact (bas := .s) htid hand32 (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have ht17 : evalIntRV rv env M₀ t17 = some ((t / 32 : ℕ) : ℤ) := by
    have h := evalIntRV_shr_s32_of_lt (k := 5) ht13 (evalIntRV_const _ _ _ 5) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have hsh29 := evalIntRV_shr_u32 (k := 29) hsh31 (evalIntRV_const _ _ _ 29) (by decide) (by omega) (by omega)
  have ht62 : evalIntRV rv env M₀ t62 = some (t : ℤ) := by
    have h := evalIntRV_add32_exact (bas := .s) htid hsh29 (by omega) (by omega); simpa using h
  have hand8 : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t62 (.const 4294967288)) = some (((t / 8) * 8 : ℕ) : ℤ) := by
    have h := evalIntRV_and32 (bas := .b) ht62 (evalIntRV_const _ _ _ 4294967288) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]
    have : ∀ n : Fin 256, (n.val &&& 4294967288) = (n.val / 8) * 8 := by decide
    have h1 := this ⟨t, ht⟩
    rw [Int.toNat_natCast]; exact_mod_cast h1
  have ht_mod8 : evalIntRV rv env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid) (.app2 (.ibin .and ⟨.b, .w32⟩) t62 (.const 4294967288))) = some ((t % 8 : ℕ) : ℤ) := by
    have h := evalIntRV_sub32_exact (bas := .s) htid hand8 (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have ht64 : evalIntRV rv env M₀ t64 = some ((t / 8 : ℕ) : ℤ) := by
    have h := evalIntRV_shr_s32_of_lt (k := 3) ht62 (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  exact ⟨ht13, ht14, ht17, ht62, ht_mod8, ht64⟩

theorem evalIntRV_nv_t40_elim {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tRow tMax tDiv tCol tColBase : SymTerm} {row col colBase : ℤ}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (htRow : evalIntRV rv env M₀ tRow = some row)
    (htMax : evalIntRV rv env M₀ tMax = some ((H : ℤ) * (seqlen_q b : ℤ)))
    (htDiv : evalIntRV rv env M₀ tDiv = some (row / (seqlen_q b : ℤ)))
    (htCol : evalIntRV rv env M₀ tCol = some col)
    (htColBase : evalIntRV rv env M₀ tColBase = some colBase)
    (hseq_pos : 0 < (seqlen_q b : ℤ)) (hrow0 : 0 ≤ row) (hrow31 : row < 2 ^ 31)
    (hcol0 : 0 ≤ col) (hcol31 : col < 2 ^ 31) (hcb0 : 0 ≤ colBase) (hcb_lt : colBase < (Dv : ℤ))
    (hmod4 : (colBase + col) % 4 = 0)
    (hnot40 : evalIntRV rv env M₀
      (.app2 (.pbin .or)
        (.app2 (.setp .lt ⟨.s, .w32⟩) (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tMax) tDiv (.const 4294967295)) (.const 0))
        (.app2 (.setp .ge ⟨.s, .w32⟩) tCol (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32)) tColBase))) ≠ some 1) :
    row < (H : ℤ) * (seqlen_q b : ℤ) ∧ colBase + col + 3 < (Dv : ℤ) ∧
    evalIntRV rv env M₀ (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tMax) tDiv (.const 4294967295)) =
      some (row / (seqlen_q b : ℤ)) := by
  have hml := F.hmax_idx_lt b; have hH := F.hH_lt; have hDv := F.hDv_lt; have hDv4 := F.hDv_mod4
  have hlt_r := evalIntRV_setp_s32 (c := .lt) htRow htMax
  rw [toSigned_w32_of_lt hrow31, toSigned_w32_of_lt hml] at hlt_r
  have hrow_lt : row < (H : ℤ) * (seqlen_q b : ℤ) := by
    by_contra hge
    have hlt0 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tMax) = some 0 := by
      simpa [Cmp.eval, hge] using hlt_r
    have hsel : evalIntRV rv env M₀ (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tMax) tDiv (.const 4294967295)) =
        some 4294967295 := by
      rw [evalIntRV, evalRunVal_selp_false hlt0 (by decide)]; rfl
    have hlt0_1 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩)
        (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tMax) tDiv (.const 4294967295)) (.const 0)) = some 1 := by
      have h := evalIntRV_setp_s32 (c := .lt) hsel (evalIntRV_const _ _ _ 0)
      simpa [toSigned_w32_of_ge (by norm_num : (2 : ℤ) ^ 31 ≤ 4294967295),
        toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using h
    exact hnot40 (evalIntRV_pbin_or_left hlt0_1)
  have hlt1 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tMax) = some 1 := by
    simpa [Cmp.eval, hrow_lt] using hlt_r
  have hsel : evalIntRV rv env M₀ (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tMax) tDiv (.const 4294967295)) =
      some (row / (seqlen_q b : ℤ)) := by
    rw [evalIntRV, evalRunVal_selp_true hlt1, ← evalIntRV]; exact htDiv
  have hp20 := evalIntRV_env_param (rv := rv) he M₀ F.hload_20; rw [F.hDv_eq] at hp20
  have hsub := evalIntRV_sub32_exact (bas := .s) hp20 htColBase (by omega) (by omega)
  have hge_d := evalIntRV_setp_s32 (c := .ge) htCol hsub
  rw [toSigned_w32_of_lt hcol31, toSigned_w32_of_lt (by omega)] at hge_d
  have hcol_lt : colBase + col < (Dv : ℤ) := by
    by_contra hge
    have h1 : evalIntRV rv env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) tCol
        (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32)) tColBase)) = some 1 := by
      simpa [Cmp.eval, show col ≥ (Dv : ℤ) - colBase by omega] using hge_d
    exact hnot40 (evalIntRV_pbin_or_right h1)
  exact ⟨hrow_lt, by omega, hsel⟩

theorem evalIntRV_nv_t40_intro {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tRow tMax tDiv tCol tColBase : SymTerm} {row col colBase : ℤ}
    (F : PreFactsNV BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (htRow : evalIntRV rv env M₀ tRow = some row)
    (htMax : evalIntRV rv env M₀ tMax = some ((H : ℤ) * (seqlen_q b : ℤ)))
    (htDiv : evalIntRV rv env M₀ tDiv = some (row / (seqlen_q b : ℤ)))
    (htCol : evalIntRV rv env M₀ tCol = some col)
    (htColBase : evalIntRV rv env M₀ tColBase = some colBase)
    (hseq_pos : 0 < (seqlen_q b : ℤ)) (hrow0 : 0 ≤ row) (hrow_lt : row < (H : ℤ) * (seqlen_q b : ℤ))
    (hcol0 : 0 ≤ col) (hcol31 : col < 2 ^ 31) (hcb0 : 0 ≤ colBase) (hd_lt : colBase + col < (Dv : ℤ)) :
    evalIntRV rv env M₀ (.app1 .pnot (.app2 (.pbin .or)
      (.app2 (.setp .lt ⟨.s, .w32⟩) (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tMax) tDiv (.const 4294967295)) (.const 0))
      (.app2 (.setp .ge ⟨.s, .w32⟩) tCol (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32)) tColBase)))) = some 1 := by
  have hml := F.hmax_idx_lt b; have hH := F.hH_lt; have hDv := F.hDv_lt
  have hlt_r := evalIntRV_setp_s32 (c := .lt) htRow htMax
  have hlt1 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tMax) = some 1 := by
    simpa [toSigned_w32_of_lt (by omega : row < 2 ^ 31), toSigned_w32_of_lt hml, Cmp.eval, hrow_lt] using hlt_r
  have hsel : evalIntRV rv env M₀ (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tMax) tDiv (.const 4294967295)) =
      some (row / (seqlen_q b : ℤ)) := by
    rw [evalIntRV, evalRunVal_selp_true hlt1, ← evalIntRV]; exact htDiv
  obtain ⟨hh0, hh_lt, _, _⟩ := div_lt_of_mul_lt hseq_pos hrow0 hrow_lt
  have hlt0 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩)
      (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tMax) tDiv (.const 4294967295)) (.const 0)) = some 0 := by
    have h := evalIntRV_setp_s32 (c := .lt) hsel (evalIntRV_const _ _ _ 0)
    simpa [toSigned_w32_of_lt (by omega : row / (seqlen_q b : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval,
      show ¬(row / (seqlen_q b : ℤ) < 0) by omega] using h
  have hp20 := evalIntRV_env_param (rv := rv) he M₀ F.hload_20; rw [F.hDv_eq] at hp20
  have hsub := evalIntRV_sub32_exact (bas := .s) hp20 htColBase (by omega) (by omega)
  have hge0 : evalIntRV rv env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) tCol
      (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32)) tColBase)) = some 0 := by
    have h := evalIntRV_setp_s32 (c := .ge) htCol hsub
    simpa [toSigned_w32_of_lt hcol31, toSigned_w32_of_lt (by omega : (Dv : ℤ) - colBase < 2 ^ 31),
      Cmp.eval, show ¬(col ≥ (Dv : ℤ) - colBase) by omega] using h
  rw [evalIntRV_pnot (evalIntRV_pbin_or hlt0 hge0)]; rfl

theorem evalIntRV_nv_rem_split {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tMvi : SymTerm} {mvi iter : ℤ}
    (hmvi : evalIntRV rv env M₀ tMvi = some mvi)
    (hiter : evalIntRV rv env M₀ (.var (.iter 0)) = some iter)
    (hmvi0 : 0 ≤ mvi) (hmvi_lt : mvi < 2 ^ 29) (hiter0 : 0 ≤ iter) (hiter_lt : iter < 4) :
    let t80 := SymTerm.app2 (.setp .lt ⟨.u, .w32⟩) tMvi (.const 3)
    let t84 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) tMvi (.const 1)
    let t85 := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) t84 (.const 3)
    let t86 := SymTerm.app1 (.cvt true .w32 true .w64 .w64)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t84 t85) (.const 4294967292))
    let t87 := SymTerm.app2 (.ibin .div ⟨.s, .w64⟩) t86 (.const 4)
    let t88 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) t87 (.const 1)
    let t95 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app1 (.cvt true .w32 true .w64 .w64)
        (.app2 (.ibin .add ⟨.s, .w32⟩)
          (.app3 .selp t80 (.const 0)
            (.app2 (.ibin .add ⟨.s, .w32⟩)
              (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) t88 (.const 1)) (.const 4))
              (.const 4)))
          (.const 3)))
      (.var (.iter 0))
    let t97 := SymTerm.app3 .selp t80 (.const 0) (.const 1)
    let sval : ℤ := if mvi < 3 then 3 + iter else 4 * ((mvi + 1) / 4) + 3 + iter
    evalIntRV rv env M₀ t95 = some sval ∧
    evalIntRV rv env M₀ (.app1 (.cvt false .w64 false .w32 .w32) t95) = some sval ∧
    evalIntRV rv env M₀ t97 = some (if mvi < 3 then 0 else 1) ∧
    (3 ≤ mvi → evalIntRV rv env M₀ t87 = some ((mvi + 1) / 4 - 1)) := by
  intro t80 t84 t85 t86 t87 t88 t95 t97 sval
  have h80 := evalIntRV_setp_u32 (c := .lt) hmvi (evalIntRV_const _ _ _ 3)
  have h84 : evalIntRV rv env M₀ t84 = some (mvi + 1) :=
    evalIntRV_add32_exact (bas := .s) hmvi (evalIntRV_const _ _ _ 1) (by omega) (by omega)
  have h85 : evalIntRV rv env M₀ t85 = some ((mvi + 1) % 4) := by
    have h := evalIntRV_and32 (bas := .b) h84 (evalIntRV_const _ _ _ 3) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]
    have h3 : (3 : ℤ).toNat = 2 ^ 2 - 1 := rfl
    rw [h3, Nat.and_two_pow_sub_one_eq_mod]; omega
  by_cases hlt3 : mvi < 3
  · have h80_1 : evalIntRV rv env M₀ t80 = some 1 := by simpa [Cmp.eval, hlt3] using h80
    have h97 : evalIntRV rv env M₀ t97 = some 0 := by dsimp only [t97]; rw [evalIntRV, evalRunVal_selp_true h80_1]; rfl
    have hsel0 : evalIntRV rv env M₀ (.app3 .selp t80 (.const 0)
        (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) t88 (.const 1)) (.const 4)) (.const 4))) = some 0 := by
      rw [evalIntRV, evalRunVal_selp_true h80_1]; rfl
    have hadd3 := evalIntRV_add32_exact (bas := .s) hsel0 (evalIntRV_const _ _ _ 3) (by norm_num) (by norm_num)
    have hcvt := evalIntRV_cvt_s32_64 (ds := true) hadd3 (by norm_num) (by norm_num)
    have h95 : evalIntRV rv env M₀ t95 = some (3 + iter) := by
      have h := evalIntRV_add64_exact (bas := .s) hcvt hiter (by omega) (by omega)
      simpa using h
    have h95_32 := evalIntRV_cvt_u64_u32 h95 (by omega) (by omega)
    dsimp only [sval]; simp only [hlt3, ↓reduceIte]
    exact ⟨h95, h95_32, h97, fun h => by omega⟩
  · have hge3 : 3 ≤ mvi := by omega
    have h80_0 : evalIntRV rv env M₀ t80 = some 0 := by simpa [Cmp.eval, hlt3] using h80
    have h97 : evalIntRV rv env M₀ t97 = some 1 := by
      dsimp only [t97]; rw [evalIntRV, evalRunVal_selp_false h80_0 (by decide)]; rfl
    have hms := eval_nv_mainloop_setup hmvi hge3 (by omega)
    have h87 := hms.2.2.1; have h88 := hms.2.2.2.1
    have hsub1 : evalIntRV rv env M₀ (.app2 (.ibin .sub ⟨.b, .w64⟩) t88 (.const 1)) = some ((mvi + 1) / 4 - 1) := by
      have h := evalIntRV_sub64 (bas := .b) h88 (evalIntRV_const _ _ _ 1)
      rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by omega)]
    have hmul4 : evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) t88 (.const 1)) (.const 4)) =
        some (((mvi + 1) / 4 - 1) * 4) :=
      evalIntRV_mulLo32_exact (bas := .s) hsub1 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have hadd4 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) t88 (.const 1)) (.const 4)) (.const 4)) =
        some (4 * ((mvi + 1) / 4)) := by
      have h := evalIntRV_add32_exact (bas := .s) hmul4 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
      rw [h, Option.some.injEq]; ring
    have hsel : evalIntRV rv env M₀ (.app3 .selp t80 (.const 0)
        (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) t88 (.const 1)) (.const 4)) (.const 4))) =
        some (4 * ((mvi + 1) / 4)) := by
      rw [evalIntRV, evalRunVal_selp_false h80_0 (by decide), ← evalIntRV]; exact hadd4
    have hadd3 := evalIntRV_add32_exact (bas := .s) hsel (evalIntRV_const _ _ _ 3) (by omega) (by omega)
    have hcvt := evalIntRV_cvt_s32_64 (ds := true) hadd3 (by omega) (by omega)
    have h95 : evalIntRV rv env M₀ t95 = some (4 * ((mvi + 1) / 4) + 3 + iter) :=
      evalIntRV_add64_exact (bas := .s) hcvt hiter (by omega) (by omega)
    have h95_32 := evalIntRV_cvt_u64_u32 h95 (by omega) (by omega)
    dsimp only [sval]; simp only [hlt3, ↓reduceIte]
    exact ⟨h95, h95_32, h97, fun _ => h87⟩

end Helpers

macro "expose_nv_params" F:ident : tactic =>
  `(tactic| (
    have _hp0_l := ($F).hload_0; have _hp8_l := ($F).hload_8; have _hp20_l := ($F).hload_20
    have _hp40_l := ($F).hload_40; have _hp48_l := ($F).hload_48; have _hp56_l := ($F).hload_56
    have _hp64_l := ($F).hload_64; have _hp72_l := ($F).hload_72; have _hp80_l := ($F).hload_80
    have _hp84_l := ($F).hload_84; have _hp88_l := ($F).hload_88; have _hp96_l := ($F).hload_96
    have _hp104_l := ($F).hload_104; have _hp112_l := ($F).hload_112; have _hp120_l := ($F).hload_120
    have _hp128_l := ($F).hload_128; have _hp136_l := ($F).hload_136; have _hp144_l := ($F).hload_144
    have _hp152_l := ($F).hload_152; have _hp160_l := ($F).hload_160; have _hp168_l := ($F).hload_168
    have _hp176_l := ($F).hload_176; have _hp180_l := ($F).hload_180; have _hp184_l := ($F).hload_184
    have _hp216_l := ($F).hload_216; have _hp224_l := ($F).hload_224
    have _hB_eq := ($F).hB_eq; have _hB_lt := ($F).hB_lt
    have _hH_eq := ($F).hH_eq; have _hH_lt := ($F).hH_lt
    have _hDv_eq := ($F).hDv_eq; have _hDv_lt := ($F).hDv_lt; have _hDv_mod4 := ($F).hDv_mod4
    have _hp216_b := ($F).hp216_b; have _hp224_b := ($F).hp224_b
    have _hgy := ($F).hgy; have _hgz := ($F).hgz))

macro "expose_nv_batch" F:ident b:ident : tactic =>
  `(tactic| (
    have _hseq_eq := ($F).hseq_eq $b
    have _h176_eq := ($F).h176_of_b $b
    have _hml := ($F).hml_of_b $b
    have _hgx := ($F).hgx_of_b $b
    have _hbMem_b := ($F).hbMem_b $b))

theorem evalIntRV_swiz16_addr0 {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tMod16 tDiv16 : SymTerm} {t : Nat}
    (hmod : evalIntRV rv env M tMod16 = some ((t % 16 : ℕ) : ℤ))
    (hdiv : evalIntRV rv env M tDiv16 = some ((t / 16 : ℕ) : ℤ))
    (ht : t < 256) :
    let t1 := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) (SymTerm.app2 (.shl ⟨.b, .w32⟩) tMod16 (.const 4)) (.const 240)
    evalIntRV rv env M
      (.app2 (.shl ⟨.b, .w32⟩)
        (.app2 (.ibin .xor ⟨.b, .w32⟩)
          (.app2 (.ibin .or ⟨.b, .w32⟩) t1 (.app2 (.ibin .and ⟨.b, .w32⟩) tDiv16 (.const 15)))
          (.app2 (.shr ⟨.u, .w32⟩) t1 (.const 4)))
        (.const 2)) = some ((swiz16 t : ℤ) * 4) := by
  intro t1
  have hlt16 : t % 16 < 16 := Nat.mod_lt _ (by decide)
  have hdiv16 : t / 16 < 16 := by omega
  have hshl4 : evalIntRV rv env M (.app2 (.shl ⟨.b, .w32⟩) tMod16 (.const 4)) = some (((t % 16 * 16 : ℕ) : ℤ)) := by
    have h := evalIntRV_shl32_exact (bas := .b) (k := 4) hmod (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; push_cast; ring
  have hand1 : evalIntRV rv env M t1 = some (((t % 16 * 16 : ℕ) : ℤ)) := by
    have h := evalIntRV_and32 (bas := .b) hshl4 (evalIntRV_const _ _ _ 240) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; norm_cast
    have hd : ∀ n : Fin 256, ((n.val % 16) * 16) &&& 240 = (n.val % 16) * 16 := by decide
    rw [Int.toNat_natCast]; exact hd ⟨t, ht⟩
  have hand2 : evalIntRV rv env M (.app2 (.ibin .and ⟨.b, .w32⟩) tDiv16 (.const 15)) = some (((t / 16 : ℕ) : ℤ)) := by
    have h := evalIntRV_and32 (bas := .b) hdiv (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; norm_cast
    have hd : ∀ n : Fin 256, (n.val / 16) &&& 15 = n.val / 16 := by decide
    rw [Int.toNat_natCast]; exact hd ⟨t, ht⟩
  have hor : evalIntRV rv env M (.app2 (.ibin .or ⟨.b, .w32⟩) t1 (.app2 (.ibin .and ⟨.b, .w32⟩) tDiv16 (.const 15))) =
      some ((((t % 16 * 16) ||| (t / 16) : ℕ) : ℤ)) := by
    have h := evalIntRV_or32 (bas := .b) hand1 hand2 (by omega) (by omega) (by omega) (by omega)
    rw [h, Option.some.injEq]; norm_cast
  have hshr : evalIntRV rv env M (.app2 (.shr ⟨.u, .w32⟩) t1 (.const 4)) = some (((t % 16 : ℕ) : ℤ)) := by
    have h := evalIntRV_shr_u32 (k := 4) hand1 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have hor_lt : ((t % 16 * 16) ||| (t / 16)) < 256 := by
    have hd : ∀ n : Fin 256, ((n.val % 16 * 16) ||| (n.val / 16)) < 256 := by decide
    exact hd ⟨t, ht⟩
  have hxor : evalIntRV rv env M
      (.app2 (.ibin .xor ⟨.b, .w32⟩)
        (.app2 (.ibin .or ⟨.b, .w32⟩) t1 (.app2 (.ibin .and ⟨.b, .w32⟩) tDiv16 (.const 15)))
        (.app2 (.shr ⟨.u, .w32⟩) t1 (.const 4))) = some ((swiz16 t : ℤ)) := by
    have h := evalIntRV_xor32 (bas := .b) hor hshr (by omega) (by omega) (by omega) (by omega)
    rw [h, Option.some.injEq]; norm_cast
    have hd : ∀ n : Fin 256, ((n.val % 16 * 16) ||| (n.val / 16)) ^^^ (n.val % 16) = swiz16 n.val := by decide
    rw [Int.toNat_natCast, Int.toNat_natCast]; exact hd ⟨t, ht⟩
  have hsw_lt := swiz16_lt_256 t ht
  have hshl2 := evalIntRV_shl32_exact (bas := .b) (k := 2) hxor (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  rw [hshl2, Option.some.injEq]; ring

theorem evalIntRV_oaccum_addr_combine {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tBase tSp : SymTerm} {p8 s48 s64 s40 s56 sp bMem iv hv col : ℤ}
    (hp8 : evalIntRV rv env M (.var (.param 8 .w64)) = some p8)
    (hp48 : evalIntRV rv env M (.var (.param 48 .w64)) = some s48)
    (htBase : evalIntRV rv env M tBase = some ((bMem * s64 + iv * s40 + hv * s56 + col) % 2 ^ 64))
    (htSp : evalIntRV rv env M tSp = some sp) :
    evalIntRV rv env M
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64))
        (.app2 (.shl ⟨.b, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩) tBase
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 48 .w64)) tSp))
          (.const 2))) =
    some ((p8 + (sp * s48 + bMem * s64 + iv * s40 + hv * s56 + col) * 4) % 2 ^ 64) := by
  have hm := evalIntRV_mulLo64 (bas := .s) hp48 htSp
  have ha := evalIntRV_add64 (bas := .s) htBase hm
  have hsh := evalIntRV_shl64 (bas := .b) (k := 2) ha (evalIntRV_const _ _ _ 2) (by decide)
  have hfin := evalIntRV_add64 (bas := .s) hp8 hsh
  rw [hfin, Option.some.injEq]
  have h1 : ∀ a b : ℤ, (a % 2 ^ 64 + b % 2 ^ 64) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  have h2 : ∀ a : ℤ, (a % 2 ^ 64 * 2 ^ 2) % 2 ^ 64 = (a * 4) % 2 ^ 64 := fun a => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; norm_num
  have h3 : ∀ a b : ℤ, (a + b % 2 ^ 64) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [h1, h2, h3]
  exact congrArg (· % 2 ^ 64) (by ring)

def HasMod64RV {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (t : SymTerm) (x : ℤ) : Prop :=
  ∃ v, evalIntRV rv env M t = some v ∧ v % 2 ^ 64 = x % 2 ^ 64

theorem hasMod64RV_of_eq {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {v : ℤ}
    (h : evalIntRV rv env M t = some v) : HasMod64RV rv env M t v :=
  ⟨v, h, rfl⟩

theorem hasMod64RV_of_mod {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {v : ℤ}
    (h : evalIntRV rv env M t = some (v % 2 ^ 64)) : HasMod64RV rv env M t v :=
  ⟨v % 2 ^ 64, h, Int.emod_emod _ _⟩

theorem hasMod64RV_const {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (c : ℤ) :
    HasMod64RV rv env M (.const c) c :=
  ⟨c, evalIntRV_const rv env M c, rfl⟩

theorem hasMod64RV_param {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (he : EnvAgrees L cid t env) {o : Nat} {z : ℤ}
    (hload : MemRead.load L.param o .w64 = some (.int z)) :
    HasMod64RV rv env M (.var (.param o .w64)) z :=
  ⟨z, evalIntRV_env_param he M hload, rfl⟩

theorem hasMod64RV_add {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} (bas : Basic) {a b : SymTerm} {x y : ℤ}
    (ha : HasMod64RV rv env M a x) (hb : HasMod64RV rv env M b y) :
    HasMod64RV rv env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) (x + y) := by
  rcases ha with ⟨va, hva, hma⟩; rcases hb with ⟨vb, hvb, hmb⟩
  refine ⟨(va + vb) % 2 ^ 64, evalIntRV_add64 hva hvb, ?_⟩
  rw [Int.emod_emod, Int.add_emod, hma, hmb, ← Int.add_emod]

theorem hasMod64RV_sub {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} (bas : Basic) {a b : SymTerm} {x y : ℤ}
    (ha : HasMod64RV rv env M a x) (hb : HasMod64RV rv env M b y) :
    HasMod64RV rv env M (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) (x - y) := by
  rcases ha with ⟨va, hva, hma⟩; rcases hb with ⟨vb, hvb, hmb⟩
  refine ⟨(va - vb) % 2 ^ 64, evalIntRV_sub64 hva hvb, ?_⟩
  rw [Int.emod_emod, Int.sub_emod, hma, hmb, ← Int.sub_emod]

theorem hasMod64RV_mulLo {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} (bas : Basic) {a b : SymTerm} {x y : ℤ}
    (ha : HasMod64RV rv env M a x) (hb : HasMod64RV rv env M b y) :
    HasMod64RV rv env M (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) (x * y) := by
  rcases ha with ⟨va, hva, hma⟩; rcases hb with ⟨vb, hvb, hmb⟩
  refine ⟨(va * vb) % 2 ^ 64, evalIntRV_mulLo64 hva hvb, ?_⟩
  rw [Int.emod_emod, Int.mul_emod, hma, hmb, ← Int.mul_emod]

theorem hasMod64RV_shl {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} (bas : Basic) {a : SymTerm} {x : ℤ} {k : ℕ}
    (ha : HasMod64RV rv env M a x) (hk : k < 64) :
    HasMod64RV rv env M (.app2 (.shl ⟨bas, .w64⟩) a (.const (k : ℤ))) (x * (2 : ℤ) ^ k) := by
  rcases ha with ⟨va, hva, hma⟩
  refine ⟨(va * (2 : ℤ) ^ k) % 2 ^ 64, evalIntRV_shl64 (k := k) hva (evalIntRV_const _ _ _ (k : ℤ)) (Nat.le_of_lt hk), ?_⟩
  rw [Int.emod_emod, Int.mul_emod, hma, ← Int.mul_emod]

theorem evalIntRV_add64_finish {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} (bas : Basic) {a b : SymTerm} {x y z : ℤ}
    (ha : HasMod64RV rv env M a x) (hb : HasMod64RV rv env M b y) (heq : x + y = z) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some (z % 2 ^ 64) := by
  rcases ha with ⟨va, hva, hma⟩; rcases hb with ⟨vb, hvb, hmb⟩
  rw [evalIntRV_add64 hva hvb, Option.some.injEq, ← heq, Int.add_emod, hma, hmb, ← Int.add_emod]

section Addr64Tactic

open Lean Meta Elab Tactic

private structure Addr64Ctx where
  rv : Expr
  env : Expr
  mem : Expr
  entries : Array (Expr × Expr × Expr)

private def extractITyBasic (ity : Expr) : MetaM Expr := do
  let ityW ← whnf ity
  match_expr ityW with
  | ITy.mk bas _ => return bas
  | _ => throwError "eval_addr64_rv: expected ITy.mk, got {ityW}"

private partial def evalHasMod64 (ctx : Addr64Ctx) (e : Expr) : MetaM (Expr × Expr) := do
  let e ← instantiateMVars e
  for (t, v, prf) in ctx.entries do
    if ← isDefEq t e then return (v, prf)
  match_expr e with
  | SymTerm.const c =>
    return (c, ← mkAppM ``hasMod64RV_const #[ctx.rv, ctx.env, ctx.mem, c])
  | SymTerm.app2 fn a b =>
    let fnW ← whnf fn
    match_expr fnW with
    | Fn2.ibin op ity =>
      let opW ← whnf op
      let bas ← extractITyBasic ity
      let (va, pa) ← evalHasMod64 ctx a
      let (vb, pb) ← evalHasMod64 ctx b
      if opW.isConstOf ``IBin.add then
        return (← mkAppM ``HAdd.hAdd #[va, vb], ← mkAppM ``hasMod64RV_add #[bas, pa, pb])
      else if opW.isConstOf ``IBin.sub then
        return (← mkAppM ``HSub.hSub #[va, vb], ← mkAppM ``hasMod64RV_sub #[bas, pa, pb])
      else if opW.isConstOf ``IBin.mulLo then
        return (← mkAppM ``HMul.hMul #[va, vb], ← mkAppM ``hasMod64RV_mulLo #[bas, pa, pb])
      else throwError "eval_addr64_rv: unsupported ibin {opW}"
    | Fn2.shl ity =>
      let bas ← extractITyBasic ity
      let (va, pa) ← evalHasMod64 ctx a
      let bW ← whnf b
      match_expr bW with
      | SymTerm.const kE =>
        let some kv ← getIntValue? kE | throwError "eval_addr64_rv: non-lit shl {kE}"
        let kNat := kv.toNat
        let hk ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit kNat, mkNatLit 64])
        let p ← mkAppM ``hasMod64RV_shl #[bas, pa, hk]
        let p2k ← mkAppM ``HPow.hPow #[mkIntLit 2, mkNatLit kNat]
        return (← mkAppM ``HMul.hMul #[va, p2k], p)
      | _ => throwError "eval_addr64_rv: non-const shl {bW}"
    | _ => throwError "eval_addr64_rv: unsupported app2 {fnW} in {e}"
  | _ =>
    if e.getAppFn.isConst then
      if let some e' ← unfoldDefinition? e then
        return ← evalHasMod64 ctx e'
    throwError "eval_addr64_rv: cannot evaluate leaf term {e}"

elab "eval_addr64_rv" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let (rvE, envE, memE, termE, rhsModE) ← match_expr tgt with
      | Eq _ lhs rhs =>
        if lhs.isAppOf ``evalIntRV then
          let args := lhs.getAppArgs
          let n := args.size
          match_expr rhs with
          | Option.some _ v =>
            match_expr v with
            | HMod.hMod _ _ _ _ y _ => pure (args[n - 4]!, args[n - 3]!, args[n - 2]!, args[n - 1]!, y)
            | _ => throwError "eval_addr64_rv: expected `some (y % 2^64)`, got {rhs}"
          | _ => throwError "eval_addr64_rv: expected `some _`, got {rhs}"
        else throwError "eval_addr64_rv: expected `evalIntRV`, got {lhs}"
      | _ => throwError "eval_addr64_rv: expected equality goal"
    let mut entries : Array (Expr × Expr × Expr) := #[]
    let mut envAgreesPrf : Option Expr := none
    let lctx ← getLCtx
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOf ``EnvAgrees then
        let args := ty.getAppArgs
        if args.size >= 5 && (← isDefEq args.back! envE) then
          envAgreesPrf := some d.toExpr
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOf ``EvalModRV then
        let args := ty.getAppArgs
        let n := args.size
        if n >= 6 && (← isDefEq args[n - 5]! rvE) && (← isDefEq args[n - 4]! envE) && (← isDefEq args[n - 3]! memE) then
          let p ← mkAppM ``hasMod64RV_of_mod #[d.toExpr]
          entries := entries.push (args[n - 2]!, args[n - 1]!, p)
      else match_expr ty with
      | Eq _ lhs rhs =>
        if lhs.isAppOf ``evalIntRV then
          let args := lhs.getAppArgs
          let n := args.size
          if n >= 4 && (← isDefEq args[n - 4]! rvE) && (← isDefEq args[n - 3]! envE) && (← isDefEq args[n - 2]! memE) then
            match_expr rhs with
            | Option.some _ v =>
              match_expr v with
              | HMod.hMod _ _ _ _ u m =>
                if let some mv ← getIntValue? m then
                  if mv == (2 : ℤ) ^ 64 then
                    let p ← mkAppM ``hasMod64RV_of_mod #[d.toExpr]
                    entries := entries.push (args[n - 1]!, u, p)
                  else
                    let p ← mkAppM ``hasMod64RV_of_eq #[d.toExpr]
                    entries := entries.push (args[n - 1]!, v, p)
                else
                  let p ← mkAppM ``hasMod64RV_of_eq #[d.toExpr]
                  entries := entries.push (args[n - 1]!, v, p)
              | _ =>
                let p ← mkAppM ``hasMod64RV_of_eq #[d.toExpr]
                entries := entries.push (args[n - 1]!, v, p)
            | _ => pure ()
        else if lhs.isAppOf ``MemRead.load then
          if let some hePrf := envAgreesPrf then
            let args := lhs.getAppArgs
            let n := args.size
            if n >= 3 then
              let oE := args[n - 2]!
              let wE := args[n - 1]!
              if ← isDefEq wE (mkConst ``Width.w64) then
                match_expr rhs with
                | Option.some _ valE =>
                  match_expr valE with
                  | Val.int _ zE =>
                    let varTerm ← mkAppM ``SymTerm.var #[← mkAppM ``Var.param #[oE, mkConst ``Width.w64]]
                    let p ← mkAppOptM ``hasMod64RV_param
                      #[none, none, none, none, none, none, some rvE, none, none, none, some envE, some memE, some hePrf, some oE, some zE, some d.toExpr]
                    entries := entries.push (varTerm, zE, p)
                  | _ => pure ()
                | _ => pure ()
      | _ => pure ()
    let ctx : Addr64Ctx := { rv := rvE, env := envE, mem := memE, entries := entries }
    let mut tCur := termE
    if tCur.getAppFn.isConst then
      if let some t' ← unfoldDefinition? tCur then tCur := t'
    match_expr tCur with
    | SymTerm.app2 fn a b =>
      let fnW ← whnf fn
      match_expr fnW with
      | Fn2.ibin op ity =>
        if (← whnf op).isConstOf ``IBin.add then
          let bas ← extractITyBasic ity
          let (va, pa) ← evalHasMod64 ctx a
          let (vb, pb) ← evalHasMod64 ctx b
          let sumE ← mkAppM ``HAdd.hAdd #[va, vb]
          let eqMVar ← mkFreshExprMVar (← mkEq sumE rhsModE)
          let finPrf ← mkAppM ``evalIntRV_add64_finish #[bas, pa, pb, eqMVar]
          g.assign finPrf
          replaceMainGoal [eqMVar.mvarId!]
          evalTactic (← `(tactic| ring))
        else throwError "eval_addr64_rv: outer term must be add64"
      | _ => throwError "eval_addr64_rv: outer term must be add64"
    | _ => throwError "eval_addr64_rv: outer term must be add64, got {tCur}"

end Addr64Tactic

end FA_3.FlashAttnFwdCombine.NonVarlenDriver
