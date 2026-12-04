import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.Structural.Ctx

/-! Loop-0 persistent-scheduler and paged-KV assert-cut proofs for `FA-3/FlashAttnFwdSm90` (`8a3789d9a6`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open FA_3.FlashAttnFwdSm90.Common
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash (FwdState BatchFwdIn)

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural

section CutsProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem evalVal_of_evalInt {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x : SymTerm} {z : ℤ}
    (h : evalInt env M x = some z) : x.evalVal env M = some (.int z) := by
  cases hx : x.evalVal env M with
  | none => simp [evalInt, hx] at h
  | some v => cases v <;> simp [evalInt, hx] at h; subst h; rfl

private theorem pbin_and_holds {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M (.app2 (.pbin .and) a b)) : HoldsIn env M a ∧ HoldsIn env M b :=
  holdsIn_pbin_and_elim h

private theorem toSigned_w32_id {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    toSigned .w32 x = x := by
  simp only [toSigned, Width.bits]; split_ifs <;> omega

private theorem toSigned_w64_id {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 63) :
    toSigned .w64 x = x := by
  simp only [toSigned, Width.bits]; split_ifs <;> omega

private theorem toSigned_w32_nonneg {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    toSigned .w32 (x % 2 ^ 32) = x := by
  rw [Int.emod_eq_of_lt h0 (by omega)]; exact toSigned_w32_id h0 h1

private theorem toSigned_w64_nonneg {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 63) :
    toSigned .w64 (x % 2 ^ 64) = x := by
  rw [Int.emod_eq_of_lt h0 (by omega)]; exact toSigned_w64_id h0 h1

/-- Generalized `t0` evaluation in any env agreeing with `L, cid` on `ctaidX, param 2276`. -/
theorem eval_t0_iff {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {env : Var → Option (Val 𝕜)} {cid : Dim3}
    (hcx : env (.sreg .ctaidX) = some (.int cid.x))
    (hp2276 : env (.param 2276 .w32) = some (.int (paramInt L 2276 .w32)))
    (hcid_lt31 : (cid.x : ℤ) < 2 ^ 31) :
    evalInt env M₀ t0 = some (if (cid.x : ℤ) < paramInt L 2276 .w32 then 1 else 0) := by
  have htot := ctx.htotal_r
  dsimp only [t0, evalInt, SymTerm.evalVal]
  rw [hcx, hp2276]
  simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
    ite_false, ite_true, Fn2.eval, ITy.read, Cmp.eval, Width.bits,
    toSigned_w32_id (by omega : 0 ≤ (cid.x : ℤ)) hcid_lt31,
    toSigned_w32_id htot.1 htot.2, Fn1.evalVal, Fn1.isData, Fn1.eval, Option.map_some]
  by_cases h : (cid.x : ℤ) < paramInt L 2276 .w32
  · have hge : ¬(paramInt L 2276 .w32 ≤ (cid.x : ℤ)) := by omega
    simp [h, hge]
  · have hge : paramInt L 2276 .w32 ≤ (cid.x : ℤ) := by omega
    simp [h, hge]

/-- Evaluate `t57` and `t58` when `cid.x < total_blocks`. -/
theorem eval_persistent_loop_terms {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {env : Var → Option (Val 𝕜)} {cid : Dim3}
    (hcx : env (.sreg .ctaidX) = some (.int cid.x))
    (hgx : env (.sreg .nctaidX) = some (.int L.nctaid.x))
    (hp2276 : env (.param 2276 .w32) = some (.int (paramInt L 2276 .w32)))
    (hcid_lt : (cid.x : ℤ) < paramInt L 2276 .w32) :
    evalInt env M₀ t57 = some ((paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) + 1) ∧
    HoldsIn env M₀ t58 := by
  have hG_pos : (0 : ℤ) < L.nctaid.x := by exact_mod_cast ctx.hgx_pos
  have htot := ctx.htotal_r
  have hsm := ctx.htotal_sm
  have hq_nn : 0 ≤ (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) :=
    Int.ediv_nonneg (by omega) (by omega)
  have hprod_le : (L.nctaid.x : ℤ) * ((paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)) ≤
      paramInt L 2276 .w32 - 1 - (cid.x : ℤ) := by
    have h1 := Int.emod_add_mul_ediv (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) (L.nctaid.x : ℤ)
    have h2 := Int.emod_nonneg (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) (by omega : (L.nctaid.x : ℤ) ≠ 0)
    linarith
  have hq_le : (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) ≤ paramInt L 2276 .w32 - 1 - (cid.x : ℤ) := by
    nlinarith
  have ht54 : t54.evalVal env M₀ = some (.int ((cid.x : ℤ) + L.nctaid.x)) := by
    dsimp only [t54, SymTerm.evalVal]
    rw [hcx, hgx]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, Fn2.eval, IBin.eval, ITy.read, Fn1.evalVal, Fn1.isData,
      Fn1.eval, Option.map_some, Width.bits, Int.emod_emod,
      toSigned_w32_id (by omega : 0 ≤ (cid.x : ℤ)) (by omega),
      toSigned_w32_id (by omega : 0 ≤ (L.nctaid.x : ℤ)) (by omega),
      toSigned_w32_nonneg (by omega : 0 ≤ (cid.x : ℤ) + L.nctaid.x) (by omega)]
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ (cid.x : ℤ) + L.nctaid.x) (by omega : (cid.x : ℤ) + L.nctaid.x < 2 ^ 64)]
  have ht55 : t55.evalVal env M₀ = some (.int (paramInt L 2276 .w32 - 1 - (cid.x : ℤ))) := by
    dsimp only [t55, SymTerm.evalVal]
    rw [hp2276, ht54, hgx]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn2.eval, IBin.eval,
      ITy.read, Fn1.evalVal, Fn1.isData, Fn1.eval, Option.map_some, Width.bits, Int.emod_emod,
      toSigned_w32_id htot.1 htot.2, toSigned_w32_nonneg htot.1 htot.2,
      toSigned_w64_id (by omega : 0 ≤ (cid.x : ℤ) + L.nctaid.x) (by omega),
      toSigned_w64_id (by omega : 0 ≤ (L.nctaid.x : ℤ)) (by omega),
      toSigned_w64_id (by omega : 0 ≤ (1 : ℤ)) (by omega),
      toSigned_w64_nonneg htot.1 (by omega),
      toSigned_w64_nonneg (by omega : 0 ≤ (L.nctaid.x : ℤ) - 1) (by omega)]
    have hs_sub : toSigned .w64 ((paramInt L 2276 .w32 - ((cid.x : ℤ) + L.nctaid.x)) % 2 ^ 64) =
        paramInt L 2276 .w32 - ((cid.x : ℤ) + L.nctaid.x) := by
      simp only [toSigned, Width.bits]
      by_cases hneg : paramInt L 2276 .w32 - ((cid.x : ℤ) + L.nctaid.x) < 0
      · have hmod : (paramInt L 2276 .w32 - ((cid.x : ℤ) + L.nctaid.x)) % 2 ^ 64 =
            paramInt L 2276 .w32 - ((cid.x : ℤ) + L.nctaid.x) + 2 ^ 64 := by omega
        rw [hmod]; split_ifs <;> omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]; split_ifs <;> omega
    rw [hs_sub]
    have hring : paramInt L 2276 .w32 - ((cid.x : ℤ) + L.nctaid.x) + ((L.nctaid.x : ℤ) - 1) =
        paramInt L 2276 .w32 - 1 - (cid.x : ℤ) := by ring
    rw [hring, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht56 : t56.evalVal env M₀ = some (.int ((paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ))) := by
    have hGne : (L.nctaid.x : ℤ) ≠ 0 := by omega
    have hGne1 : (L.nctaid.x : ℤ) ≠ -1 := by omega
    have htd : (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)).tdiv (L.nctaid.x : ℤ) =
        (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) :=
      Int.tdiv_eq_ediv_of_nonneg (by omega)
    dsimp only [t56, SymTerm.evalVal]
    rw [ht55, hgx]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, and_false, false_or, ne_eq, not_true_eq_false,
      Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits, Int.emod_emod, hGne, hGne1, htd,
      toSigned_w64_id (by omega : 0 ≤ (0 : ℤ)) (by omega),
      toSigned_w64_id (by omega : 0 ≤ paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) (by omega),
      toSigned_w64_id (by omega : 0 ≤ (L.nctaid.x : ℤ)) (by omega),
      toSigned_w64_nonneg hq_nn (by omega),
      max_eq_right hq_nn]
    rw [Int.emod_eq_of_lt hq_nn (by omega)]
  constructor
  · dsimp only [t57, evalInt, SymTerm.evalVal]
    rw [ht56]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
      toSigned_w64_id hq_nn (by omega), toSigned_w64_id (by omega : 0 ≤ (1 : ℤ)) (by omega)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  · dsimp only [t58, HoldsIn, SymTerm.evalVal]
    rw [ht54, hgx, ht56]
    have hprod_nn : 0 ≤ (L.nctaid.x : ℤ) * ((paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)) :=
      mul_nonneg (by omega) hq_nn
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Cmp.eval, Option.map_some, Option.some.injEq,
      Val.int.injEq, Width.bits,
      toSigned_w64_id (by omega : 0 ≤ (cid.x : ℤ) + L.nctaid.x) (by omega),
      toSigned_w64_id (by omega : 0 ≤ (L.nctaid.x : ℤ)) (by omega),
      toSigned_w64_id hq_nn (by omega),
      toSigned_w64_nonneg hprod_nn (by omega),
      toSigned_w64_nonneg (by omega : 0 ≤ (cid.x : ℤ) + L.nctaid.x + (L.nctaid.x : ℤ) * ((paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ))) (by omega),
      toSigned_w64_id (by omega : 0 ≤ (2147483647 : ℤ)) (by omega)]
    have hle : (cid.x : ℤ) + L.nctaid.x +
        (L.nctaid.x : ℤ) * ((paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)) ≤ 2147483647 := by
      omega
    simp [hle]

/-- From `HoldsIn (cutIter0Env cuts L cid t iter) M₀ t326` (with `iter < 2^64`), deduce
`cid.x < total_blocks`, `lin = cid.x + iter * G < total_blocks`, and positive `m_block, head, B`. -/
theorem decode_t326 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (hg : InGrid L 384 cid t) (hit64 : iter < 2 ^ 64)
    (h428 : HoldsIn (cutIter0Env cuts L cid t iter) M₀ t326) :
    (cid.x : ℤ) < paramInt L 2276 .w32 ∧
    (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ) < paramInt L 2276 .w32 ∧
    0 < paramInt L 2280 .w32 ∧
    0 < paramInt L 2292 .w32 ∧
    0 < paramInt L 20 .w32 := by
  have hG_pos : (0 : ℤ) < L.nctaid.x := by exact_mod_cast ctx.hgx_pos
  have htot := ctx.htotal_r
  have hsm := ctx.htotal_sm
  have hcid_lt31 : (cid.x : ℤ) < 2 ^ 31 := by have := hg.1; omega
  have hcx : cutIter0Env cuts L cid t iter (.sreg .ctaidX) = some (.int cid.x) := rfl
  have hgx : cutIter0Env cuts L cid t iter (.sreg .nctaidX) = some (.int L.nctaid.x) := by
    simp [cutIter0Env, cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
  have hp2276 : cutIter0Env cuts L cid t iter (.param 2276 .w32) = some (.int (paramInt L 2276 .w32)) := by
    simp [cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2276]
  obtain ⟨ht0_h, ht427_h⟩ := pbin_and_holds h428
  have hcid_lt : (cid.x : ℤ) < paramInt L 2276 .w32 := by
    have he := eval_t0_iff ctx hcx hp2276 hcid_lt31
    dsimp only [HoldsIn] at ht0_h
    simp only [evalInt, ht0_h, Option.bind_some, Option.some.injEq] at he
    split_ifs at he with hlt
    · exact hlt
    · omega
  obtain ⟨_, ht426_h⟩ := pbin_and_holds ht427_h
  have ⟨ht54_ev, _⟩ := eval_persistent_loop_terms ctx hcx hgx hp2276 hcid_lt
  have ht57' := evalVal_of_evalInt ht54_ev
  have hq_nn : 0 ≤ (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) :=
    Int.ediv_nonneg (by omega) (by omega)
  have hprod_le : (L.nctaid.x : ℤ) * ((paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)) ≤
      paramInt L 2276 .w32 - 1 - (cid.x : ℤ) := by
    have h1 := Int.emod_add_mul_ediv (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) (L.nctaid.x : ℤ)
    have h2 := Int.emod_nonneg (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) (by omega : (L.nctaid.x : ℤ) ≠ 0)
    linarith
  have hq_le : (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) ≤ paramInt L 2276 .w32 - 1 - (cid.x : ℤ) := by
    nlinarith
  obtain ⟨_, hlt_h⟩ := pbin_and_holds ht426_h
  have hiter_lt : (iter : ℤ) < (paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ) + 1 := by
    dsimp only [HoldsIn, SymTerm.evalVal] at hlt_h
    rw [ht57'] at hlt_h
    simp only [cutIter0Env, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
      Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, Fn2.eval, ITy.read, Cmp.eval, Width.bits,
      Option.map_some, Option.some.injEq, Val.int.injEq] at hlt_h
    split_ifs at hlt_h with hlt
    · exact of_decide_eq_true hlt
    · omega
  have hlin_lt : (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ) < paramInt L 2276 .w32 := by
    have : (iter : ℤ) * (L.nctaid.x : ℤ) ≤
        ((paramInt L 2276 .w32 - 1 - (cid.x : ℤ)) / (L.nctaid.x : ℤ)) * (L.nctaid.x : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith
  have htot_pos : 0 < paramInt L 2276 .w32 := by omega
  have hmb := ctx.hm_block_r
  have hhd := ctx.hhead_r
  have hB := ctx.hB_r
  have htot_eq := ctx.htotal_eq
  have hmb_pos : 0 < paramInt L 2280 .w32 := by
    by_contra h; have h0 : paramInt L 2280 .w32 = 0 := by omega
    rw [h0] at htot_eq; simp at htot_eq; omega
  have hhd_pos : 0 < paramInt L 2292 .w32 := by
    by_contra h; have h0 : paramInt L 2292 .w32 = 0 := by omega
    rw [h0] at htot_eq; simp at htot_eq; omega
  have hB_pos : 0 < paramInt L 20 .w32 := by
    by_contra h; have h0 : paramInt L 20 .w32 = 0 := by omega
    rw [h0] at htot_eq; simp at htot_eq; omega
  exact ⟨hcid_lt, hlin_lt, hmb_pos, hhd_pos, hB_pos⟩

/-- Evaluate `t327, t328, t329, t330, t331, t332, t333, t334, t337, t345` inside loop-0 when `lin < total`. -/
private theorem eval_sched_div_terms {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (hg : InGrid L 384 cid t)
    (hlin_lt : (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ) < paramInt L 2276 .w32)
    (hmb_pos : 0 < paramInt L 2280 .w32) (hhd_pos : 0 < paramInt L 2292 .w32) :
    let env := cutIter0Env cuts L cid t iter
    let lin : ℤ := (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ)
    let M : ℤ := paramInt L 2280 .w32
    let H : ℤ := paramInt L 2292 .w32
    t327.evalVal env M₀ = some (.int lin) ∧
    t328.evalVal env M₀ = some (.int (lin / M)) ∧
    t329.evalVal env M₀ = some (.int (lin / M / H)) ∧
    t330.evalVal env M₀ = some (.int lin) ∧
    t331.evalVal env M₀ = some (.int M) ∧
    t332.evalVal env M₀ = some (.int (lin / M)) ∧
    t333.evalVal env M₀ = some (.int H) ∧
    t334.evalVal env M₀ = some (.int (lin / M / H)) ∧
    t337.evalVal env M₀ = some (.int (lin / M % H)) ∧
    t345.evalVal env M₀ = some (.int (lin % M)) := by
  set env := cutIter0Env cuts L cid t iter
  set G : ℤ := (L.nctaid.x : ℤ)
  set lin : ℤ := (cid.x : ℤ) + (iter : ℤ) * G
  set M : ℤ := paramInt L 2280 .w32
  set H : ℤ := paramInt L 2292 .w32
  have hG_pos : 0 < G := by dsimp only [G]; exact_mod_cast ctx.hgx_pos
  have htot := ctx.htotal_r
  have hsm := ctx.htotal_sm
  have hmb := ctx.hm_block_r
  have hhd := ctx.hhead_r
  have hprod_nn : 0 ≤ (iter : ℤ) * G := mul_nonneg (Int.natCast_nonneg iter) (by omega)
  have hlin0 : 0 ≤ lin := by omega
  have hlin31 : lin < 2 ^ 31 := by omega
  have hcx : env (.sreg .ctaidX) = some (.int cid.x) := rfl
  have hgx : env (.sreg .nctaidX) = some (.int G) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, Launch.sreg, G]
  have hit : env (.iter 0) = some (.int iter) := rfl
  have hp2280 : env (.param 2280 .w32) = some (.int M) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2280, M]
  have hp2284 : env (.param 2284 .w32) = some (.int (paramInt L 2284 .w32)) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2284]
  have hp2288 : env (.param 2288 .w32) = some (.int (paramInt L 2288 .w32)) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2288]
  have hp2292 : env (.param 2292 .w32) = some (.int H) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2292, H]
  have hp2296 : env (.param 2296 .w32) = some (.int (paramInt L 2296 .w32)) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2296]
  have hp2300 : env (.param 2300 .w32) = some (.int (paramInt L 2300 .w32)) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2300]
  have ht327 : t327.evalVal env M₀ = some (.int lin) := by
    have hit0 : (0 : ℤ) ≤ (iter : ℤ) := Int.natCast_nonneg iter
    have hit31 : (iter : ℤ) < 2 ^ 31 := by nlinarith [show (0 : ℤ) ≤ (cid.x : ℤ) from Int.natCast_nonneg cid.x]
    have hprod_31 : (iter : ℤ) * G < 2 ^ 31 := by omega
    dsimp only [t327, SymTerm.evalVal]
    rw [hcx, hit, hgx]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
      toSigned_w32_id (by omega : 0 ≤ (cid.x : ℤ)) (by omega),
      toSigned_w32_id hit0 hit31,
      toSigned_w32_id (by omega : 0 ≤ G) (by omega),
      toSigned_w32_nonneg hprod_nn hprod_31]
    rw [Int.emod_eq_of_lt hlin0 (by omega)]
  have hq1_r : 0 ≤ lin / M ∧ lin / M < 2 ^ 31 := by
    refine ⟨Int.ediv_nonneg hlin0 (by omega), ?_⟩
    have := Int.ediv_le_self M hlin0; omega
  have hshr_min : ∀ (x s : ℤ), 0 ≤ x → x < 2 ^ 32 → 0 ≤ s → s < 2 ^ 32 →
      x / 2 ^ min s.toNat 32 = x / 2 ^ s.toNat := by
    intro x s hx0 hx1 hs0 hs1
    by_cases hge : 32 ≤ s.toNat
    · rw [Nat.min_eq_right hge, Int.ediv_eq_zero_of_lt hx0 hx1,
        Int.ediv_eq_zero_of_lt hx0 (lt_of_lt_of_le hx1 (pow_le_pow_right₀ (by norm_num) hge))]
    · rw [Nat.min_eq_left (by omega)]
  have ht328 : t328.evalVal env M₀ = some (.int (lin / M)) := by
    have hfd := ctx.hfd_mblock lin hlin0 hlin31 hmb_pos
    have h2284 := ctx.hp2284_r
    have h2288 := ctx.hp2288_r
    dsimp only [t328, SymTerm.evalVal]
    rw [hp2280, ht327, hp2284, hp2288]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read, Cmp.eval, Fn3.evalVal,
      Fn3.eval, Option.map_some, Width.bits, Val.int.injEq,
      toSigned_w32_id (show 0 ≤ M from hmb.1) (show M < 2 ^ 31 from hmb.2),
      toSigned_w32_id (by omega : 0 ≤ (1 : ℤ)) (by omega)]
    by_cases hM1 : M = 1
    · simp only [hM1, decide_true, ite_true, Int.ediv_one]
    · simp only [hM1, decide_false, Bool.false_eq_true, ite_false, zero_ne_one]
      have hfd' : lin * paramInt L 2284 .w32 / 2 ^ 32 / 2 ^ (paramInt L 2288 .w32).toNat = lin / M := by
        simpa only [M, hM1, ite_false] using hfd
      have hmul_nn : 0 ≤ lin * paramInt L 2284 .w32 / 2 ^ 32 := Int.ediv_nonneg (mul_nonneg hlin0 h2284.1) (by positivity)
      have hmul_lt : lin * paramInt L 2284 .w32 / 2 ^ 32 < 2 ^ 32 := by
        have : lin * paramInt L 2284 .w32 < 2 ^ 32 * 2 ^ 32 := by nlinarith
        omega
      rw [Int.emod_eq_of_lt hmul_nn hmul_lt, hshr_min _ _ hmul_nn hmul_lt h2288.1 h2288.2, hfd',
        Int.emod_eq_of_lt hq1_r.1 (by omega)]
  have hq2_r : 0 ≤ lin / M / H ∧ lin / M / H < 2 ^ 31 := by
    refine ⟨Int.ediv_nonneg hq1_r.1 (by omega), ?_⟩
    have := Int.ediv_le_self H hq1_r.1; omega
  have ht329 : t329.evalVal env M₀ = some (.int (lin / M / H)) := by
    have hfd := ctx.hfd_head (lin / M) hq1_r.1 hq1_r.2 hhd_pos
    have h2296 := ctx.hp2296_r
    have h2300 := ctx.hp2300_r
    dsimp only [t329, SymTerm.evalVal]
    rw [hp2292, ht328, hp2296, hp2300]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read, Cmp.eval, Fn3.evalVal,
      Fn3.eval, Option.map_some, Width.bits, Val.int.injEq,
      toSigned_w32_id (show 0 ≤ H from hhd.1) (show H < 2 ^ 31 from hhd.2),
      toSigned_w32_id (by omega : 0 ≤ (1 : ℤ)) (by omega)]
    by_cases hH1 : H = 1
    · simp only [hH1, decide_true, ite_true, Int.ediv_one]
    · simp only [hH1, decide_false, Bool.false_eq_true, ite_false, zero_ne_one]
      have hfd' : (lin / M) * paramInt L 2296 .w32 / 2 ^ 32 / 2 ^ (paramInt L 2300 .w32).toNat = lin / M / H := by
        simpa only [H, hH1, ite_false] using hfd
      have hmul_nn : 0 ≤ (lin / M) * paramInt L 2296 .w32 / 2 ^ 32 := Int.ediv_nonneg (mul_nonneg hq1_r.1 h2296.1) (by positivity)
      have hmul_lt : (lin / M) * paramInt L 2296 .w32 / 2 ^ 32 < 2 ^ 32 := by
        have : (lin / M) * paramInt L 2296 .w32 < 2 ^ 32 * 2 ^ 32 := by nlinarith
        omega
      rw [Int.emod_eq_of_lt hmul_nn hmul_lt, hshr_min _ _ hmul_nn hmul_lt h2300.1 h2300.2, hfd',
        Int.emod_eq_of_lt hq2_r.1 (by omega)]
  have ht330 : t330.evalVal env M₀ = some (.int lin) := by
    dsimp only [t330, SymTerm.evalVal]
    rw [hcx, hit, hgx]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Option.map_some, lin, G]
  have ht331 : t331.evalVal env M₀ = some (.int M) := by
    dsimp only [t331, SymTerm.evalVal]
    rw [hp2280]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod,
      toSigned_w32_nonneg (show 0 ≤ M from hmb.1) (show M < 2 ^ 31 from hmb.2),
      Int.emod_eq_of_lt (show 0 ≤ M from hmb.1) (by omega : M < 2 ^ 64)]
  have ht332 : t332.evalVal env M₀ = some (.int (lin / M)) := by
    dsimp only [t332, SymTerm.evalVal]
    rw [ht330, ht331]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Option.map_some,
      show M ≠ 0 by omega]
  have ht333 : t333.evalVal env M₀ = some (.int H) := by
    dsimp only [t333, SymTerm.evalVal]
    rw [hp2292]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod,
      toSigned_w32_nonneg (show 0 ≤ H from hhd.1) (show H < 2 ^ 31 from hhd.2),
      Int.emod_eq_of_lt (show 0 ≤ H from hhd.1) (by omega : H < 2 ^ 64)]
  have ht334 : t334.evalVal env M₀ = some (.int (lin / M / H)) := by
    dsimp only [t334, SymTerm.evalVal]
    rw [ht332, ht333]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Option.map_some,
      show H ≠ 0 by omega]
  have ht337 : t337.evalVal env M₀ = some (.int (lin / M % H)) := by
    dsimp only [t337, SymTerm.evalVal]
    rw [ht332, ht333]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Option.map_some,
      show H ≠ 0 by omega]
  have ht345 : t345.evalVal env M₀ = some (.int (lin % M)) := by
    dsimp only [t345, SymTerm.evalVal]
    rw [ht330, ht331]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Option.map_some,
      show M ≠ 0 by omega]
  exact ⟨ht327, ht328, ht329, ht330, ht331, ht332, ht333, ht334, ht337, ht345⟩

/-- Helper: from `cutFacts` in `IterCutValSatisfies`, extract exact values of `t17, t35, t37`
in `cutIter0Env cuts L cid t iter` (and hence in any `cutIterBoxEnv` with depth-0 loop). -/
theorem cut_vals_at_iter {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal}
    (hcuts : summary.IterCutValSatisfies L M₀ cuts)
    {cid : Dim3} {t iter : Nat}
    (hg : InGrid L 384 cid t) (hit64 : iter < 2 ^ 64)
    (hlin_lt : (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ) < paramInt L 2276 .w32) :
    let env := cutIter0Env cuts L cid t iter
    let lin : ℤ := (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ)
    let M : ℤ := paramInt L 2280 .w32
    let H : ℤ := paramInt L 2292 .w32
    t17.evalVal env M₀ = some (.int (lin % M)) ∧
    t35.evalVal env M₀ = some (.int (lin / M / H)) ∧
    t37.evalVal env M₀ = some (.int (lin / M % H)) := by
  set env := cutIter0Env cuts L cid t iter
  set lin : ℤ := (cid.x : ℤ) + (iter : ℤ) * (L.nctaid.x : ℤ)
  set M : ℤ := paramInt L 2280 .w32
  set H : ℤ := paramInt L 2292 .w32
  have hG_pos : (0 : ℤ) < L.nctaid.x := by exact_mod_cast ctx.hgx_pos
  have htot := ctx.htotal_r
  have hmb := ctx.hm_block_r
  have hhd := ctx.hhead_r
  have hB := ctx.hB_r
  have htot_eq := ctx.htotal_eq
  have hlin0 : 0 ≤ lin := by
    have : 0 ≤ (iter : ℤ) * (L.nctaid.x : ℤ) := mul_nonneg (Int.natCast_nonneg iter) (by omega)
    omega
  have htot_pos : 0 < paramInt L 2276 .w32 := by omega
  have hmb_pos : 0 < M := by
    by_contra h; have h0 : paramInt L 2280 .w32 = 0 := by omega
    rw [h0] at htot_eq; simp at htot_eq; omega
  have hhd_pos : 0 < H := by
    by_contra h; have h0 : paramInt L 2292 .w32 = 0 := by omega
    rw [h0] at htot_eq; simp at htot_eq; omega
  have ⟨_, _, _, _, _, _, _, ht334, ht337, ht345⟩ := eval_sched_div_terms ctx (cuts := cuts) hg hlin_lt hmb_pos hhd_pos
  have extract_cut : ∀ (idx_rng idx_eq : Nat) (x target : SymTerm) (v : ℤ),
      summary.cutFacts[idx_rng]? = some (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const 0) x) (.app2 (.zcmp .lt) x (.const 4294967296))) →
      summary.cutFacts[idx_eq]? = some (.app2 (.zcmp .eq)
        (.app3 .selp (.app2 (.zcmp .le) (.const 2147483648) x) (.app2 (.zbin .sub .int) x (.const 4294967296)) x)
        target) →
      target.evalVal env M₀ = some (.int v) →
      0 ≤ v → v < 2 ^ 31 →
      x.evalVal env M₀ = some (.int v) := by
    intro idx_rng idx_eq x target v hrng heq htv hv0 hv31
    have h1 := hcuts _ (List.mem_of_getElem? hrng) cid t iter hg hit64
    have h2 := hcuts _ (List.mem_of_getElem? heq) cid t iter hg hit64
    obtain ⟨hge0, hlt32⟩ := pbin_and_holds h1
    change HoldsIn env M₀ _ at hge0 hlt32 h2
    cases hx : x.evalVal env M₀ with
    | none => simp [HoldsIn, SymTerm.evalVal, hx] at hge0
    | some vx =>
      cases vx with
      | int z =>
        simp only [HoldsIn, SymTerm.evalVal, hx, Option.bind_eq_bind, Option.bind_some,
          Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ite_false, Fn2.eval, Cmp.eval,
          Option.map_some, Option.some.injEq, Val.int.injEq] at hge0 hlt32
        have hz0 : 0 ≤ z := by simpa using hge0
        have hz32 : z < 4294967296 := by simpa using hlt32
        simp only [HoldsIn, SymTerm.evalVal, hx, htv, Option.bind_eq_bind, Option.bind_some,
          Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ite_false, Fn2.eval, Cmp.eval,
          ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
          Fn3.evalVal, Fn3.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at h2
        by_cases hge : (2147483648 : ℤ) ≤ z
        · simp only [hge, decide_true, ite_true, Option.bind_some, Fn2.evalVal, Fn2.isData,
            Bool.false_eq_true, ite_false, Fn2.eval, Cmp.eval, Option.some.injEq, Val.int.injEq] at h2
          have : z - 4294967296 = v := by simpa using h2
          omega
        · simp only [hge, decide_false, Bool.false_eq_true, ite_false, zero_ne_one, Option.bind_some,
            Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval, Option.some.injEq, Val.int.injEq] at h2
          have : z = v := by simpa using h2
          rw [this]
      | _ => simp [HoldsIn, SymTerm.evalVal, hx, Fn2.evalVal, Fn2.isData] at hge0
  have hlin0 : 0 ≤ lin := by nlinarith
  have hremM : 0 ≤ lin % M ∧ lin % M < 2 ^ 31 :=
    ⟨Int.emod_nonneg _ (by omega), lt_trans (Int.emod_lt_of_pos _ hmb_pos) hmb.2⟩
  have hdivMH : 0 ≤ lin / M / H ∧ lin / M / H < 2 ^ 31 := by
    have hq1 : 0 ≤ lin / M := Int.ediv_nonneg hlin0 (by omega)
    have hq1_le : lin / M ≤ lin := Int.ediv_le_self M hlin0
    exact ⟨Int.ediv_nonneg hq1 (by omega), by have := Int.ediv_le_self H hq1; omega⟩
  have hremH : 0 ≤ lin / M % H ∧ lin / M % H < 2 ^ 31 :=
    ⟨Int.emod_nonneg _ (by omega), lt_trans (Int.emod_lt_of_pos _ hhd_pos) hhd.2⟩
  refine ⟨?_, ?_, ?_⟩
  · exact extract_cut 0 1 t17 t345 (lin % M) rfl rfl ht345 hremM.1 hremM.2
  · exact extract_cut 3 4 t35 t334 (lin / M / H) rfl rfl ht334 hdivMH.1 hdivMH.2
  · exact extract_cut 6 7 t37 t337 (lin / M % H) rfl rfl ht337 hremH.1 hremH.2

private theorem signed32_zcmp_eq {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x target : SymTerm} {v : ℤ}
    (hx : x.evalVal env M₀ = some (.int v)) (ht : target.evalVal env M₀ = some (.int v))
    (hv0 : 0 ≤ v) (hv31 : v < 2 ^ 31) :
    HoldsIn env M₀ (.app2 (.zcmp .eq)
      (.app3 .selp (.app2 (.zcmp .le) (.const 2147483648) x) (.app2 (.zbin .sub .int) x (.const 4294967296)) x)
      target) := by
  dsimp only [HoldsIn, SymTerm.evalVal]
  rw [hx, ht]
  have hnot : ¬((2147483648 : ℤ) ≤ v) := by omega
  simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
    ite_false, Fn2.eval, Cmp.eval, Fn3.evalVal, Fn3.eval, Option.map_some, Val.int.injEq,
    zero_ne_one, hnot, decide_false, ite_true, decide_true]

private theorem cut_batch {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (hg : InGrid L 384 cid t) (hit64 : iter < 2 ^ 64)
    (hruns : HoldsIn (cutIter0Env cuts L cid t iter) M₀ t326) :
    (∀ raw ∈ ([t329] : List SymTerm), ∃ z, evalInt (cutIter0Env cuts L cid t iter) M₀ raw = some z ∧ 0 ≤ z ∧ z < 2 ^ Width.w32.bits) ∧
    (∀ h ∈ ([t335] : List SymTerm), HoldsIn (cutIter0Env cuts L cid t iter) M₀ h) := by
  obtain ⟨_, hlin_lt, hmb_pos, hhd_pos, _⟩ := decode_t326 ctx hg hit64 hruns
  have ⟨_, _, ht329, _, _, _, _, ht334, _, _⟩ := eval_sched_div_terms ctx (cuts := cuts) hg hlin_lt hmb_pos hhd_pos
  have hG_pos : (0 : ℤ) < L.nctaid.x := by exact_mod_cast ctx.hgx_pos
  have htot := ctx.htotal_r
  have hlin0 : 0 ≤ (cid.x : ℤ) + (iter : ℤ) * L.nctaid.x := by nlinarith
  have hv0 : 0 ≤ ((cid.x : ℤ) + (iter : ℤ) * L.nctaid.x) / paramInt L 2280 .w32 / paramInt L 2292 .w32 :=
    Int.ediv_nonneg (Int.ediv_nonneg hlin0 (by omega)) (by omega)
  have hv31 : ((cid.x : ℤ) + (iter : ℤ) * L.nctaid.x) / paramInt L 2280 .w32 / paramInt L 2292 .w32 < 2 ^ 31 := by
    have h1 := Int.ediv_le_self (paramInt L 2280 .w32) hlin0
    have hq1_nn : 0 ≤ ((cid.x : ℤ) + (iter : ℤ) * L.nctaid.x) / paramInt L 2280 .w32 := Int.ediv_nonneg hlin0 (by omega)
    have h2 := Int.ediv_le_self (paramInt L 2292 .w32) hq1_nn
    omega
  constructor
  · intro raw hraw
    simp only [List.mem_singleton] at hraw; subst hraw
    exact ⟨_, by simp [evalInt, ht329], hv0, by show _ < 2 ^ 32; omega⟩
  · intro h hh
    simp only [List.mem_singleton] at hh; subst hh
    exact signed32_zcmp_eq ht329 ht334 hv0 hv31

/-- Cut 2: head (`t37`, `rawVals = [t336]`, `rawHolds = [t338]`). -/
private theorem cut_head {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal}
    (hcuts : summary.IterCutValSatisfies L M₀ cuts)
    {cid : Dim3} {t iter : Nat}
    (hg : InGrid L 384 cid t) (hit64 : iter < 2 ^ 64)
    (hruns : HoldsIn (cutIter0Env cuts L cid t iter) M₀ t326) :
    (∀ raw ∈ ([t336] : List SymTerm), ∃ z, evalInt (cutIter0Env cuts L cid t iter) M₀ raw = some z ∧ 0 ≤ z ∧ z < 2 ^ Width.w32.bits) ∧
    (∀ h ∈ ([t338] : List SymTerm), HoldsIn (cutIter0Env cuts L cid t iter) M₀ h) := by
  obtain ⟨_, hlin_lt, hmb_pos, hhd_pos, _⟩ := decode_t326 ctx hg hit64 hruns
  have ⟨_, ht328, _, _, _, _, _, _, ht337, _⟩ := eval_sched_div_terms ctx (cuts := cuts) hg hlin_lt hmb_pos hhd_pos
  have ⟨_, ht33, _⟩ := cut_vals_at_iter ctx hcuts hg hit64 hlin_lt
  set env := cutIter0Env cuts L cid t iter
  set lin : ℤ := (cid.x : ℤ) + (iter : ℤ) * L.nctaid.x
  set M : ℤ := paramInt L 2280 .w32
  set H : ℤ := paramInt L 2292 .w32
  have hG_pos : (0 : ℤ) < L.nctaid.x := by exact_mod_cast ctx.hgx_pos
  have htot := ctx.htotal_r
  have hhd := ctx.hhead_r
  have hlin0 : 0 ≤ lin := by nlinarith
  have hq1_r : 0 ≤ lin / M ∧ lin / M < 2 ^ 31 := ⟨Int.ediv_nonneg hlin0 (by omega), by have := Int.ediv_le_self M hlin0; omega⟩
  have hq2_r : 0 ≤ lin / M / H ∧ lin / M / H < 2 ^ 31 := ⟨Int.ediv_nonneg hq1_r.1 (by omega), by have := Int.ediv_le_self H hq1_r.1; omega⟩
  have hrem_r : 0 ≤ lin / M % H ∧ lin / M % H < 2 ^ 31 := ⟨Int.emod_nonneg _ (by omega), lt_trans (Int.emod_lt_of_pos _ hhd_pos) hhd.2⟩
  have hhq2 : H * (lin / M / H) = lin / M - lin / M % H := by have := Int.emod_add_mul_ediv (lin / M) H; linarith
  have hp2292 : env (.param 2292 .w32) = some (.int H) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2292, H]
  have hhq2_nn : 0 ≤ H * (lin / M / H) := mul_nonneg (by omega) hq2_r.1
  have ht336 : t336.evalVal env M₀ = some (.int (lin / M % H)) := by
    dsimp only [t336, SymTerm.evalVal]
    rw [ht328, hp2292, ht33]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
      toSigned_w32_id hq1_r.1 hq1_r.2,
      toSigned_w32_id (show 0 ≤ H from hhd.1) (show H < 2 ^ 31 from hhd.2),
      toSigned_w32_id hq2_r.1 hq2_r.2,
      toSigned_w32_nonneg hhq2_nn (by omega)]
    rw [hhq2, show lin / M - (lin / M - lin / M % H) = lin / M % H by ring, Int.emod_eq_of_lt hrem_r.1 (by omega)]
  constructor
  · intro raw hraw
    simp only [List.mem_singleton] at hraw; subst hraw
    exact ⟨_, by simp [evalInt, ht336], hrem_r.1, by show _ < 2 ^ 32; omega⟩
  · intro h hh
    simp only [List.mem_singleton] at hh; subst hh
    exact signed32_zcmp_eq ht336 ht337 hrem_r.1 hrem_r.2

/-- Cut 3: m_block (`t17`, `rawVals = [t344]`, `rawHolds = [t346]`). -/
private theorem cut_mblock {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (hg : InGrid L 384 cid t) (hit64 : iter < 2 ^ 64)
    (hruns : HoldsIn (cutIter0Env cuts L cid t iter) M₀ t326) :
    (∀ raw ∈ ([t344] : List SymTerm), ∃ z, evalInt (cutIter0Env cuts L cid t iter) M₀ raw = some z ∧ 0 ≤ z ∧ z < 2 ^ Width.w32.bits) ∧
    (∀ h ∈ ([t346] : List SymTerm), HoldsIn (cutIter0Env cuts L cid t iter) M₀ h) := by
  obtain ⟨_, hlin_lt, hmb_pos, hhd_pos, _⟩ := decode_t326 ctx hg hit64 hruns
  have ⟨ht327, ht328, _, _, _, _, _, _, _, ht345⟩ := eval_sched_div_terms ctx (cuts := cuts) hg hlin_lt hmb_pos hhd_pos
  set env := cutIter0Env cuts L cid t iter
  set lin : ℤ := (cid.x : ℤ) + (iter : ℤ) * L.nctaid.x
  set M : ℤ := paramInt L 2280 .w32
  have hG_pos : (0 : ℤ) < L.nctaid.x := by exact_mod_cast ctx.hgx_pos
  have htot := ctx.htotal_r
  have hmb := ctx.hm_block_r
  have hlin0 : 0 ≤ lin := by nlinarith
  have hq1_r : 0 ≤ lin / M ∧ lin / M < 2 ^ 31 := ⟨Int.ediv_nonneg hlin0 (by omega), by have := Int.ediv_le_self M hlin0; omega⟩
  have hrem_r : 0 ≤ lin % M ∧ lin % M < 2 ^ 31 := ⟨Int.emod_nonneg _ (by omega), lt_trans (Int.emod_lt_of_pos _ hmb_pos) hmb.2⟩
  have hmq1 : M * (lin / M) = lin - lin % M := by have := Int.emod_add_mul_ediv lin M; linarith
  have hp2280 : env (.param 2280 .w32) = some (.int M) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_2280, M]
  have hmq1_nn : 0 ≤ M * (lin / M) := mul_nonneg (by omega) hq1_r.1
  have ht344 : t344.evalVal env M₀ = some (.int (lin % M)) := by
    dsimp only [t344, SymTerm.evalVal]
    rw [ht327, hp2280, ht328]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
      toSigned_w32_id hlin0 (by omega),
      toSigned_w32_id (show 0 ≤ M from hmb.1) (show M < 2 ^ 31 from hmb.2),
      toSigned_w32_id hq1_r.1 hq1_r.2,
      toSigned_w32_nonneg hmq1_nn (by omega)]
    rw [hmq1, show lin - (lin - lin % M) = lin % M by ring, Int.emod_eq_of_lt hrem_r.1 (by omega)]
  constructor
  · intro raw hraw
    simp only [List.mem_singleton] at hraw; subst hraw
    exact ⟨_, by simp [evalInt, ht344], hrem_r.1, by show _ < 2 ^ 32; omega⟩
  · intro h hh
    simp only [List.mem_singleton] at hh; subst hh
    exact signed32_zcmp_eq ht344 ht345 hrem_r.1 hrem_r.2


private theorem toSigned_w32_signed {x : ℤ} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    toSigned .w32 (x % 2 ^ 32) = x := by
  simp only [toSigned, Width.bits]
  by_cases hx : 0 ≤ x
  · rw [Int.emod_eq_of_lt hx (by omega)]; split_ifs <;> omega
  · have hm : x % 2 ^ 32 = x + 2 ^ 32 := by omega
    rw [hm]; split_ifs <;> omega

private theorem magic_div224 {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    ((x * (-1840700269) / 2 ^ 32) + x) / 128 = x / 224 := by
  have h1 : x * (-1840700269) / 2 ^ 32 + x = x * 2454267027 / 2 ^ 32 := by omega
  rw [h1]
  have h2 : x * 2454267027 / 2 ^ 32 / 128 = x * 2454267027 / 2 ^ 39 := by omega
  rw [h2]; omega

private theorem eval_kblocks_224 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal} {cid : Dim3} {t iter : Nat} :
    let env := cutIter0Env cuts L cid t iter
    let klen : ℤ := if paramInt L 376 .w64 = 0 then paramInt L 96 .w32 else paramInt L 96 .w32 * paramInt L 388 .w32
    let nblocks : ℤ := (klen + 223) / 224
    t231.evalVal env M₀ = some (.int nblocks) ∧
    t341.evalVal env M₀ = some (.int nblocks) ∧
    1 ≤ nblocks ∧ nblocks < 2 ^ 31 := by
  set env := cutIter0Env cuts L cid t iter
  have h96 := ctx.hp96_s
  have h388 := ctx.hp388_s
  have h376 := ctx.hp376_rng
  have hp376 : env (.param 376 .w64) = some (.int (paramInt L 376 .w64)) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_376]
  have hp96 : env (.param 96 .w32) = some (.int (paramInt L 96 .w32)) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_96]
  have hp388 : env (.param 388 .w32) = some (.int (paramInt L 388 .w32)) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_388]
  set klen : ℤ := if paramInt L 376 .w64 = 0 then paramInt L 96 .w32 else paramInt L 96 .w32 * paramInt L 388 .w32
  have hk_rng : 0 < klen ∧ klen + 223 < 2 ^ 31 := by
    by_cases hpt : paramInt L 376 .w64 = 0
    · simp only [klen, hpt, ite_true]
      have ⟨h1, h2⟩ := ctx.hklen_unpaged hpt; omega
    · simp only [klen, hpt, ite_false]
      have ⟨h1, h2, _, _⟩ := ctx.hklen_paged hpt; omega
  have ht229 : t229.evalVal env M₀ = some (.int (paramInt L 96 .w32)) := by
    dsimp only [t229, SymTerm.evalVal]; rw [hp96]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod, toSigned_w32_nonneg h96.1 h96.2,
      Int.emod_eq_of_lt h96.1 (by omega : paramInt L 96 .w32 < 2 ^ 64)]
  have ht230 : t230.evalVal env M₀ = some (.int (paramInt L 388 .w32)) := by
    dsimp only [t230, SymTerm.evalVal]; rw [hp388]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod, toSigned_w32_nonneg h388.1 h388.2,
      Int.emod_eq_of_lt h388.1 (by omega : paramInt L 388 .w32 < 2 ^ 64)]
  have ht231 : t231.evalVal env M₀ = some (.int ((klen + 223) / 224)) := by
    dsimp only [t231, t228, SymTerm.evalVal]
    rw [hp376, ht229, ht230]
    by_cases hpt : paramInt L 376 .w64 = 0
    · simp only [klen, hpt, ite_true, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
        Fn2.isData, Bool.false_eq_true, ite_false, Fn2.eval, Cmp.eval, ZBin.evalInt, ZTy.holds,
        Bool.and_self, Bool.not_true, Fn3.evalVal, Fn3.eval, Option.map_some, decide_true]
    · simp only [klen, hpt, ite_false, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
        Fn2.isData, Bool.false_eq_true, ite_false, Fn2.eval, Cmp.eval, ZBin.evalInt, ZTy.holds,
        Bool.and_self, Bool.not_true, Fn3.evalVal, Fn3.eval, Option.map_some, decide_false,
        Val.int.injEq, zero_ne_one]
  have ht222 : t222.evalVal env M₀ = some (.int klen) := by
    dsimp only [t222, t215, SymTerm.evalVal]
    rw [hp376, hp388, hp96]
    by_cases hpt : paramInt L 376 .w64 = 0
    · simp only [klen, hpt, ite_true, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
        Fn2.isData, Bool.false_eq_true, ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read,
        Cmp.eval, Fn3.evalVal, Fn3.eval, Option.map_some, Width.bits,
        toSigned_w64_id (by omega : 0 ≤ (0 : ℤ)) (by omega),
        toSigned_w32_id (by omega : 0 ≤ (1 : ℤ)) (by omega),
        toSigned_w32_id h96.1 h96.2, decide_true, one_mul,
        Int.emod_eq_of_lt h96.1 (by omega : paramInt L 96 .w32 < 2 ^ 32)]
    · have hsb_ne : toSigned .w64 (paramInt L 376 .w64) ≠ 0 := by
        simp only [toSigned, Width.bits]; split_ifs <;> omega
      simp only [klen, hpt, ite_false, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
        Fn2.isData, Bool.false_eq_true, ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read,
        Cmp.eval, Fn3.evalVal, Fn3.eval, Option.map_some, Width.bits, Val.int.injEq, zero_ne_one,
        toSigned_w64_id (by omega : 0 ≤ (0 : ℤ)) (by omega), hsb_ne, decide_false,
        toSigned_w32_id h388.1 h388.2, toSigned_w32_id h96.1 h96.2]
      have hcomm : paramInt L 388 .w32 * paramInt L 96 .w32 = paramInt L 96 .w32 * paramInt L 388 .w32 := mul_comm _ _
      rw [hcomm, Int.emod_eq_of_lt (by omega : 0 ≤ paramInt L 96 .w32 * paramInt L 388 .w32)
        (by have := hk_rng.2; simp only [klen, hpt, ite_false] at this; omega)]
  set x : ℤ := klen + 223
  have hx_r : 0 ≤ x ∧ x < 2 ^ 31 := by omega
  have ht339 : t339.evalVal env M₀ = some (.int x) := by
    dsimp only [t339, SymTerm.evalVal]; rw [ht222]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
      toSigned_w32_id (by omega : 0 ≤ klen) (by omega),
      toSigned_w32_id (by omega : 0 ≤ (223 : ℤ)) (by omega),
      Int.emod_eq_of_lt (by omega : 0 ≤ klen + 223) (by omega : klen + 223 < 2 ^ 32)]
    rfl
  have hmc : toSigned .w32 (2454267027 : ℤ) = -1840700269 := by decide
  have hm_rng : -2 ^ 31 ≤ x * (-1840700269) / 2 ^ 32 ∧ x * (-1840700269) / 2 ^ 32 ≤ 0 := by
    refine ⟨?_, ?_⟩
    · have : (-2 ^ 31 : ℤ) * 2 ^ 32 ≤ x * (-1840700269) := by nlinarith
      omega
    · have : x * (-1840700269) ≤ 0 := by nlinarith
      omega
  have hsum_r : 0 ≤ x * (-1840700269) / 2 ^ 32 + x ∧ x * (-1840700269) / 2 ^ 32 + x < 2 ^ 31 := by
    have h1 : x * (-1840700269) / 2 ^ 32 + x = x * 2454267027 / 2 ^ 32 := by omega
    rw [h1]
    refine ⟨Int.ediv_nonneg (by nlinarith) (by positivity), ?_⟩
    have : x * 2454267027 < 2 ^ 31 * 2 ^ 32 := by nlinarith
    omega
  have ht340 : t340.evalVal env M₀ = some (.int (x * (-1840700269) / 2 ^ 32 + x)) := by
    dsimp only [t340, SymTerm.evalVal]; rw [ht339]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
      toSigned_w32_id hx_r.1 hx_r.2, hmc,
      toSigned_w32_signed hm_rng.1 (by omega),
      Int.emod_eq_of_lt hsum_r.1 (by omega : x * (-1840700269) / 2 ^ 32 + x < 2 ^ 32)]
  have ht341 : t341.evalVal env M₀ = some (.int (x / 224)) := by
    dsimp only [t341, SymTerm.evalVal]; rw [ht340]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
      toSigned_w32_id hsum_r.1 hsum_r.2]
    have hm7 : min (Int.toNat 7) 32 = 7 := rfl
    have hm31 : min (Int.toNat 31) 32 = 31 := rfl
    have hshr31 : (x * (-1840700269) / 2 ^ 32 + x) / 2 ^ 31 = 0 := by omega
    have hshr7 : (x * (-1840700269) / 2 ^ 32 + x) / 2 ^ 7 = x / 224 := by
      simpa only [show (2 : ℤ) ^ 7 = 128 by norm_num] using magic_div224 hx_r.1 hx_r.2
    have hnb_r : 0 ≤ x / 224 ∧ x / 224 < 2 ^ 31 := by omega
    rw [hm7, hm31, hshr31, hshr7,
      toSigned_w32_nonneg hnb_r.1 hnb_r.2,
      toSigned_w32_nonneg (by omega : 0 ≤ (0 : ℤ)) (by omega),
      add_zero, Int.emod_eq_of_lt hnb_r.1 (by omega)]
  exact ⟨ht231, ht341, by omega, by omega⟩

/-- Cut 4: `nblocks` (`3016`, `call = t231`, `rawVals = [t341]`, `rawHolds = [t343]`). -/
private theorem cut_kblocks_3016 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal} {cid : Dim3} {t iter : Nat} :
    (∀ raw ∈ ([t341] : List SymTerm), ∃ z, evalInt (cutIter0Env cuts L cid t iter) M₀ raw = some z ∧ 0 ≤ z ∧ z < 2 ^ Width.w32.bits) ∧
    (∀ h ∈ ([t343] : List SymTerm), HoldsIn (cutIter0Env cuts L cid t iter) M₀ h) := by
  have ⟨ht231, ht341, hnb1, hnb31⟩ := eval_kblocks_224 ctx (cuts := cuts) (cid := cid) (t := t) (iter := iter)
  set env := cutIter0Env cuts L cid t iter
  set klen : ℤ := if paramInt L 376 .w64 = 0 then paramInt L 96 .w32 else paramInt L 96 .w32 * paramInt L 388 .w32
  set nblocks : ℤ := (klen + 223) / 224
  have ht342 : t342.evalVal env M₀ = some (.int nblocks) := by
    dsimp only [t342, SymTerm.evalVal]; rw [ht341]
    have hnot : ¬((2147483648 : ℤ) ≤ nblocks) := by omega
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, Cmp.eval, Fn3.evalVal, Fn3.eval, Option.map_some, Val.int.injEq,
      zero_ne_one, hnot, decide_false]
  constructor
  · intro raw hraw
    simp only [List.mem_singleton] at hraw; subst hraw
    exact ⟨nblocks, by simp [evalInt, ht341], by omega, by show _ < 2 ^ 32; omega⟩
  · intro h hh
    simp only [List.mem_singleton] at hh; subst hh
    dsimp only [t343, HoldsIn, SymTerm.evalVal]
    rw [ht342, ht231]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, Cmp.eval, Option.map_some, show 0 ≤ nblocks by omega, decide_true, ite_true]; rfl

private theorem paged_pt_nonzero {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (h216 : HoldsIn (cutIter0Env cuts L cid t iter) M₀ t216) :
    paramInt L 376 .w64 ≠ 0 := by
  intro h0
  have hp376 : cutIter0Env cuts L cid t iter (.param 376 .w64) = some (.int 0) := by
    simp [cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_376, h0]
  dsimp only [t216, t215, HoldsIn, SymTerm.evalVal] at h216
  rw [hp376] at h216
  simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Cmp.eval, Fn1.evalVal, Fn1.isData, Fn1.eval, toSigned] at h216

private theorem eval_paged_q {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (hpt : paramInt L 376 .w64 ≠ 0) :
    let env := cutIter0Env cuts L cid t iter
    let klen : ℤ := paramInt L 96 .w32 * paramInt L 388 .w32
    let nblocks : ℤ := (klen + 223) / 224
    let d : ℤ := paramInt L 412 .w32
    t253.evalVal env M₀ = some (.int (nblocks - 1)) ∧
    t348.evalVal env M₀ = some (.int ((nblocks - 1) / d)) ∧
    0 ≤ (nblocks - 1) / d ∧ (nblocks - 1) / d < paramInt L 388 .w32 ∧
    0 < d ∧ d < 2 ^ 31 ∧ 1 ≤ nblocks ∧ nblocks < 2 ^ 31 := by
  set env := cutIter0Env cuts L cid t iter
  have ⟨hk_gt0, hk_lt31, h412_eq, h412_pos⟩ := ctx.hklen_paged hpt
  have ⟨ht231, _, hnb1, hnb31⟩ := eval_kblocks_224 ctx (cuts := cuts) (cid := cid) (t := t) (iter := iter)
  simp only [hpt, ite_false] at ht231 hnb1 hnb31
  set klen : ℤ := paramInt L 96 .w32 * paramInt L 388 .w32
  set nblocks : ℤ := (klen + 223) / 224
  set d : ℤ := paramInt L 412 .w32
  have h412 := ctx.hp412_r
  have h416 := ctx.hp416_r
  have h420 := ctx.hp420_r
  have hp412 : env (.param 412 .w32) = some (.int d) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_412, d]
  have hp416 : env (.param 416 .w32) = some (.int (paramInt L 416 .w32)) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_416]
  have hp420 : env (.param 420 .w32) = some (.int (paramInt L 420 .w32)) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_420]
  have ht253 : t253.evalVal env M₀ = some (.int (nblocks - 1)) := by
    dsimp only [t253, SymTerm.evalVal]; rw [ht231]
    have hm1 : toSigned .w32 (4294967295 : ℤ) = -1 := by decide
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
      toSigned_w32_id (by omega : 0 ≤ nblocks) hnb31, hm1]
    rw [show nblocks + -1 = nblocks - 1 by ring, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht348 : t348.evalVal env M₀ = some (.int ((nblocks - 1) / d)) := by
    have hfd := ctx.hfd_bnp (nblocks - 1) (by omega) (by omega) h412_pos
    dsimp only [t348, t306, SymTerm.evalVal]
    rw [hp412, ht253, hp416, hp420]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, reduceCtorEq, Fn2.eval, IBin.eval, ITy.read, Cmp.eval, Fn3.evalVal,
      Fn3.eval, Option.map_some, Width.bits, Val.int.injEq,
      toSigned_w32_id (show 0 ≤ d from h412.1) (show d < 2 ^ 31 from h412.2),
      toSigned_w32_id (by omega : 0 ≤ (1 : ℤ)) (by omega)]
    by_cases hd1 : d = 1
    · simp only [hd1, decide_true, ite_true, Int.ediv_one]
    · simp only [hd1, decide_false, Bool.false_eq_true, ite_false, zero_ne_one]
      have hmul_r : 0 ≤ (nblocks - 1) * paramInt L 416 .w32 / 2 ^ 32 ∧ (nblocks - 1) * paramInt L 416 .w32 / 2 ^ 32 < 2 ^ 32 := by
        refine ⟨Int.ediv_nonneg (by nlinarith) (by positivity), ?_⟩
        have : (nblocks - 1) * paramInt L 416 .w32 < 2 ^ 32 * 2 ^ 32 := by nlinarith
        omega
      have hs32 : min (paramInt L 420 .w32).toNat 32 = (paramInt L 420 .w32).toNat := by
        have hlt32 : paramInt L 420 .w32 < 32 := by
          by_contra hge
          have hsh : (nblocks - 1) * paramInt L 416 .w32 / 2 ^ 32 / 2 ^ (paramInt L 420 .w32).toNat = 0 := by
            have hpow : (2 : ℤ) ^ 32 ≤ 2 ^ (paramInt L 420 .w32).toNat :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact Int.ediv_eq_zero_of_lt hmul_r.1 (lt_of_lt_of_le hmul_r.2 hpow)
          have h1 := ctx.hfd_bnp d (by omega) (by omega) h412_pos
          have hd1' : paramInt L 412 .w32 ≠ 1 := hd1
          simp only [hd1', ite_false] at h1
          have hdmul : d * paramInt L 416 .w32 / 2 ^ 32 < 2 ^ 32 := by
            have : d * paramInt L 416 .w32 < 2 ^ 32 * 2 ^ 32 := by nlinarith
            omega
          have hpow : (2 : ℤ) ^ 32 ≤ 2 ^ (paramInt L 420 .w32).toNat :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h0 : d * paramInt L 416 .w32 / 2 ^ 32 / 2 ^ (paramInt L 420 .w32).toNat = 0 :=
            Int.ediv_eq_zero_of_lt (Int.ediv_nonneg (by nlinarith) (by positivity)) (lt_of_lt_of_le hdmul hpow)
          rw [h0, Int.ediv_self (by omega)] at h1; omega
        omega
      have hd1' : paramInt L 412 .w32 ≠ 1 := hd1
      simp only [hd1', ite_false] at hfd
      rw [Int.emod_eq_of_lt hmul_r.1 hmul_r.2, hs32, hfd,
        Int.emod_eq_of_lt (Int.ediv_nonneg (by omega) (by omega))
          (by have := Int.ediv_le_self (paramInt L 412 .w32) (by omega : 0 ≤ nblocks - 1); omega)]
  have hq_lt : (nblocks - 1) / d < paramInt L 388 .w32 := by
    have h96 := ctx.hp96_s
    have h388 := ctx.hp388_s
    have h388_pos : 0 < paramInt L 388 .w32 := by nlinarith
    have hle1 : paramInt L 96 .w32 ≤ 224 * d := by omega
    have hle2 : klen ≤ 224 * (d * paramInt L 388 .w32) := by
      have : paramInt L 96 .w32 * paramInt L 388 .w32 ≤ (224 * d) * paramInt L 388 .w32 :=
        mul_le_mul_of_nonneg_right hle1 h388.1
      linarith
    have hnb_le : nblocks ≤ d * paramInt L 388 .w32 := by omega
    have hlt_mul : nblocks - 1 < paramInt L 388 .w32 * d := by nlinarith
    exact (Int.ediv_lt_iff_lt_mul h412_pos).mpr hlt_mul
  exact ⟨ht253, ht348, Int.ediv_nonneg (by omega) (by omega), hq_lt, h412_pos, h412.2, hnb1, hnb31⟩

/-- Cut 5: paged-KV page index `3070` (`call = t219`, `runs = t347`, `rawVals = [t348]`). -/
private theorem cut_paged_3070 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (hruns : HoldsIn (cutIter0Env cuts L cid t iter) M₀ t347) :
    (∀ raw ∈ ([t348] : List SymTerm), ∃ z, evalInt (cutIter0Env cuts L cid t iter) M₀ raw = some z ∧ 0 ≤ z ∧ z < 2 ^ Width.w32.bits) ∧
    (∀ h ∈ ([SymTerm.app2 (Fn2.pbin PBin.and) (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t349)
      (SymTerm.app2 (Fn2.pbin PBin.or) t228 (SymTerm.app2 (Fn2.zcmp Cmp.lt) t349 t230))] : List SymTerm),
      HoldsIn (cutIter0Env cuts L cid t iter) M₀ h) := by
  obtain ⟨_, hr⟩ := pbin_and_holds hruns
  obtain ⟨_, h216⟩ := pbin_and_holds hr
  have hpt := paged_pt_nonzero ctx h216
  have ⟨_, ht348, hq0, hq_lt, _, _, _, _⟩ := eval_paged_q ctx (cuts := cuts) (cid := cid) (t := t) (iter := iter) hpt
  set env := cutIter0Env cuts L cid t iter
  set q : ℤ := ((paramInt L 96 .w32 * paramInt L 388 .w32 + 223) / 224 - 1) / paramInt L 412 .w32
  have h388 := ctx.hp388_s
  have ht349 : t349.evalVal env M₀ = some (.int q) := by
    dsimp only [t349, SymTerm.evalVal]; rw [ht348]
    have hnot : ¬((2147483648 : ℤ) ≤ q) := by omega
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, Cmp.eval, Fn3.evalVal, Fn3.eval, Option.map_some, Val.int.injEq,
      zero_ne_one, hnot, decide_false]
  have hp376 : env (.param 376 .w64) = some (.int (paramInt L 376 .w64)) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_376]
  have hp388 : env (.param 388 .w32) = some (.int (paramInt L 388 .w32)) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_388]
  have ht230 : t230.evalVal env M₀ = some (.int (paramInt L 388 .w32)) := by
    dsimp only [t230, SymTerm.evalVal]; rw [hp388]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod, toSigned_w32_nonneg h388.1 h388.2,
      Int.emod_eq_of_lt h388.1 (by omega : paramInt L 388 .w32 < 2 ^ 64)]
  constructor
  · intro raw hraw
    simp only [List.mem_singleton] at hraw; subst hraw
    exact ⟨q, by simp [evalInt, ht348], hq0, by show _ < 2 ^ 32; omega⟩
  · intro h hh
    simp only [List.mem_singleton] at hh; subst hh
    dsimp only [t228, HoldsIn, SymTerm.evalVal]
    rw [ht349, hp376, ht230]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, Cmp.eval, Option.map_some, hq0, hq_lt, hpt, decide_true, decide_false, ite_true]; rfl

/-- Cut 6: paged-KV block-in-page remainder `3072` (`call = t254`, `runs = t347`, `rawVals = [t350]`). -/
private theorem cut_paged_3072 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {cuts : CutVal}
    (hcuts : summary.IterCutValSatisfies L M₀ cuts)
    {cid : Dim3} {t iter : Nat} (hg : InGrid L 384 cid t) (hit64 : iter < 2 ^ 64)
    (hruns : HoldsIn (cutIter0Env cuts L cid t iter) M₀ t347) :
    (∀ raw ∈ ([t350] : List SymTerm), ∃ z, evalInt (cutIter0Env cuts L cid t iter) M₀ raw = some z ∧ 0 ≤ z ∧ z < 2 ^ Width.w32.bits) ∧
    (∀ h ∈ ([SymTerm.app2 (Fn2.pbin PBin.and) (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t351)
      (SymTerm.app2 (Fn2.zcmp Cmp.lt) t351 t352)] : List SymTerm),
      HoldsIn (cutIter0Env cuts L cid t iter) M₀ h) := by
  obtain ⟨_, hr⟩ := pbin_and_holds hruns
  obtain ⟨_, h216⟩ := pbin_and_holds hr
  have hpt := paged_pt_nonzero ctx h216
  have ⟨ht253, ht348, hq0, hq_lt, h412_pos, h412_31, hnb1, hnb31⟩ :=
    eval_paged_q ctx (cuts := cuts) (cid := cid) (t := t) (iter := iter) hpt
  set env := cutIter0Env cuts L cid t iter
  set nblocks : ℤ := (paramInt L 96 .w32 * paramInt L 388 .w32 + 223) / 224
  set d : ℤ := paramInt L 412 .w32
  set q : ℤ := (nblocks - 1) / d
  -- Extract `t219 = q` from `summary.cutFacts[11]` (`¬t347 ∨ t219 = t348`)
  have ht219 : t219.evalVal env M₀ = some (.int q) := by
    have hcf := hcuts _ (List.mem_of_getElem? (i := 11) rfl) cid t iter hg hit64
    change HoldsIn env M₀ (.app2 (.pbin .or) (.app1 .pnot t347) (.app2 (.zcmp .eq) t219 t348)) at hcf
    dsimp only [HoldsIn, SymTerm.evalVal] at hcf hruns
    rw [hruns, ht348] at hcf
    cases hx : t219.evalVal env M₀ with
    | none => simp [hx] at hcf
    | some vx =>
      cases vx with
      | int z =>
        simp only [hx, Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData,
          Bool.false_eq_true, ite_false, Fn1.eval, Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval,
          Option.map_some, Option.some.injEq, Val.int.injEq] at hcf
        split_ifs at hcf with h
        · have : z = q := by simpa using h
          rw [this]
        · simp at hcf; rw [hcf]
      | _ => simp [hx, Fn2.evalVal, Fn2.isData] at hcf
  have h412 := ctx.hp412_r
  have hp412 : env (.param 412 .w32) = some (.int d) := by
    simp [env, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, ctx.hload_412, d]
  have hdq : d * q = (nblocks - 1) - (nblocks - 1) % d := by
    have := Int.emod_add_mul_ediv (nblocks - 1) d; dsimp only [q]; omega
  have hrem0 : 0 ≤ (nblocks - 1) % d := Int.emod_nonneg _ (by omega)
  have hremlt : (nblocks - 1) % d < d := Int.emod_lt_of_pos _ h412_pos
  have hdq_nn : 0 ≤ d * q := by nlinarith
  have ht350 : t350.evalVal env M₀ = some (.int ((nblocks - 1) % d)) := by
    dsimp only [t350, SymTerm.evalVal]
    rw [ht253, hp412, ht219]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, ite_true, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Width.bits,
      toSigned_w32_id (by omega : 0 ≤ nblocks - 1) (by omega),
      toSigned_w32_id (show 0 ≤ d from h412.1) (show d < 2 ^ 31 from h412.2),
      toSigned_w32_id hq0 (by have := ctx.hp388_s; omega),
      toSigned_w32_nonneg hdq_nn (by omega)]
    rw [hdq, show (nblocks - 1) - ((nblocks - 1) - (nblocks - 1) % d) = (nblocks - 1) % d by ring,
      Int.emod_eq_of_lt hrem0 (by omega)]
  have ht351 : t351.evalVal env M₀ = some (.int ((nblocks - 1) % d)) := by
    dsimp only [t351, SymTerm.evalVal]; rw [ht350]
    have hnot : ¬((2147483648 : ℤ) ≤ (nblocks - 1) % d) := by omega
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, Cmp.eval, Fn3.evalVal, Fn3.eval, Option.map_some, Val.int.injEq,
      zero_ne_one, hnot, decide_false]
  have ht352 : t352.evalVal env M₀ = some (.int d) := by
    dsimp only [t352, SymTerm.evalVal]; rw [hp412]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Bool.false_eq_true,
      ite_false, ite_true, false_and, true_and, ne_eq, not_true_eq_false, Fn1.eval, Option.map_some,
      Width.bits, Int.emod_emod,
      toSigned_w32_nonneg (show 0 ≤ d from h412.1) (show d < 2 ^ 31 from h412.2),
      Int.emod_eq_of_lt (show 0 ≤ d from h412.1) (by omega : d < 2 ^ 64)]
  constructor
  · intro raw hraw
    simp only [List.mem_singleton] at hraw; subst hraw
    exact ⟨(nblocks - 1) % d, by simp [evalInt, ht350], hrem0, by show _ < 2 ^ 32; omega⟩
  · intro h hh
    simp only [List.mem_singleton] at hh; subst hh
    dsimp only [HoldsIn, SymTerm.evalVal]
    rw [ht351, ht352]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
      ite_false, Fn2.eval, Cmp.eval, Option.map_some, hrem0, hremlt, decide_true, ite_true]; rfl

/-- Inner-loop cut guards `t354` read `Var.iter 1`, which is unbound in `cutIter0Env`. -/
private theorem t354_false {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {cid : Dim3} {t iter : Nat}
    (hruns : HoldsIn (cutIter0Env cuts L cid t iter) M₀ t354) : False := by
  obtain ⟨_, h1⟩ := pbin_and_holds hruns
  obtain ⟨_, h2⟩ := pbin_and_holds h1
  obtain ⟨_, h3⟩ := pbin_and_holds h2
  obtain ⟨h4, _⟩ := pbin_and_holds h3
  obtain ⟨_, h353⟩ := pbin_and_holds h4
  obtain ⟨hle, _⟩ := pbin_and_holds h353
  have hi1 : cutIter0Env cuts L cid t iter (.iter 1) = none := rfl
  simp [HoldsIn, SymTerm.evalVal, hi1] at hle

theorem cuts_hold :
    ∀ L M₀ sz s_st i_in cuts,
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.IterCutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.IterCutLineHoldsAt L M₀ cuts cl := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts cl hcl cid t iter hg hit64 hruns
  change Sizes at sz
  have ctx := extract_fwd_ctx hL hT hM hSp hpre
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcl
  have hlen : idx < 34 := hidx
  interval_cases idx
  · have ⟨h1, h2⟩ := cut_batch ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_head ctx hcuts hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_kblocks_3016 ctx (cuts := cuts) (cid := cid) (t := t) (iter := iter); exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_mblock ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_paged_3070 ctx hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_paged_3072 ctx hcuts hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · exact absurd hruns t354_false
  · exact absurd hruns t354_false
  · have ⟨h1, h2⟩ := cut_batch ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_head ctx hcuts hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_kblocks_3016 ctx (cuts := cuts) (cid := cid) (t := t) (iter := iter); exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_mblock ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_batch ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_head ctx hcuts hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_kblocks_3016 ctx (cuts := cuts) (cid := cid) (t := t) (iter := iter); exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_mblock ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_batch ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_head ctx hcuts hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_mblock ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_batch ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_head ctx hcuts hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_mblock ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_batch ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_head ctx hcuts hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_mblock ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_batch ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_head ctx hcuts hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_mblock ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_batch ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_head ctx hcuts hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_mblock ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_batch ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_head ctx hcuts hg hit64 hruns; exact ⟨fun _ => h1, h2⟩
  · have ⟨h1, h2⟩ := cut_mblock ctx hg hit64 hruns; exact ⟨fun _ => h1, h2⟩

end CutsProofs

end FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural
