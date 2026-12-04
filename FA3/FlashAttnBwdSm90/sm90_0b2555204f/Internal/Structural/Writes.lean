import FA3.FlashAttnBwdSm90.sm90_0b2555204f.Internal.Structural.Core

/-! Write-event landing proofs for `FA-3/FlashAttnBwdSm90` (`0b2555204f`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay PtxSem.Symbolic.Reconstruct.StructuralTactic
open FA_3.FlashAttnBwdSm90.Common
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«0b2555204f».Structural

section StructuralProofs

local macro "clean_dag_guards" : tactic => `(tactic| (
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_0
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_1
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_2
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_3
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_4
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_5
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_6
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_7
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_8
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_9
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_10
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_11
  try simp only [Cmp.eval, decide_eq_true_eq, one_sub_ite_one_zero_eq_one, ite_one_zero_eq_one] at _dag_guard_12))



variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]


private theorem extract_cut_s64_lt {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tc ts tbound : SymTerm} {B : ℤ}
    (hts : ts = SymTerm.app3 Fn3.selp
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 9223372036854775808) tc)
      (SymTerm.app2 (Fn2.zbin ZBin.sub ZTy.int) tc (SymTerm.const 18446744073709551616)) tc)
    (hb : evalInt env M₀ tbound = some B)
    (h1 : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin PBin.and)
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) tc)
      (SymTerm.app2 (Fn2.zcmp Cmp.lt) tc (SymTerm.const 18446744073709551616))))
    (h2 : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin PBin.and)
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) ts)
      (SymTerm.app2 (Fn2.zcmp Cmp.lt) ts tbound))) :
    ∃ z, evalInt env M₀ tc = some z ∧ 0 ≤ z ∧ z < B := by
  have h1' := holdsIn_pbin_and_elim h1
  have h2' := holdsIn_pbin_and_elim h2
  obtain ⟨z, hz⟩ : ∃ z, evalInt env M₀ tc = some z := by
    have hv := h1'.1
    cases h : SymTerm.evalVal env M₀ tc with
    | none => simp [HoldsIn, evalInt, SymTerm.evalVal, h] at hv
    | some vv => cases vv with
      | int z => exact ⟨z, by simp [evalInt, h]⟩
      | _ => simp [HoldsIn, evalInt, SymTerm.evalVal, Fn2.evalVal, Fn2.eval, h] at hv
  have h0 : 0 ≤ z := (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hz)).mp h1'.1
  have hlt : z < 18446744073709551616 :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .lt) hz (evalInt_const env M₀ 18446744073709551616))).mp h1'.2
  have hs_ev : evalInt env M₀ ts = some (if 9223372036854775808 ≤ z then z - 18446744073709551616 else z) := by
    rw [hts]
    have hc := evalInt_zcmp (c := .le) (evalInt_const env M₀ 9223372036854775808) hz
    simp only [Cmp.eval, decide_eq_true_eq] at hc
    split_ifs with hge
    · rw [if_pos hge] at hc
      exact evalInt_selp_true hc (by simpa using evalInt_zbin_sub hz (evalInt_const env M₀ 18446744073709551616))
    · rw [if_neg hge] at hc
      exact evalInt_selp_false hc hz
  have hs0 : 0 ≤ (if 9223372036854775808 ≤ z then z - 18446744073709551616 else z) :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs_ev)).mp h2'.1
  have hslt : (if 9223372036854775808 ≤ z then z - 18446744073709551616 else z) < B :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .lt) hs_ev hb)).mp h2'.2
  split_ifs at hs0 hslt <;> exact ⟨z, hz, by omega, by omega⟩

private theorem extract_cut_s32_le {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tc ts tbound : SymTerm} {B : ℤ}
    (hts : ts = SymTerm.app3 Fn3.selp
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) tc)
      (SymTerm.app2 (Fn2.zbin ZBin.sub ZTy.int) tc (SymTerm.const 4294967296)) tc)
    (hb : evalInt env M₀ tbound = some B)
    (h1 : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin PBin.and)
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) tc)
      (SymTerm.app2 (Fn2.zcmp Cmp.lt) tc (SymTerm.const 4294967296))))
    (h2 : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin PBin.and)
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) ts)
      (SymTerm.app2 (Fn2.zcmp Cmp.le) ts tbound))) :
    ∃ z, evalInt env M₀ tc = some z ∧ 0 ≤ z ∧ z ≤ B := by
  have h1' := holdsIn_pbin_and_elim h1
  have h2' := holdsIn_pbin_and_elim h2
  obtain ⟨z, hz⟩ : ∃ z, evalInt env M₀ tc = some z := by
    have hv := h1'.1
    cases h : SymTerm.evalVal env M₀ tc with
    | none => simp [HoldsIn, evalInt, SymTerm.evalVal, h] at hv
    | some vv => cases vv with
      | int z => exact ⟨z, by simp [evalInt, h]⟩
      | _ => simp [HoldsIn, evalInt, SymTerm.evalVal, Fn2.evalVal, Fn2.eval, h] at hv
  have h0 : 0 ≤ z := (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hz)).mp h1'.1
  have hlt : z < 4294967296 :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .lt) hz (evalInt_const env M₀ 4294967296))).mp h1'.2
  have hs_ev : evalInt env M₀ ts = some (if 2147483648 ≤ z then z - 4294967296 else z) := by
    rw [hts]
    have hc := evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) hz
    simp only [Cmp.eval, decide_eq_true_eq] at hc
    split_ifs with hge
    · rw [if_pos hge] at hc
      exact evalInt_selp_true hc (by simpa using evalInt_zbin_sub hz (evalInt_const env M₀ 4294967296))
    · rw [if_neg hge] at hc
      exact evalInt_selp_false hc hz
  have hs0 : 0 ≤ (if 2147483648 ≤ z then z - 4294967296 else z) :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs_ev)).mp h2'.1
  have hsle : (if 2147483648 ≤ z then z - 4294967296 else z) ≤ B :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) hs_ev hb)).mp h2'.2
  split_ifs at hs0 hsle <;> exact ⟨z, hz, by omega, by omega⟩

private theorem writes_land_dq :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.IterCutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes.take 9,
        summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw cid t hgrid
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have hcx : (cid.x : ℤ) < sz.NN := by have := hgrid.1; rw [C.hgx] at this; omega
  have hcy : (cid.y : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by have := hgrid.2.1; rw [C.hgy] at this; exact_mod_cast this
  have hcz : (cid.z : ℤ) < sz.B := by have := hgrid.2.2.1; rw [C.hgz] at this; omega
  have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
  have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
  have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
  have hH16 : ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; rw [C.hgy] at this; omega
  have hB16 : (sz.B : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; rw [C.hgz] at this; omega
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  dsimp only [summary, List.take, List.drop] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t46, tripsHold := t49, site := 1619, entry := t5 }) iter (some 5120) box
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have ht3 : HoldsIn env M₀ t4 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite ht2
      dsimp only [t4] at ht3
      rw [holdsIn_ite_iff hv] at ht3; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h81 hit
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t25, t26, t34, t40] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 10 * 8) + (2 * (iter : ℤ)) * 80,
          (box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t24 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ)) * 10240 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t24 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ)) * 10240 + (box : ℤ)) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := 2 * (iter : ℤ)) (k := (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t46, tripsHold := t49, site := 1619, entry := t5 }) iter (some 5120) box
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have ht3 : HoldsIn env M₀ t4 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite ht2
      dsimp only [t4] at ht3
      rw [holdsIn_ite_iff hv] at ht3; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h81 hit
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t25, t26, t77, t82] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + (2 * (iter : ℤ)) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t71 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ)) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t71 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ)) * 10240 + (5120 + (box : ℤ))) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := 2 * (iter : ℤ)) (k := 5120 + (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[2]: dq_semaphore (t96)
    obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box _hbox hgd layout hlay
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      set env0 := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t46, tripsHold := t49, site := 1619, entry := t5 }) iter none box
      have hp0 : evalInt env0 M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [env0, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have ht4 : HoldsIn env0 M₀ t4 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have hp0m : EvalMod 32 env0 M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht3 : evalInt env0 M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m
          (EvalMod.const 32 env0 M₀ (z := 81) (by omega) (by omega))
          (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
      have hv := evalInt_pnot_ite ht3
      dsimp only [t4] at ht4; rw [holdsIn_ite_iff hv] at ht4; omega
    obtain ⟨hit_half, _⟩ := hit_lt iter h81 hit
    have hiter64 : iter < 2 ^ 64 := by omega
    have henv_eq : cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t46, tripsHold := t49, site := 1619, entry := t5 }) iter none box =
        cutIter0Env cuts L cid t iter := by
      funext v; cases v with
      | iter d => cases d <;> rfl
      | _ => rfl
    set env := cutIter0Env cuts L cid t iter
    have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos
    have hH_pos : 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) := by omega
    have hNM_BH_le : (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) ≤ 2 ^ 31 := by exact_mod_cast C.hNM_B_H_le
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1000]
    have ht41 : evalInt env M₀ t41 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t41 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have ht373 : evalInt env M₀ t373 = some ((sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ)) := by structural_eval_dag
    have ht379 : evalInt env M₀ t379 = some (((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z93, hz93, hz93_0, hz93_lt⟩ := extract_cut_s64_lt (tc := t93) (ts := t396) rfl ht373
      (hcuts _ (List.getElem_mem (show 0 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 1 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    obtain ⟨z96, hz96, hz96_0, hz96_le⟩ := extract_cut_s32_le (tc := t96) (ts := t397) rfl ht379
      (hcuts _ (List.getElem_mem (show 2 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 3 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    have hz_sum_lt : z93 + z96 < (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by nlinarith
    have hidx : ({ view := 5, indices := [SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t93 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) t96)] } : ViewElem).indicesAt env M₀ =
        some [z93 + z96] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t98 = some ((paramInt L 1000 .w64 + (z93 + z96) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t98 (paramInt L 1000 .w64 + (z93 + z96) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_semaphore_write_target C layout hlay (k := z93 + z96) (by omega) hz_sum_lt rfl
    rw [henv_eq]
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t46, tripsHold := t49, site := 1619, entry := t5 }) iter (some 5120) box
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have ht3 : HoldsIn env M₀ t4 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite ht2
      dsimp only [t4] at ht3
      rw [holdsIn_ite_iff hv] at ht3; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h81 hit
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t25, t26, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t30) (t102), t40] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 10 * 8) + (2 * (iter : ℤ) + 1) * 80,
          (box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t101 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t101 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (box : ℤ)) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := 2 * (iter : ℤ) + 1) (k := (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t46, tripsHold := t49, site := 1619, entry := t5 }) iter (some 5120) box
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have ht3 : HoldsIn env M₀ t4 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite ht2
      dsimp only [t4] at ht3
      rw [holdsIn_ite_iff hv] at ht3; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h81 hit
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t25, t26, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t112) (t113), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t115) (t116)) (t117)] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + (2 * (iter : ℤ) + 1) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t108 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t108 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (5120 + (box : ℤ))) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := 2 * (iter : ℤ) + 1) (k := 5120 + (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[5]: dq_semaphore (t123)
    obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box _hbox hgd layout hlay
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      set env0 := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t46, tripsHold := t49, site := 1619, entry := t5 }) iter none box
      have hp0 : evalInt env0 M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [env0, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have ht4 : HoldsIn env0 M₀ t4 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have hp0m : EvalMod 32 env0 M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht3 : evalInt env0 M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m
          (EvalMod.const 32 env0 M₀ (z := 81) (by omega) (by omega))
          (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
      have hv := evalInt_pnot_ite ht3
      dsimp only [t4] at ht4; rw [holdsIn_ite_iff hv] at ht4; omega
    obtain ⟨hit_half, _⟩ := hit_lt iter h81 hit
    have hiter64 : iter < 2 ^ 64 := by omega
    have henv_eq : cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t46, tripsHold := t49, site := 1619, entry := t5 }) iter none box =
        cutIter0Env cuts L cid t iter := by
      funext v; cases v with
      | iter d => cases d <;> rfl
      | _ => rfl
    set env := cutIter0Env cuts L cid t iter
    have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos
    have hH_pos : 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) := by omega
    have hNM_BH_le : (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) ≤ 2 ^ 31 := by exact_mod_cast C.hNM_B_H_le
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1000]
    have ht41 : evalInt env M₀ t41 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t41 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have ht373 : evalInt env M₀ t373 = some ((sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ)) := by structural_eval_dag
    have ht382 : evalInt env M₀ t382 = some (((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z93, hz93, hz93_0, hz93_lt⟩ := extract_cut_s64_lt (tc := t93) (ts := t396) rfl ht373
      (hcuts _ (List.getElem_mem (show 0 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 1 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    obtain ⟨z123, hz123, hz123_0, hz123_le⟩ := extract_cut_s32_le (tc := t123) (ts := t398) rfl ht382
      (hcuts _ (List.getElem_mem (show 4 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 5 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    have hz_sum_lt : z93 + z123 < (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by nlinarith
    have hidx : ({ view := 5, indices := [SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t93 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) t123)] } : ViewElem).indicesAt env M₀ =
        some [z93 + z123] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t125 = some ((paramInt L 1000 .w64 + (z93 + z123) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t125 (paramInt L 1000 .w64 + (z93 + z123) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_semaphore_write_target C layout hlay (k := z93 + z123) (by omega) hz_sum_lt rfl
    rw [henv_eq]
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t none iter (some 5120) box
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have ht35 : evalInt env M₀ t41 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t41 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hNM_odd : (sz.NM : ℤ) % 2 = 1 := by
      have ht36 : evalInt env M₀ t42 = some (sz.NM : ℤ) := by
        have : evalInt env M₀ t42 = some (max (sz.NM : ℤ) 1) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht37 : evalInt env M₀ t43 = some ((sz.NM : ℤ) % 2) := by structural_eval_dag
      have hne0 : HoldsIn env M₀ (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t43) (SymTerm.const 0))) :=
        (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have h37m : EvalMod 32 env M₀ t43 ((sz.NM : ℤ) % 2) := by
        unfold EvalMod; rw [ht37]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have heq0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t43) (SymTerm.const 0)) =
          some (if (sz.NM : ℤ) % 2 = 0 then 1 else 0) :=
        evalInt_setp_eq_mod h37m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite heq0
      rw [holdsIn_ite_iff hv] at hne0; omega
    have ht109 : evalInt env M₀ t132 = some (((sz.NM : ℤ) - 1) / 2) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) / 2 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t44 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t44 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h39 : evalInt env M₀ t45 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t45)) =
            some (((sz.NM : ℤ) - 1) / 2) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t45)) =
              some (1 + ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht129 : evalInt env M₀ t129 = some ((sz.NM : ℤ) - 1) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show (sz.NM : ℤ) - 1 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t44 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t44 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h40 : evalInt env M₀ t46 = some ((sz.NM : ℤ) / 2) := by
          have : evalInt env M₀ t46 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by structural_eval_dag
          rw [this]; congr 1; omega
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) t46 (SymTerm.const 2)) =
            some ((sz.NM : ℤ) - 1) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) t46 (SymTerm.const 2)) =
              some (((sz.NM : ℤ) / 2) * 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht130 : evalInt env M₀ t130 = some (((sz.NM : ℤ) - 1) * 10240) := by structural_eval_dag
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t25, t26, t134, t40] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 10 * 8) + ((sz.NM : ℤ) - 1) * 80,
          (box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t131)) (t23)) =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t131)) (t23))
          (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (box : ℤ)) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := (sz.NM : ℤ) - 1) (k := (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t none iter (some 5120) box
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have ht35 : evalInt env M₀ t41 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t41 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hNM_odd : (sz.NM : ℤ) % 2 = 1 := by
      have ht36 : evalInt env M₀ t42 = some (sz.NM : ℤ) := by
        have : evalInt env M₀ t42 = some (max (sz.NM : ℤ) 1) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht37 : evalInt env M₀ t43 = some ((sz.NM : ℤ) % 2) := by structural_eval_dag
      have hne0 : HoldsIn env M₀ (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t43) (SymTerm.const 0))) :=
        (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have h37m : EvalMod 32 env M₀ t43 ((sz.NM : ℤ) % 2) := by
        unfold EvalMod; rw [ht37]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have heq0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t43) (SymTerm.const 0)) =
          some (if (sz.NM : ℤ) % 2 = 0 then 1 else 0) :=
        evalInt_setp_eq_mod h37m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite heq0
      rw [holdsIn_ite_iff hv] at hne0; omega
    have ht109 : evalInt env M₀ t132 = some (((sz.NM : ℤ) - 1) / 2) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) / 2 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t44 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t44 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h39 : evalInt env M₀ t45 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t45)) =
            some (((sz.NM : ℤ) - 1) / 2) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t45)) =
              some (1 + ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht129 : evalInt env M₀ t129 = some ((sz.NM : ℤ) - 1) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show (sz.NM : ℤ) - 1 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t44 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t44 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h40 : evalInt env M₀ t46 = some ((sz.NM : ℤ) / 2) := by
          have : evalInt env M₀ t46 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by structural_eval_dag
          rw [this]; congr 1; omega
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) t46 (SymTerm.const 2)) =
            some ((sz.NM : ℤ) - 1) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) t46 (SymTerm.const 2)) =
              some (((sz.NM : ℤ) / 2) * 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht130 : evalInt env M₀ t130 = some (((sz.NM : ℤ) - 1) * 10240) := by structural_eval_dag
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t25, t26, t141, t82] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + ((sz.NM : ℤ) - 1) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t140 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t140 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (5120 + (box : ℤ))) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := (sz.NM : ℤ) - 1) (k := 5120 + (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[8]: dq_semaphore (t147, loop = none)
    refine ⟨trivial, ?_⟩
    intro iter _hit box _hbox _hgd layout hlay
    set env := cutIterBoxEnv cuts L cid t none iter none box
    set env0 := cutIter0Env cuts L cid t 0
    have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos
    have hH_pos : 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) := by omega
    have hNM_BH_le : (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) ≤ 2 ^ 31 := by exact_mod_cast C.hNM_B_H_le
    have hp0 : evalInt env0 M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hp8 : evalInt env0 M₀ (.var (.param 8 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env0 M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have ht41 : evalInt env0 M₀ t41 = some (sz.NM : ℤ) := by
      have : evalInt env0 M₀ t41 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have ht373 : evalInt env0 M₀ t373 = some ((sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ)) := by structural_eval_dag
    have ht382 : evalInt env0 M₀ t382 = some (((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z93, hz93_0, hz93_nn, hz93_lt⟩ := extract_cut_s64_lt (tc := t93) (ts := t396) rfl ht373
      (hcuts _ (List.getElem_mem (show 0 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 1 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    obtain ⟨z147, hz147_0, hz147_nn, hz147_le⟩ := extract_cut_s32_le (tc := t147) (ts := t399) rfl ht382
      (hcuts _ (List.getElem_mem (show 6 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 7 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    have ht92_e : evalInt env M₀ t92 =
        some (((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) % 2 ^ 64) := by
      have : EvalMod 64 env M₀ t92 ((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) := by
        structural_eval_dag
      exact this
    have ht92_0 : evalInt env0 M₀ t92 =
        some (((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) % 2 ^ 64) := by
      have : EvalMod 64 env0 M₀ t92 ((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) := by
        structural_eval_dag
      exact this
    have hz93 : evalInt env M₀ t93 = some z93 := by
      rw [← hz93_0, t93]
      simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht92_e, evalVal_of_evalInt ht92_0]; rfl
    have hz147 : evalInt env M₀ t147 = some z147 := by
      rw [← hz147_0, t147]
      simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht92_e, evalVal_of_evalInt ht92_0]; rfl
    have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1000]
    have hz_sum_lt : z147 + z93 < (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by nlinarith
    have hidx : ({ view := 5, indices := [SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) t147) t93] } : ViewElem).indicesAt env M₀ =
        some [z147 + z93] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t149 = some ((paramInt L 1000 .w64 + (z147 + z93) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t149 (paramInt L 1000 .w64 + (z147 + z93) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_semaphore_write_target C layout hlay (k := z147 + z93) (by omega) hz_sum_lt rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  exact False.elim (List.not_mem_nil hw)

private theorem writes_land_dkv_accum :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.IterCutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes.drop 9,
        summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw cid t hgrid
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have hcx : (cid.x : ℤ) < sz.NN := by have := hgrid.1; rw [C.hgx] at this; omega
  have hcy : (cid.y : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by have := hgrid.2.1; rw [C.hgy] at this; exact_mod_cast this
  have hcz : (cid.z : ℤ) < sz.B := by have := hgrid.2.2.1; rw [C.hgz] at this; omega
  have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
  have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
  have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
  have hH16 : ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; rw [C.hgy] at this; omega
  have hB16 : (sz.B : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; rw [C.hgz] at this; omega
  have hNN_le : (sz.NN : ℤ) ≤ 8192 := by have := C.hNN_eq; have := C.hseqk_le; omega
  have hG_pos : 0 < (sz.G : ℤ) := by
    by_contra h
    have h0 : sz.G = 0 := by omega
    rw [h0, Nat.mul_zero] at hcy; omega
  have hdiv_nn : 0 ≤ (cid.y : ℤ) / (sz.G : ℤ) := Int.ediv_nonneg (Int.natCast_nonneg _) (by omega)
  have hdiv_lt : (cid.y : ℤ) / (sz.G : ℤ) < sz.Hk := by
    rw [Int.ediv_lt_iff_lt_mul hG_pos]; push_cast at hcy; linarith
  have hdiv_16 : (cid.y : ℤ) / (sz.G : ℤ) < 2 ^ 16 := by
    have : (cid.y : ℤ) / (sz.G : ℤ) ≤ (cid.y : ℤ) := Int.ediv_le_self _ (Int.natCast_nonneg _)
    omega
  dsimp only [summary, List.drop] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨trivial, ?_⟩
    intro iter _hit box hbox _hgd layout hlay
    have hbox_lt : (box : ℤ) < 16384 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t none iter (some 16384) box
    have hp1128 : evalInt env M₀ (.var (.param 1128 .w64)) = some (paramInt L 1128 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1128]
    have hp1152 : evalInt env M₀ (.var (.param 1152 .w64)) = some (paramInt L 1152 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1152]
    have hp1160 : evalInt env M₀ (.var (.param 1160 .w64)) = some (paramInt L 1160 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1160]
    have hp1168 : evalInt env M₀ (.var (.param 1168 .w32)) = some (sz.G : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1168, C.hp1168_eq]
    have hp1172 : evalInt env M₀ (.var (.param 1172 .w32)) = some (paramInt L 1172 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1172]
    have hp1176 : evalInt env M₀ (.var (.param 1176 .w32)) = some (paramInt L 1176 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1176]
    have hcidy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv]
    have ht131 : evalInt env M₀ t157 = some ((cid.y : ℤ) / (sz.G : ℤ)) :=
      evalInt_fastDivmod_quot hp1168 hp1172 hp1176 hcidy
        hG_pos C.hG_lt31 C.hp1172_rng.1 C.hp1172_rng.2 C.hp1176_nn C.hfd_ep_s
        (Int.natCast_nonneg _) (by omega) C.hfd_ep
    have hdiv16384 : (box : ℤ) / 16384 = 0 := by omega
    have hidx : ({ view := 2, indices := [t25, t162, t166, t167] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ) / (sz.G : ℤ),
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 8192 % 2 * 64) + (cid.x : ℤ) * 128,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 16 * 8] := by
      structural_eval_indices <;> (try simp only [hdiv16384]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t161 =
        some ((paramInt L 1128 .w64 + ((cid.z : ℤ) * paramInt L 1160 .w64 +
          ((cid.y : ℤ) / (sz.G : ℤ)) * paramInt L 1152 .w64 + (cid.x : ℤ) * 16384 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t161 (paramInt L 1128 .w64 + ((cid.z : ℤ) * paramInt L 1160 .w64 +
          ((cid.y : ℤ) / (sz.G : ℤ)) * paramInt L 1152 .w64 + (cid.x : ℤ) * 16384 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dv_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (g := (cid.y : ℤ) / (sz.G : ℤ)) (nBlock := (cid.x : ℤ)) (k := (box : ℤ))
      ⟨by omega, hcz⟩ ⟨hdiv_nn, hdiv_lt⟩ ⟨by omega, hcx⟩ ⟨by omega, hbox_lt⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[10]: dv_semaphore (outputs[7], t191 + t192, param 1192)
    refine ⟨trivial, ?_⟩
    intro iter _hit box _hbox _hgd layout hlay
    set env := cutIterBoxEnv cuts L cid t none iter none box
    set env0 := cutIter0Env cuts L cid t 0
    have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos
    have hsk_pos := C.hseqk_pos; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
    have hHk16 : (sz.Hk : ℤ) < 2 ^ 16 := by
      have : sz.Hk * 1 ≤ sz.Hk * sz.G := Nat.mul_le_mul_left sz.Hk (by omega); omega
    have hNN_BHk_le : (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31 := by exact_mod_cast C.hNN_B_Hk_le
    have hp16 : evalInt env0 M₀ (.var (.param 16 .w32)) = some (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_16, C.hp16_eq]
    have hp1100 : evalInt env0 M₀ (.var (.param 1100 .w32)) = some (sz.Hk : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1100, C.hp1100_eq]
    have hp1200 : evalInt env0 M₀ (.var (.param 1200 .w32)) = some (sz.B : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1200, C.hp1200_eq]
    have ht389 : evalInt env0 M₀ t389 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    have ht394 : evalInt env0 M₀ t394 = some (((sz.NN : ℤ) - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
      have : evalInt env0 M₀ t394 = some ((((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
        structural_eval_dag
      rw [this]; congr 1; rw [show ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 = (sz.NN : ℤ) by omega]
    obtain ⟨z191, hz191_0, hz191_nn, hz191_lt⟩ := extract_cut_s64_lt (tc := t191) (ts := t400) rfl ht389
      (hcuts _ (List.getElem_mem (show 8 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 9 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    obtain ⟨z192, hz192_0, hz192_nn, hz192_le⟩ := extract_cut_s32_le (tc := t192) (ts := t401) rfl ht394
      (hcuts _ (List.getElem_mem (show 10 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 11 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    have ht92_e : evalInt env M₀ t92 =
        some (((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) % 2 ^ 64) := by
      have : EvalMod 64 env M₀ t92 ((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) := by
        structural_eval_dag
      exact this
    have ht92_0 : evalInt env0 M₀ t92 =
        some (((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) % 2 ^ 64) := by
      have : EvalMod 64 env0 M₀ t92 ((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) := by
        structural_eval_dag
      exact this
    have hz191 : evalInt env M₀ t191 = some z191 := by
      rw [← hz191_0, t191]
      simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht92_e, evalVal_of_evalInt ht92_0]; rfl
    have hz192 : evalInt env M₀ t192 = some z192 := by
      rw [← hz192_0, t192]
      simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht92_e, evalVal_of_evalInt ht92_0]; rfl
    have hp1192 : evalInt env M₀ (.var (.param 1192 .w64)) = some (paramInt L 1192 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1192]
    have hz_sum_lt : z191 + z192 < (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) := by nlinarith
    have hidx : ({ view := 7, indices := [t195] } : ViewElem).indicesAt env M₀ = some [z191 + z192] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t194 = some ((paramInt L 1192 .w64 + (z191 + z192) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t194 (paramInt L 1192 .w64 + (z191 + z192) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dv_semaphore_write_target C layout hlay (k := z191 + z192) (by omega) hz_sum_lt rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨trivial, ?_⟩
    intro iter _hit box hbox _hgd layout hlay
    have hbox_lt : (box : ℤ) < 16384 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t none iter (some 16384) box
    have hp1088 : evalInt env M₀ (.var (.param 1088 .w64)) = some (paramInt L 1088 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1088]
    have hp1112 : evalInt env M₀ (.var (.param 1112 .w64)) = some (paramInt L 1112 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1112]
    have hp1120 : evalInt env M₀ (.var (.param 1120 .w64)) = some (paramInt L 1120 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1120]
    have hp1168 : evalInt env M₀ (.var (.param 1168 .w32)) = some (sz.G : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1168, C.hp1168_eq]
    have hp1172 : evalInt env M₀ (.var (.param 1172 .w32)) = some (paramInt L 1172 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1172]
    have hp1176 : evalInt env M₀ (.var (.param 1176 .w32)) = some (paramInt L 1176 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1176]
    have hcidy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv]
    have ht131 : evalInt env M₀ t157 = some ((cid.y : ℤ) / (sz.G : ℤ)) :=
      evalInt_fastDivmod_quot hp1168 hp1172 hp1176 hcidy
        hG_pos C.hG_lt31 C.hp1172_rng.1 C.hp1172_rng.2 C.hp1176_nn C.hfd_ep_s
        (Int.natCast_nonneg _) (by omega) C.hfd_ep
    have hdiv16384 : (box : ℤ) / 16384 = 0 := by omega
    have hidx : ({ view := 1, indices := [t25, t162, t166, t167] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ) / (sz.G : ℤ),
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 8192 % 2 * 64) + (cid.x : ℤ) * 128,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 16 * 8] := by
      structural_eval_indices <;> (try simp only [hdiv16384]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t197 =
        some ((paramInt L 1088 .w64 + ((cid.z : ℤ) * paramInt L 1120 .w64 +
          ((cid.y : ℤ) / (sz.G : ℤ)) * paramInt L 1112 .w64 + (cid.x : ℤ) * 16384 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t197 (paramInt L 1088 .w64 + ((cid.z : ℤ) * paramInt L 1120 .w64 +
          ((cid.y : ℤ) / (sz.G : ℤ)) * paramInt L 1112 .w64 + (cid.x : ℤ) * 16384 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dk_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (g := (cid.y : ℤ) / (sz.G : ℤ)) (nBlock := (cid.x : ℤ)) (k := (box : ℤ))
      ⟨by omega, hcz⟩ ⟨hdiv_nn, hdiv_lt⟩ ⟨by omega, hcx⟩ ⟨by omega, hbox_lt⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[12]: dk_semaphore (outputs[6], t191 + t192, param 1184)
    refine ⟨trivial, ?_⟩
    intro iter _hit box _hbox _hgd layout hlay
    set env := cutIterBoxEnv cuts L cid t none iter none box
    set env0 := cutIter0Env cuts L cid t 0
    have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos
    have hsk_pos := C.hseqk_pos; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
    have hHk16 : (sz.Hk : ℤ) < 2 ^ 16 := by
      have : sz.Hk * 1 ≤ sz.Hk * sz.G := Nat.mul_le_mul_left sz.Hk (by omega); omega
    have hNN_BHk_le : (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31 := by exact_mod_cast C.hNN_B_Hk_le
    have hp16 : evalInt env0 M₀ (.var (.param 16 .w32)) = some (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_16, C.hp16_eq]
    have hp1100 : evalInt env0 M₀ (.var (.param 1100 .w32)) = some (sz.Hk : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1100, C.hp1100_eq]
    have hp1200 : evalInt env0 M₀ (.var (.param 1200 .w32)) = some (sz.B : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1200, C.hp1200_eq]
    have ht389 : evalInt env0 M₀ t389 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    have ht394 : evalInt env0 M₀ t394 = some (((sz.NN : ℤ) - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
      have : evalInt env0 M₀ t394 = some ((((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
        structural_eval_dag
      rw [this]; congr 1; rw [show ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 = (sz.NN : ℤ) by omega]
    obtain ⟨z191, hz191_0, hz191_nn, hz191_lt⟩ := extract_cut_s64_lt (tc := t191) (ts := t400) rfl ht389
      (hcuts _ (List.getElem_mem (show 8 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 9 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    obtain ⟨z192, hz192_0, hz192_nn, hz192_le⟩ := extract_cut_s32_le (tc := t192) (ts := t401) rfl ht394
      (hcuts _ (List.getElem_mem (show 10 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 11 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    have ht92_e : evalInt env M₀ t92 =
        some (((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) % 2 ^ 64) := by
      have : EvalMod 64 env M₀ t92 ((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) := by
        structural_eval_dag
      exact this
    have ht92_0 : evalInt env0 M₀ t92 =
        some (((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) % 2 ^ 64) := by
      have : EvalMod 64 env0 M₀ t92 ((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) := by
        structural_eval_dag
      exact this
    have hz191 : evalInt env M₀ t191 = some z191 := by
      rw [← hz191_0, t191]
      simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht92_e, evalVal_of_evalInt ht92_0]; rfl
    have hz192 : evalInt env M₀ t192 = some z192 := by
      rw [← hz192_0, t192]
      simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht92_e, evalVal_of_evalInt ht92_0]; rfl
    have hp1184 : evalInt env M₀ (.var (.param 1184 .w64)) = some (paramInt L 1184 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1184]
    have hz_sum_lt : z191 + z192 < (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) := by nlinarith
    have hidx : ({ view := 6, indices := [t195] } : ViewElem).indicesAt env M₀ = some [z191 + z192] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t198 = some ((paramInt L 1184 .w64 + (z191 + z192) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t198 (paramInt L 1184 .w64 + (z191 + z192) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dk_semaphore_write_target C layout hlay (k := z191 + z192) (by omega) hz_sum_lt rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  exact False.elim (List.not_mem_nil hw)

theorem writes_land : summary.IterBoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw
  have hsplit : w ∈ summary.writes.take 9 ∨ w ∈ summary.writes.drop 9 := by
    rw [← List.mem_append, List.take_append_drop]; exact hw
  rcases hsplit with h | h
  · exact writes_land_dq L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w h
  · exact writes_land_dkv_accum L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w h

end StructuralProofs

end FA_3.FlashAttnBwdSm90.«0b2555204f».Structural
