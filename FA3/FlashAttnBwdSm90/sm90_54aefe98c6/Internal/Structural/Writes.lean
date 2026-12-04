import FA3.FlashAttnBwdSm90.sm90_54aefe98c6.Internal.Structural.Core

/-! Write-event landing proofs for `FA-3/FlashAttnBwdSm90` (`54aefe98c6`). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«54aefe98c6».Structural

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


private theorem writes_land_dq :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes.take 6,
        summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw cid t hgrid
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have hcx : (cid.x : ℤ) < sz.NN := by have := hgrid.1; rw [C.hgx] at this; omega
  have hcy : (cid.y : ℤ) < sz.Hk := by have := hgrid.2.1; rw [C.hgy] at this; omega
  have hcz : (cid.z : ℤ) < sz.B := by have := hgrid.2.2.1; rw [C.hgz] at this; omega
  have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
  have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
  have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  dsimp only [summary, List.take, List.drop] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t43, site := 1178, entry := t4 }) iter (some 5120) box
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have ht3 : HoldsIn env M₀ t3 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite ht2
      dsimp only [t3] at ht3
      rw [holdsIn_ite_iff hv] at ht3; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h81 hit
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t21, t22, t29, t34] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 10 * 8) + (2 * (iter : ℤ)) * 80,
          (box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t20 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ)) * 10240 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t20 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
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
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t43, site := 1178, entry := t4 }) iter (some 5120) box
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have ht3 : HoldsIn env M₀ t3 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite ht2
      dsimp only [t3] at ht3
      rw [holdsIn_ite_iff hv] at ht3; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h81 hit
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t21, t22, t71, t76] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + (2 * (iter : ℤ)) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t65 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ)) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t65 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ)) * 10240 + (5120 + (box : ℤ))) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := 2 * (iter : ℤ)) (k := 5120 + (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t43, site := 1178, entry := t4 }) iter (some 5120) box
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have ht3 : HoldsIn env M₀ t3 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite ht2
      dsimp only [t3] at ht3
      rw [holdsIn_ite_iff hv] at ht3; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h81 hit
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t21, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t25) (t84), t34] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 10 * 8) + (2 * (iter : ℤ) + 1) * 80,
          (box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t83 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t83 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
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
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t43, site := 1178, entry := t4 }) iter (some 5120) box
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have ht3 : HoldsIn env M₀ t3 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite ht2
      dsimp only [t3] at ht3
      rw [holdsIn_ite_iff hv] at ht3; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h81 hit
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t21, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t94) (t95), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t97) (t98)) (t99)] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + (2 * (iter : ℤ) + 1) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t90 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t90 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (5120 + (box : ℤ))) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := 2 * (iter : ℤ) + 1) (k := 5120 + (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t none iter (some 5120) box
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have ht35 : evalInt env M₀ t35 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t35 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hNM_odd : (sz.NM : ℤ) % 2 = 1 := by
      have ht36 : evalInt env M₀ t36 = some (sz.NM : ℤ) := by
        have : evalInt env M₀ t36 = some (max (sz.NM : ℤ) 1) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht37 : evalInt env M₀ t37 = some ((sz.NM : ℤ) % 2) := by structural_eval_dag
      have hne0 : HoldsIn env M₀ (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t37) (SymTerm.const 0))) :=
        (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have h37m : EvalMod 32 env M₀ t37 ((sz.NM : ℤ) % 2) := by
        unfold EvalMod; rw [ht37]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have heq0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t37) (SymTerm.const 0)) =
          some (if (sz.NM : ℤ) % 2 = 0 then 1 else 0) :=
        evalInt_setp_eq_mod h37m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite heq0
      rw [holdsIn_ite_iff hv] at hne0; omega
    have ht109 : evalInt env M₀ t109 = some (((sz.NM : ℤ) - 1) / 2) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) / 2 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t38 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t38 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h39 : evalInt env M₀ t39 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t39)) =
            some (((sz.NM : ℤ) - 1) / 2) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t39)) =
              some (1 + ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht107 : evalInt env M₀ t107 = some (((sz.NM : ℤ) - 1) * 10240) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) * 10240 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t38 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t38 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h40 : evalInt env M₀ t40 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by structural_eval_dag
        have hNM3 : 3 ≤ (sz.NM : ℤ) := by omega
        have hsub40 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 1)) =
            some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by
          have h40m : EvalMod 64 env M₀ t40 (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by
            unfold EvalMod; rw [h40]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
          have hs := EvalMod.sub (t := { basic := .b, width := .w64 }) h40m (EvalMod.const 64 env M₀ (z := 1) (by omega) (by omega))
          unfold EvalMod at hs; simp only [Width.bits] at hs; rw [hs]; congr 1; rw [add_sub_cancel_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t106) (SymTerm.const 20480)) =
            some (((sz.NM : ℤ) - 1) * 10240) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t106) (SymTerm.const 20480)) =
              some (((((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 * 2) * 10240) + 20480) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t21, t22, t111, t34] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 10 * 8) + ((sz.NM : ℤ) - 1) * 80,
          (box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t108)) (t19)) =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t108)) (t19))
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
    have ht35 : evalInt env M₀ t35 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t35 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hNM_odd : (sz.NM : ℤ) % 2 = 1 := by
      have ht36 : evalInt env M₀ t36 = some (sz.NM : ℤ) := by
        have : evalInt env M₀ t36 = some (max (sz.NM : ℤ) 1) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht37 : evalInt env M₀ t37 = some ((sz.NM : ℤ) % 2) := by structural_eval_dag
      have hne0 : HoldsIn env M₀ (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t37) (SymTerm.const 0))) :=
        (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have h37m : EvalMod 32 env M₀ t37 ((sz.NM : ℤ) % 2) := by
        unfold EvalMod; rw [ht37]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have heq0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t37) (SymTerm.const 0)) =
          some (if (sz.NM : ℤ) % 2 = 0 then 1 else 0) :=
        evalInt_setp_eq_mod h37m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite heq0
      rw [holdsIn_ite_iff hv] at hne0; omega
    have ht109 : evalInt env M₀ t109 = some (((sz.NM : ℤ) - 1) / 2) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) / 2 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t38 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t38 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h39 : evalInt env M₀ t39 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t39)) =
            some (((sz.NM : ℤ) - 1) / 2) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t39)) =
              some (1 + ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht107 : evalInt env M₀ t107 = some (((sz.NM : ℤ) - 1) * 10240) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) * 10240 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t38 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t38 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h40 : evalInt env M₀ t40 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by structural_eval_dag
        have hNM3 : 3 ≤ (sz.NM : ℤ) := by omega
        have hsub40 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (t40) (SymTerm.const 1)) =
            some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by
          have h40m : EvalMod 64 env M₀ t40 (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by
            unfold EvalMod; rw [h40]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
          have hs := EvalMod.sub (t := { basic := .b, width := .w64 }) h40m (EvalMod.const 64 env M₀ (z := 1) (by omega) (by omega))
          unfold EvalMod at hs; simp only [Width.bits] at hs; rw [hs]; congr 1; rw [add_sub_cancel_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t106) (SymTerm.const 20480)) =
            some (((sz.NM : ℤ) - 1) * 10240) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t106) (SymTerm.const 20480)) =
              some (((((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 * 2) * 10240) + 20480) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t21, t22, t118, t76] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + ((sz.NM : ℤ) - 1) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t117 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t117 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (5120 + (box : ℤ))) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := (sz.NM : ℤ) - 1) (k := 5120 + (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  exact False.elim (List.not_mem_nil hw)

private theorem writes_land_tma :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes.drop 6,
        summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw cid t hgrid
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have hcx : (cid.x : ℤ) < sz.NN := by have := hgrid.1; rw [C.hgx] at this; omega
  have hcy : (cid.y : ℤ) < sz.Hk := by have := hgrid.2.1; rw [C.hgy] at this; omega
  have hcz : (cid.z : ℤ) < sz.B := by have := hgrid.2.2.1; rw [C.hgz] at this; omega
  have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
  have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
  have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  dsimp only [summary, List.take, List.drop] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdV
    dsimp only [WriteEventSummary.guard, WriteEventSummary.loop, WriteEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    have htb := htf.eval_base (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs1 := htf.eval_stride1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs2 := htf.eval_stride2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs3 := htf.eval_stride3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have hsk_le := C.hseqk_le; have hNN := C.hNN_eq; have hDv_le := C.hDv_le
    structural_eval_guard hgd
    clean_dag_guards
    have h142 : evalInt env M₀ t142 = some (cid.y : ℤ) := by
      have : evalInt env M₀ t142 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have h145 : evalInt env M₀ t145 = some (cid.z : ℤ) := by
      have : evalInt env M₀ t145 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 4, indices := [t145, t140, t142, t138] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128, (cid.y : ℤ), (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t144) (t146)) =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t144) (t146))
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_write_target C true layout hlay htf
      (b := (cid.z : ℤ)) (j := (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) (g := (cid.y : ℤ)) (d := (box : ℤ) % 64)
      ⟨by omega, hcz⟩ ⟨by omega, by omega⟩ ⟨by omega, hcy⟩ ⟨by omega, by simp only [Bool.false_eq_true, ite_true, ite_false]; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdV
    dsimp only [WriteEventSummary.guard, WriteEventSummary.loop, WriteEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    have htb := htf.eval_base (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs1 := htf.eval_stride1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs2 := htf.eval_stride2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs3 := htf.eval_stride3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have hsk_le := C.hseqk_le; have hNN := C.hNN_eq; have hDv_le := C.hDv_le
    structural_eval_guard hgd
    clean_dag_guards
    have h142 : evalInt env M₀ t142 = some (cid.y : ℤ) := by
      have : evalInt env M₀ t142 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have h145 : evalInt env M₀ t145 = some (cid.z : ℤ) := by
      have : evalInt env M₀ t145 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 4, indices := [t145, t140, t142, t163] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128, (cid.y : ℤ), 64 + (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t165) (t146)) =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t165) (t146))
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_write_target C true layout hlay htf
      (b := (cid.z : ℤ)) (j := (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) (g := (cid.y : ℤ)) (d := 64 + (box : ℤ) % 64)
      ⟨by omega, hcz⟩ ⟨by omega, by omega⟩ ⟨by omega, hcy⟩ ⟨by omega, by simp only [Bool.false_eq_true, ite_true, ite_false]; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdK
    dsimp only [WriteEventSummary.guard, WriteEventSummary.loop, WriteEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    have htb := htf.eval_base (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs1 := htf.eval_stride1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs2 := htf.eval_stride2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs3 := htf.eval_stride3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have hsk_le := C.hseqk_le; have hNN := C.hNN_eq; have hD_le := C.hD_le
    structural_eval_guard hgd
    clean_dag_guards
    have h142 : evalInt env M₀ t142 = some (cid.y : ℤ) := by
      have : evalInt env M₀ t142 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have h145 : evalInt env M₀ t145 = some (cid.z : ℤ) := by
      have : evalInt env M₀ t145 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 3, indices := [t145, t140, t142, t138] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128, (cid.y : ℤ), (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t179) (t180)) =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t179) (t180))
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_write_target C false layout hlay htf
      (b := (cid.z : ℤ)) (j := (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) (g := (cid.y : ℤ)) (d := (box : ℤ) % 64)
      ⟨by omega, hcz⟩ ⟨by omega, by omega⟩ ⟨by omega, hcy⟩ ⟨by omega, by simp only [Bool.false_eq_true, ite_true, ite_false]; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdK
    dsimp only [WriteEventSummary.guard, WriteEventSummary.loop, WriteEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    have htb := htf.eval_base (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs1 := htf.eval_stride1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs2 := htf.eval_stride2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs3 := htf.eval_stride3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have hsk_le := C.hseqk_le; have hNN := C.hNN_eq; have hD_le := C.hD_le
    structural_eval_guard hgd
    clean_dag_guards
    have h142 : evalInt env M₀ t142 = some (cid.y : ℤ) := by
      have : evalInt env M₀ t142 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have h145 : evalInt env M₀ t145 = some (cid.z : ℤ) := by
      have : evalInt env M₀ t145 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 3, indices := [t145, t140, t142, t163] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128, (cid.y : ℤ), 64 + (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t182) (t180)) =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t182) (t180))
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_write_target C false layout hlay htf
      (b := (cid.z : ℤ)) (j := (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) (g := (cid.y : ℤ)) (d := 64 + (box : ℤ) % 64)
      ⟨by omega, hcz⟩ ⟨by omega, by omega⟩ ⟨by omega, hcy⟩ ⟨by omega, by simp only [Bool.false_eq_true, ite_true, ite_false]; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  exact False.elim (List.not_mem_nil hw)

theorem writes_land : summary.BoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw
  have hw' : w ∈ summary.writes.take 6 ∨ w ∈ summary.writes.drop 6 := by
    rw [← List.mem_append, List.take_append_drop]; exact hw
  rcases hw' with hw' | hw'
  · exact writes_land_dq L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw'
  · exact writes_land_tma L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw'


end StructuralProofs

end FA_3.FlashAttnBwdSm90.«54aefe98c6».Structural
