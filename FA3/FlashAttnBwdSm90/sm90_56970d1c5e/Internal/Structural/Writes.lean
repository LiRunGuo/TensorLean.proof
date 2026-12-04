import FA3.FlashAttnBwdSm90.sm90_56970d1c5e.Internal.Structural.Core

/-! Write-event landing proofs for `FA-3/FlashAttnBwdSm90` (`56970d1c5e`). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb0EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«56970d1c5e».Structural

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
  have hcy : (cid.y : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by have := hgrid.2.1; rw [C.hgy] at this; exact_mod_cast this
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
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t44, tripsHold := t47, site := 1571, entry := t4 }) iter (some 5120) box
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
    have hidx : ({ view := 0, indices := [t23, t24, t32, t38] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 10 * 8) + (2 * (iter : ℤ)) * 80,
          (box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t22 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ)) * 10240 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t22 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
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
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t44, tripsHold := t47, site := 1571, entry := t4 }) iter (some 5120) box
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
    have hidx : ({ view := 0, indices := [t23, t24, t75, t80] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + (2 * (iter : ℤ)) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t69 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ)) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t69 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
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
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t44, tripsHold := t47, site := 1571, entry := t4 }) iter (some 5120) box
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
    have hidx : ({ view := 0, indices := [t23, t24, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t28) (t88), t38] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 10 * 8) + (2 * (iter : ℤ) + 1) * 80,
          (box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t87 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t87 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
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
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t44, tripsHold := t47, site := 1571, entry := t4 }) iter (some 5120) box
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
    have hidx : ({ view := 0, indices := [t23, t24, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t98) (t99), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t101) (t102)) (t103)] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + (2 * (iter : ℤ) + 1) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t94 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t94 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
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
    have ht35 : evalInt env M₀ t39 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t39 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hNM_odd : (sz.NM : ℤ) % 2 = 1 := by
      have ht36 : evalInt env M₀ t40 = some (sz.NM : ℤ) := by
        have : evalInt env M₀ t40 = some (max (sz.NM : ℤ) 1) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht37 : evalInt env M₀ t41 = some ((sz.NM : ℤ) % 2) := by structural_eval_dag
      have hne0 : HoldsIn env M₀ (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.const 0))) :=
        (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have h37m : EvalMod 32 env M₀ t41 ((sz.NM : ℤ) % 2) := by
        unfold EvalMod; rw [ht37]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have heq0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.const 0)) =
          some (if (sz.NM : ℤ) % 2 = 0 then 1 else 0) :=
        evalInt_setp_eq_mod h37m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite heq0
      rw [holdsIn_ite_iff hv] at hne0; omega
    have ht109 : evalInt env M₀ t113 = some (((sz.NM : ℤ) - 1) / 2) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) / 2 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t42 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t42 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h39 : evalInt env M₀ t43 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t43)) =
            some (((sz.NM : ℤ) - 1) / 2) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t43)) =
              some (1 + ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht107 : evalInt env M₀ t111 = some (((sz.NM : ℤ) - 1) * 10240) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) * 10240 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t42 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t42 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h40 : evalInt env M₀ t44 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by structural_eval_dag
        have hNM3 : 3 ≤ (sz.NM : ℤ) := by omega
        have hsub40 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (t44) (SymTerm.const 1)) =
            some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by
          have h40m : EvalMod 64 env M₀ t44 (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by
            unfold EvalMod; rw [h40]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
          have hs := EvalMod.sub (t := { basic := .b, width := .w64 }) h40m (EvalMod.const 64 env M₀ (z := 1) (by omega) (by omega))
          unfold EvalMod at hs; simp only [Width.bits] at hs; rw [hs]; congr 1; rw [add_sub_cancel_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t110) (SymTerm.const 20480)) =
            some (((sz.NM : ℤ) - 1) * 10240) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t110) (SymTerm.const 20480)) =
              some (((((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 * 2) * 10240) + 20480) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t23, t24, t115, t38] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 10 * 8) + ((sz.NM : ℤ) - 1) * 80,
          (box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t112)) (t21)) =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t112)) (t21))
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
    have ht35 : evalInt env M₀ t39 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t39 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hNM_odd : (sz.NM : ℤ) % 2 = 1 := by
      have ht36 : evalInt env M₀ t40 = some (sz.NM : ℤ) := by
        have : evalInt env M₀ t40 = some (max (sz.NM : ℤ) 1) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht37 : evalInt env M₀ t41 = some ((sz.NM : ℤ) % 2) := by structural_eval_dag
      have hne0 : HoldsIn env M₀ (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.const 0))) :=
        (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have h37m : EvalMod 32 env M₀ t41 ((sz.NM : ℤ) % 2) := by
        unfold EvalMod; rw [ht37]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have heq0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.const 0)) =
          some (if (sz.NM : ℤ) % 2 = 0 then 1 else 0) :=
        evalInt_setp_eq_mod h37m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite heq0
      rw [holdsIn_ite_iff hv] at hne0; omega
    have ht109 : evalInt env M₀ t113 = some (((sz.NM : ℤ) - 1) / 2) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) / 2 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t42 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t42 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h39 : evalInt env M₀ t43 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t43)) =
            some (((sz.NM : ℤ) - 1) / 2) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t43)) =
              some (1 + ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht107 : evalInt env M₀ t111 = some (((sz.NM : ℤ) - 1) * 10240) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) * 10240 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t42 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t42 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h40 : evalInt env M₀ t44 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by structural_eval_dag
        have hNM3 : 3 ≤ (sz.NM : ℤ) := by omega
        have hsub40 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (t44) (SymTerm.const 1)) =
            some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by
          have h40m : EvalMod 64 env M₀ t44 (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by
            unfold EvalMod; rw [h40]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
          have hs := EvalMod.sub (t := { basic := .b, width := .w64 }) h40m (EvalMod.const 64 env M₀ (z := 1) (by omega) (by omega))
          unfold EvalMod at hs; simp only [Width.bits] at hs; rw [hs]; congr 1; rw [add_sub_cancel_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t110) (SymTerm.const 20480)) =
            some (((sz.NM : ℤ) - 1) * 10240) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t110) (SymTerm.const 20480)) =
              some (((((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 * 2) * 10240) + 20480) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t23, t24, t122, t80] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + ((sz.NM : ℤ) - 1) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t121 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t121 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (5120 + (box : ℤ))) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := (sz.NM : ℤ) - 1) (k := 5120 + (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  exact False.elim (List.not_mem_nil hw)

private theorem writes_land_dkv_accum :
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
  have hcy : (cid.y : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by have := hgrid.2.1; rw [C.hgy] at this; exact_mod_cast this
  have hcz : (cid.z : ℤ) < sz.B := by have := hgrid.2.2.1; rw [C.hgz] at this; omega
  have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
  have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
  have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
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
    have ht131 : evalInt env M₀ t131 = some ((cid.y : ℤ) / (sz.G : ℤ)) :=
      evalInt_fastDivmod_quot hp1168 hp1172 hp1176 hcidy
        hG_pos C.hG_lt31 C.hp1172_rng.1 C.hp1172_rng.2 C.hp1176_nn C.hfd_ep_s
        (Int.natCast_nonneg _) (by omega) C.hfd_ep
    have hdiv16384 : (box : ℤ) / 16384 = 0 := by omega
    have hidx : ({ view := 2, indices := [t23, t136, t140, t141] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ) / (sz.G : ℤ),
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 8192 % 2 * 64) + (cid.x : ℤ) * 128,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 16 * 8] := by
      structural_eval_indices <;> (try simp only [hdiv16384]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t135 =
        some ((paramInt L 1128 .w64 + ((cid.z : ℤ) * paramInt L 1160 .w64 +
          ((cid.y : ℤ) / (sz.G : ℤ)) * paramInt L 1152 .w64 + (cid.x : ℤ) * 16384 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t135 (paramInt L 1128 .w64 + ((cid.z : ℤ) * paramInt L 1160 .w64 +
          ((cid.y : ℤ) / (sz.G : ℤ)) * paramInt L 1152 .w64 + (cid.x : ℤ) * 16384 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dv_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (g := (cid.y : ℤ) / (sz.G : ℤ)) (nBlock := (cid.x : ℤ)) (k := (box : ℤ))
      ⟨by omega, hcz⟩ ⟨hdiv_nn, hdiv_lt⟩ ⟨by omega, hcx⟩ ⟨by omega, hbox_lt⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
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
    have ht131 : evalInt env M₀ t131 = some ((cid.y : ℤ) / (sz.G : ℤ)) :=
      evalInt_fastDivmod_quot hp1168 hp1172 hp1176 hcidy
        hG_pos C.hG_lt31 C.hp1172_rng.1 C.hp1172_rng.2 C.hp1176_nn C.hfd_ep_s
        (Int.natCast_nonneg _) (by omega) C.hfd_ep
    have hdiv16384 : (box : ℤ) / 16384 = 0 := by omega
    have hidx : ({ view := 1, indices := [t23, t136, t140, t141] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ) / (sz.G : ℤ),
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 8192 % 2 * 64) + (cid.x : ℤ) * 128,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 16 * 8] := by
      structural_eval_indices <;> (try simp only [hdiv16384]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t166 =
        some ((paramInt L 1088 .w64 + ((cid.z : ℤ) * paramInt L 1120 .w64 +
          ((cid.y : ℤ) / (sz.G : ℤ)) * paramInt L 1112 .w64 + (cid.x : ℤ) * 16384 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t166 (paramInt L 1088 .w64 + ((cid.z : ℤ) * paramInt L 1120 .w64 +
          ((cid.y : ℤ) / (sz.G : ℤ)) * paramInt L 1112 .w64 + (cid.x : ℤ) * 16384 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dk_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (g := (cid.y : ℤ) / (sz.G : ℤ)) (nBlock := (cid.x : ℤ)) (k := (box : ℤ))
      ⟨by omega, hcz⟩ ⟨hdiv_nn, hdiv_lt⟩ ⟨by omega, hcx⟩ ⟨by omega, hbox_lt⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  exact False.elim (List.not_mem_nil hw)

theorem writes_land : summary.BoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw
  have hsplit : w ∈ summary.writes.take 6 ∨ w ∈ summary.writes.drop 6 := by
    rw [← List.mem_append, List.take_append_drop]; exact hw
  rcases hsplit with h | h
  · exact writes_land_dq L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w h
  · exact writes_land_dkv_accum L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w h

end StructuralProofs

end FA_3.FlashAttnBwdSm90.«56970d1c5e».Structural
