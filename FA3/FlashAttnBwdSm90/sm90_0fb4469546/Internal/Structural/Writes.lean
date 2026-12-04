import FA3.FlashAttnBwdSm90.sm90_0fb4469546.Internal.Structural.Core

/-! Write-event landing proofs for `FA-3/FlashAttnBwdSm90` (`0fb4469546`). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«0fb4469546».Structural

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
  have hcy : (cid.y : ℤ) < sz.Hk := by have := hgrid.2.1; rw [C.hgy] at this; omega
  have hcz : (cid.z : ℤ) < sz.B := by have := hgrid.2.2.1; rw [C.hgz] at this; omega
  have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
  have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
  have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
  have hHk16 : (sz.Hk : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; rw [C.hgy] at this; omega
  have hB16 : (sz.B : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; rw [C.hgz] at this; omega
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  dsimp only [summary, List.take, List.drop] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t42, tripsHold := t45, site := 1187, entry := t5 }) iter (some 5120) box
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
    have hidx : ({ view := 0, indices := [t23, t24, t31, t36] } : ViewElem).indicesAt env M₀ =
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
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t42, tripsHold := t45, site := 1187, entry := t5 }) iter (some 5120) box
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
    have hidx : ({ view := 0, indices := [t23, t24, t73, t78] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + (2 * (iter : ℤ)) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t67 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ)) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t67 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ)) * 10240 + (5120 + (box : ℤ))) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := 2 * (iter : ℤ)) (k := 5120 + (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[2]: dq_semaphore (t92)
    obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box _hbox hgd layout hlay
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      set env0 := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t42, tripsHold := t45, site := 1187, entry := t5 }) iter none box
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
    have henv_eq : cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t42, tripsHold := t45, site := 1187, entry := t5 }) iter none box =
        cutIter0Env cuts L cid t iter := by
      funext v; cases v with
      | iter d => cases d <;> rfl
      | _ => rfl
    set env := cutIter0Env cuts L cid t iter
    have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos; have hG1 := C.hG_eq1
    have hNM_BH_le : (sz.NM : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31 := by
      have := C.hNM_B_H_le; rw [hG1, mul_one] at this; exact_mod_cast this
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some (sz.Hk : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1000]
    have ht37 : evalInt env M₀ t37 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t37 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have ht366 : evalInt env M₀ t366 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    have ht372 : evalInt env M₀ t372 = some (((sz.NM : ℤ) - 2) * (sz.Hk : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z89, hz89, hz89_0, hz89_lt⟩ := extract_cut_s64_lt (tc := t89) (ts := t379) rfl ht366
      (hcuts _ (List.getElem_mem (show 0 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 1 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    obtain ⟨z92, hz92, hz92_0, hz92_le⟩ := extract_cut_s32_le (tc := t92) (ts := t380) rfl ht372
      (hcuts _ (List.getElem_mem (show 2 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 3 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    have hz_sum_lt : z92 + z89 < (sz.NM : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) := by nlinarith
    have hidx : ({ view := 5, indices := [SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) t92) t89] } : ViewElem).indicesAt env M₀ =
        some [z92 + z89] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t94 = some ((paramInt L 1000 .w64 + (z92 + z89) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t94 (paramInt L 1000 .w64 + (z92 + z89) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_semaphore_write_target C layout hlay (k := z92 + z89) (by omega) hz_sum_lt rfl
    rw [henv_eq]
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t42, tripsHold := t45, site := 1187, entry := t5 }) iter (some 5120) box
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
    have hidx : ({ view := 0, indices := [t23, t24, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t27) (t98), t36] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 10 * 8) + (2 * (iter : ℤ) + 1) * 80,
          (box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t97 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t97 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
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
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t42, tripsHold := t45, site := 1187, entry := t5 }) iter (some 5120) box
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
    have hidx : ({ view := 0, indices := [t23, t24, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t108) (t109), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t111) (t112)) (t113)] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + (2 * (iter : ℤ) + 1) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t104 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t104 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          (2 * (iter : ℤ) + 1) * 10240 + (5120 + (box : ℤ))) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := 2 * (iter : ℤ) + 1) (k := 5120 + (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[5]: dq_semaphore (t119)
    obtain ⟨htc, hit_lt⟩ := dq_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box _hbox hgd layout hlay
    have h81 : 81 ≤ paramInt L 0 .w32 := by
      set env0 := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t42, tripsHold := t45, site := 1187, entry := t5 }) iter none box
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
    have henv_eq : cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t42, tripsHold := t45, site := 1187, entry := t5 }) iter none box =
        cutIter0Env cuts L cid t iter := by
      funext v; cases v with
      | iter d => cases d <;> rfl
      | _ => rfl
    set env := cutIter0Env cuts L cid t iter
    have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos; have hG1 := C.hG_eq1
    have hNM_BH_le : (sz.NM : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31 := by
      have := C.hNM_B_H_le; rw [hG1, mul_one] at this; exact_mod_cast this
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some (sz.Hk : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1000]
    have ht37 : evalInt env M₀ t37 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t37 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have ht366 : evalInt env M₀ t366 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    have ht375 : evalInt env M₀ t375 = some (((sz.NM : ℤ) - 1) * (sz.Hk : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z89, hz89, hz89_0, hz89_lt⟩ := extract_cut_s64_lt (tc := t89) (ts := t379) rfl ht366
      (hcuts _ (List.getElem_mem (show 0 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 1 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    obtain ⟨z119, hz119, hz119_0, hz119_le⟩ := extract_cut_s32_le (tc := t119) (ts := t381) rfl ht375
      (hcuts _ (List.getElem_mem (show 4 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 5 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    have hz_sum_lt : z89 + z119 < (sz.NM : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) := by nlinarith
    have hidx : ({ view := 5, indices := [SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t89 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) t119)] } : ViewElem).indicesAt env M₀ =
        some [z89 + z119] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t121 = some ((paramInt L 1000 .w64 + (z89 + z119) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t121 (paramInt L 1000 .w64 + (z89 + z119) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_semaphore_write_target C layout hlay (k := z89 + z119) (by omega) hz_sum_lt rfl
    rw [henv_eq]
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t none iter (some 5120) box
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have ht35 : evalInt env M₀ t37 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t37 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hNM_odd : (sz.NM : ℤ) % 2 = 1 := by
      have ht36 : evalInt env M₀ t38 = some (sz.NM : ℤ) := by
        have : evalInt env M₀ t38 = some (max (sz.NM : ℤ) 1) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht37 : evalInt env M₀ t39 = some ((sz.NM : ℤ) % 2) := by structural_eval_dag
      have hne0 : HoldsIn env M₀ (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t39) (SymTerm.const 0))) :=
        (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have h37m : EvalMod 32 env M₀ t39 ((sz.NM : ℤ) % 2) := by
        unfold EvalMod; rw [ht37]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have heq0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t39) (SymTerm.const 0)) =
          some (if (sz.NM : ℤ) % 2 = 0 then 1 else 0) :=
        evalInt_setp_eq_mod h37m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite heq0
      rw [holdsIn_ite_iff hv] at hne0; omega
    have ht109 : evalInt env M₀ t128 = some (((sz.NM : ℤ) - 1) / 2) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) / 2 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t40 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t40 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h39 : evalInt env M₀ t41 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t41)) =
            some (((sz.NM : ℤ) - 1) / 2) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t41)) =
              some (1 + ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht125 : evalInt env M₀ t125 = some ((sz.NM : ℤ) - 1) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show (sz.NM : ℤ) - 1 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t40 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t40 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h40 : evalInt env M₀ t42 = some ((sz.NM : ℤ) / 2) := by
          have : evalInt env M₀ t42 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by structural_eval_dag
          rw [this]; congr 1; omega
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) t42 (SymTerm.const 2)) =
            some ((sz.NM : ℤ) - 1) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) t42 (SymTerm.const 2)) =
              some (((sz.NM : ℤ) / 2) * 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht126 : evalInt env M₀ t126 = some (((sz.NM : ℤ) - 1) * 10240) := by structural_eval_dag
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t23, t24, t130, t36] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 10 * 8) + ((sz.NM : ℤ) - 1) * 80,
          (box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t127)) (t21)) =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t127)) (t21))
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
    have ht35 : evalInt env M₀ t37 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t37 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hNM_odd : (sz.NM : ℤ) % 2 = 1 := by
      have ht36 : evalInt env M₀ t38 = some (sz.NM : ℤ) := by
        have : evalInt env M₀ t38 = some (max (sz.NM : ℤ) 1) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht37 : evalInt env M₀ t39 = some ((sz.NM : ℤ) % 2) := by structural_eval_dag
      have hne0 : HoldsIn env M₀ (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t39) (SymTerm.const 0))) :=
        (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).2
      have h37m : EvalMod 32 env M₀ t39 ((sz.NM : ℤ) % 2) := by
        unfold EvalMod; rw [ht37]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have heq0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t39) (SymTerm.const 0)) =
          some (if (sz.NM : ℤ) % 2 = 0 then 1 else 0) :=
        evalInt_setp_eq_mod h37m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite heq0
      rw [holdsIn_ite_iff hv] at hne0; omega
    have ht109 : evalInt env M₀ t128 = some (((sz.NM : ℤ) - 1) / 2) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show ((sz.NM : ℤ) - 1) / 2 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t40 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t40 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h39 : evalInt env M₀ t41 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t41)) =
            some (((sz.NM : ℤ) - 1) / 2) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t41)) =
              some (1 + ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht125 : evalInt env M₀ t125 = some ((sz.NM : ℤ) - 1) := by
      have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have ht2 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
        simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      by_cases hlt81 : paramInt L 0 .w32 < 81
      · rw [if_pos hlt81] at ht2
        rw [show (sz.NM : ℤ) - 1 = 0 by omega]
        exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg hlt81] at ht2
        have h38 : evalInt env M₀ t40 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
          have : evalInt env M₀ t40 = some ((((max (sz.NM : ℤ) 1) - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        have h40 : evalInt env M₀ t42 = some ((sz.NM : ℤ) / 2) := by
          have : evalInt env M₀ t42 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by structural_eval_dag
          rw [this]; congr 1; omega
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) t42 (SymTerm.const 2)) =
            some ((sz.NM : ℤ) - 1) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) t42 (SymTerm.const 2)) =
              some (((sz.NM : ℤ) / 2) * 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht2 hfb
    have ht126 : evalInt env M₀ t126 = some (((sz.NM : ℤ) - 1) * 10240) := by structural_eval_dag
    have hdiv10240 : (box : ℤ) / 10240 = 0 := by omega
    have hdiv5120 : (box : ℤ) / 5120 = 0 := by omega
    have hdiv5120_hi : (5120 + (box : ℤ)) / 5120 = 1 := by omega
    have hdiv10240_hi : (5120 + (box : ℤ)) / 10240 = 0 := by omega
    have hidx : ({ view := 0, indices := [t23, t24, t137, t78] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.y : ℤ),
          ((5120 + (box : ℤ)) % 2 + (5120 + (box : ℤ)) / 4 % 4 * 2 + (5120 + (box : ℤ)) / 512 % 10 * 8) + ((sz.NM : ℤ) - 1) * 80,
          (5120 + (box : ℤ)) / 2 % 2 * 8 + (5120 + (box : ℤ)) / 16 % 8 + (5120 + (box : ℤ)) / 128 % 4 * 16 + (5120 + (box : ℤ)) / 5120 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hdiv10240, hdiv5120, hdiv5120_hi, hdiv10240_hi]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t136 =
        some ((paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (5120 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
      have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
      have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
      have hraw : EvalMod 64 env M₀ t136 (paramInt L 64 .w64 + ((cid.z : ℤ) * paramInt L 96 .w64 + (cid.y : ℤ) * paramInt L 88 .w64 +
          ((sz.NM : ℤ) - 1) * 10240 + (5120 + (box : ℤ))) * 4) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := (cid.z : ℤ)) (h := (cid.y : ℤ)) (mBlock := (sz.NM : ℤ) - 1) (k := 5120 + (box : ℤ))
      ⟨by omega, hcz⟩ ⟨by omega, hcy⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[8]: dq_semaphore (t143, loop = none)
    refine ⟨trivial, ?_⟩
    intro iter _hit box _hbox _hgd layout hlay
    set env := cutIterBoxEnv cuts L cid t none iter none box
    set env0 := cutIter0Env cuts L cid t 0
    have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos; have hG1 := C.hG_eq1
    have hNM_BH_le : (sz.NM : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31 := by
      have := C.hNM_B_H_le; rw [hG1, mul_one] at this; exact_mod_cast this
    have hp0 : evalInt env0 M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hp8 : evalInt env0 M₀ (.var (.param 8 .w32)) = some (sz.Hk : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env0 M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have ht37 : evalInt env0 M₀ t37 = some (sz.NM : ℤ) := by
      have : evalInt env0 M₀ t37 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have ht366 : evalInt env0 M₀ t366 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    have ht375 : evalInt env0 M₀ t375 = some (((sz.NM : ℤ) - 1) * (sz.Hk : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z89, hz89_0, hz89_nn, hz89_lt⟩ := extract_cut_s64_lt (tc := t89) (ts := t379) rfl ht366
      (hcuts _ (List.getElem_mem (show 0 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 1 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    obtain ⟨z143, hz143_0, hz143_nn, hz143_le⟩ := extract_cut_s32_le (tc := t143) (ts := t382) rfl ht375
      (hcuts _ (List.getElem_mem (show 6 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 7 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    have ht88_e : evalInt env M₀ t88 =
        some (((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) % 2 ^ 64) := by
      have : EvalMod 64 env M₀ t88 ((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) := by
        structural_eval_dag
      exact this
    have ht88_0 : evalInt env0 M₀ t88 =
        some (((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) % 2 ^ 64) := by
      have : EvalMod 64 env0 M₀ t88 ((cid.z : ℤ) * 140737488355328 + ((cid.y : ℤ) * 2147483648 + (cid.x : ℤ))) := by
        structural_eval_dag
      exact this
    have hz89 : evalInt env M₀ t89 = some z89 := by
      rw [← hz89_0, t89]
      simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht88_e, evalVal_of_evalInt ht88_0]; rfl
    have hz143 : evalInt env M₀ t143 = some z143 := by
      rw [← hz143_0, t143]
      simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht88_e, evalVal_of_evalInt ht88_0]; rfl
    have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1000]
    have hz_sum_lt : z89 + z143 < (sz.NM : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) := by nlinarith
    have hidx : ({ view := 5, indices := [SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t89 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) t143)] } : ViewElem).indicesAt env M₀ =
        some [z89 + z143] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t145 = some ((paramInt L 1000 .w64 + (z89 + z143) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t145 (paramInt L 1000 .w64 + (z89 + z143) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_semaphore_write_target C layout hlay (k := z89 + z143) (by omega) hz_sum_lt rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  exact False.elim (List.not_mem_nil hw)

private theorem writes_land_tma :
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
  have hcy : (cid.y : ℤ) < sz.Hk := by have := hgrid.2.1; rw [C.hgy] at this; omega
  have hcz : (cid.z : ℤ) < sz.B := by have := hgrid.2.2.1; rw [C.hgz] at this; omega
  have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
  have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
  have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
  have hHk16 : (sz.Hk : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; rw [C.hgy] at this; omega
  have hB16 : (sz.B : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; rw [C.hgz] at this; omega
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
    have h142 : evalInt env M₀ t167 = some (cid.y : ℤ) := by
      have : evalInt env M₀ t167 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have h145 : evalInt env M₀ t170 = some (cid.z : ℤ) := by
      have : evalInt env M₀ t170 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 4, indices := [t170, t165, t167, t163] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128, (cid.y : ℤ), (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t169) (t171)) =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t169) (t171))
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
    have h142 : evalInt env M₀ t167 = some (cid.y : ℤ) := by
      have : evalInt env M₀ t167 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have h145 : evalInt env M₀ t170 = some (cid.z : ℤ) := by
      have : evalInt env M₀ t170 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 4, indices := [t170, t165, t167, t188] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128, (cid.y : ℤ), 64 + (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t190) (t171)) =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t190) (t171))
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
    have h142 : evalInt env M₀ t167 = some (cid.y : ℤ) := by
      have : evalInt env M₀ t167 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have h145 : evalInt env M₀ t170 = some (cid.z : ℤ) := by
      have : evalInt env M₀ t170 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 3, indices := [t170, t165, t167, t163] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128, (cid.y : ℤ), (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t204) (t205)) =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t204) (t205))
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
    have h142 : evalInt env M₀ t167 = some (cid.y : ℤ) := by
      have : evalInt env M₀ t167 = some ((cid.y : ℤ) + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have h145 : evalInt env M₀ t170 = some (cid.z : ℤ) := by
      have : evalInt env M₀ t170 = some ((cid.z : ℤ) + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 3, indices := [t170, t165, t167, t188] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128, (cid.y : ℤ), 64 + (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t207) (t205)) =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t207) (t205))
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + ((cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_write_target C false layout hlay htf
      (b := (cid.z : ℤ)) (j := (cid.x : ℤ) * 128 + (box : ℤ) / 64 % 128) (g := (cid.y : ℤ)) (d := 64 + (box : ℤ) % 64)
      ⟨by omega, hcz⟩ ⟨by omega, by omega⟩ ⟨by omega, hcy⟩ ⟨by omega, by simp only [Bool.false_eq_true, ite_true, ite_false]; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  exact False.elim (List.not_mem_nil hw)

theorem writes_land : summary.IterBoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw
  have hw' : w ∈ summary.writes.take 9 ∨ w ∈ summary.writes.drop 9 := by
    rw [← List.mem_append, List.take_append_drop]; exact hw
  rcases hw' with hw' | hw'
  · exact writes_land_dq L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw'
  · exact writes_land_tma L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw'


end StructuralProofs

end FA_3.FlashAttnBwdSm90.«0fb4469546».Structural
