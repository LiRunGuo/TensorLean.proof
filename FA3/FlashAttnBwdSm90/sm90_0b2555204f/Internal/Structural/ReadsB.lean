import FA3.FlashAttnBwdSm90.sm90_0b2555204f.Internal.Structural.ReadTargets

/-! Read-event landing proofs (part 2) for `FA-3/FlashAttnBwdSm90` (`0b2555204f`). -/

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


theorem reads_land_2 :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.IterCutValSatisfies L M₀ cuts →
      ∀ r ∈ (summary.reads.drop 19).take 7,
        summary.BoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts r := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts r hr
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have hcx : (cid : Dim3) → ∀ t, InGrid L summary.ntid cid t → (cid.x : ℤ) < sz.NN := by
    intro cid t hg; have := hg.1; rw [C.hgx] at this; omega
  have hcy : (cid : Dim3) → ∀ t, InGrid L summary.ntid cid t → (cid.y : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by
    intro cid t hg; have := hg.2.1; rw [C.hgy] at this; exact_mod_cast this
  have hcz : (cid : Dim3) → ∀ t, InGrid L summary.ntid cid t → (cid.z : ℤ) < sz.B := by
    intro cid t hg; have := hg.2.2.1; rw [C.hgz] at this; omega
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hsk_le := C.hseqk_le; have hNN := C.hNN_eq; have hD_le := C.hD_le; have hDv_le := C.hDv_le
  dsimp only [summary, List.take, List.drop] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid
    obtain ⟨htc, hit_lt⟩ := read_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    have h161 : 161 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have h187n : HoldsIn (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (SymTerm.app1 (Fn1.pnot) t203) := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).2
      have hp0m : EvalMod 32 (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have h187 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ t203 = some (if paramInt L 0 .w32 < 161 then 1 else 0) := by
        simpa [t203, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 _ M₀ (z := 161) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite h187
      rw [holdsIn_ite_iff hv] at h187n; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h161 hit
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdO
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box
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
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 10, indices := [t25, t325, t26, t261] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), 160 * (iter : ℤ) + (box : ℤ) / 64 % 80, (cid.y : ℤ), (box : ℤ) % 64] := by structural_eval_indices <;> (try ring) <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t324 =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t324
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 3 layout hlay htf (b := (cid.z : ℤ)) (row := 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid
    obtain ⟨htc, hit_lt⟩ := read_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    have h161 : 161 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have h187n : HoldsIn (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (SymTerm.app1 (Fn1.pnot) t203) := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).2
      have hp0m : EvalMod 32 (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have h187 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ t203 = some (if paramInt L 0 .w32 < 161 then 1 else 0) := by
        simpa [t203, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 _ M₀ (z := 161) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite h187
      rw [holdsIn_ite_iff hv] at h187n; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h161 hit
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdO
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box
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
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 10, indices := [t25, t325, t26, t278] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), 160 * (iter : ℤ) + (box : ℤ) / 64 % 80, (cid.y : ℤ), 64 + (box : ℤ) % 64] := by structural_eval_indices <;> (try ring) <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t328 =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t328
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 3 layout hlay htf (b := (cid.z : ℤ)) (row := 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := 64 + (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid
    obtain ⟨htc, hit_lt⟩ := read_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    have h161 : 161 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have h187n : HoldsIn (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (SymTerm.app1 (Fn1.pnot) t203) := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).2
      have hp0m : EvalMod 32 (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have h187 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ t203 = some (if paramInt L 0 .w32 < 161 then 1 else 0) := by
        simpa [t203, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 _ M₀ (z := 161) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite h187
      rw [holdsIn_ite_iff hv] at h187n; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h161 hit
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmQ
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box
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
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 0, indices := [t25, t333, t26, t261] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), 80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80, (cid.y : ℤ), (box : ℤ) % 64] := by structural_eval_indices <;> (try ring) <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t332 =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t332
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 0 layout hlay htf (b := (cid.z : ℤ)) (row := 80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid
    obtain ⟨htc, hit_lt⟩ := read_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    have h161 : 161 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have h187n : HoldsIn (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (SymTerm.app1 (Fn1.pnot) t203) := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).2
      have hp0m : EvalMod 32 (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have h187 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ t203 = some (if paramInt L 0 .w32 < 161 then 1 else 0) := by
        simpa [t203, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 _ M₀ (z := 161) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite h187
      rw [holdsIn_ite_iff hv] at h187n; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h161 hit
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmQ
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box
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
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 0, indices := [t25, t333, t26, t278] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), 80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80, (cid.y : ℤ), 64 + (box : ℤ) % 64] := by structural_eval_indices <;> (try ring) <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t334 =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t334
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 0 layout hlay htf (b := (cid.z : ℤ)) (row := 80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := 64 + (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid
    obtain ⟨htc, hit_lt⟩ := read_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    have h161 : 161 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have h187n : HoldsIn (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (SymTerm.app1 (Fn1.pnot) t203) := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).2
      have hp0m : EvalMod 32 (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have h187 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ t203 = some (if paramInt L 0 .w32 < 161 then 1 else 0) := by
        simpa [t203, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 _ M₀ (z := 161) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite h187
      rw [holdsIn_ite_iff hv] at h187n; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h161 hit
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdO
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box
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
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 10, indices := [t25, t333, t26, t261] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), 80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80, (cid.y : ℤ), (box : ℤ) % 64] := by structural_eval_indices <;> (try ring) <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t338 =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t338
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 3 layout hlay htf (b := (cid.z : ℤ)) (row := 80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid
    obtain ⟨htc, hit_lt⟩ := read_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    have h161 : 161 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have h187n : HoldsIn (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (SymTerm.app1 (Fn1.pnot) t203) := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).2
      have hp0m : EvalMod 32 (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have h187 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ t203 = some (if paramInt L 0 .w32 < 161 then 1 else 0) := by
        simpa [t203, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 _ M₀ (z := 161) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite h187
      rw [holdsIn_ite_iff hv] at h187n; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h161 hit
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdO
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box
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
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 10, indices := [t25, t333, t26, t278] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), 80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80, (cid.y : ℤ), 64 + (box : ℤ) % 64] := by structural_eval_indices <;> (try ring) <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t339 =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t339
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 3 layout hlay htf (b := (cid.z : ℤ)) (row := 80 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := 64 + (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid
    obtain ⟨htc, hit_lt⟩ := read_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    have h161 : 161 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have h187n : HoldsIn (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (SymTerm.app1 (Fn1.pnot) t203) := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).2
      have hp0m : EvalMod 32 (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have h187 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ t203 = some (if paramInt L 0 .w32 < 161 then 1 else 0) := by
        simpa [t203, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 _ M₀ (z := 161) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite h187
      rw [holdsIn_ite_iff hv] at h187n; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h161 hit
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmQ
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box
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
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 0, indices := [t25, t344, t26, t261] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), 160 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80, (cid.y : ℤ), (box : ℤ) % 64] := by structural_eval_indices <;> (try ring) <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t343 =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (160 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t343
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (160 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 0 layout hlay htf (b := (cid.z : ℤ)) (row := 160 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  exact False.elim (List.not_mem_nil hr)

theorem reads_land_3 :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.IterCutValSatisfies L M₀ cuts →
      ∀ r ∈ summary.reads.drop 26,
        summary.BoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts r := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts r hr
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have hcx : (cid : Dim3) → ∀ t, InGrid L summary.ntid cid t → (cid.x : ℤ) < sz.NN := by
    intro cid t hg; have := hg.1; rw [C.hgx] at this; omega
  have hcy : (cid : Dim3) → ∀ t, InGrid L summary.ntid cid t → (cid.y : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by
    intro cid t hg; have := hg.2.1; rw [C.hgy] at this; exact_mod_cast this
  have hcz : (cid : Dim3) → ∀ t, InGrid L summary.ntid cid t → (cid.z : ℤ) < sz.B := by
    intro cid t hg; have := hg.2.2.1; rw [C.hgz] at this; omega
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hsk_le := C.hseqk_le; have hNN := C.hNN_eq; have hD_le := C.hD_le; have hDv_le := C.hDv_le
  dsimp only [summary, List.take, List.drop] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid
    obtain ⟨htc, hit_lt⟩ := read_loop_trips C (cuts := cuts) (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    have h161 : 161 ≤ paramInt L 0 .w32 := by
      have hp0 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
        simp [evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
      have h187n : HoldsIn (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (SymTerm.app1 (Fn1.pnot) t203) := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).2
      have hp0m : EvalMod 32 (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
        unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have h187 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box) M₀ t203 = some (if paramInt L 0 .w32 < 161 then 1 else 0) := by
        simpa [t203, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 _ M₀ (z := 161) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hv := evalInt_pnot_ite h187
      rw [holdsIn_ite_iff hv] at h187n; omega
    obtain ⟨hit_half, h2it⟩ := hit_lt iter h161 hit
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmQ
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 }) iter (some 5120) box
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
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 0, indices := [t25, t344, t26, t278] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), 160 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80, (cid.y : ℤ), 64 + (box : ℤ) % 64] := by structural_eval_indices <;> (try ring) <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t345 =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (160 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t345
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (160 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 0 layout hlay htf (b := (cid.z : ℤ)) (row := 160 + 160 * (iter : ℤ) + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := 64 + (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid; refine ⟨trivial, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdO
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t none iter (some 5120) box
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    obtain ⟨ht35, h81_all, _, _, _⟩ := read_tail_terms C hp0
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
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    dsimp only at hgd ⊢
    obtain ⟨h81, hNM_even⟩ := tail_read_t212_guards C hp0 (holdsIn_pbin_and_elim hgd).1
    obtain ⟨ht194, ht216, ht214⟩ := h81_all h81
    have ht214' : evalInt env M₀ t230 = some (((sz.NM : ℤ) - 2) * 80) := by rw [ht214]; congr 1; split_ifs <;> omega
    have ht216' : evalInt env M₀ t232 = some (((sz.NM : ℤ) - 2) / 2) := by rw [ht216]; congr 1; split_ifs <;> omega
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 10, indices := [t25, t350, t26, t261] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), ((sz.NM : ℤ) - 2) * 80 + (box : ℤ) / 64 % 80, (cid.y : ℤ), (box : ℤ) % 64] := by structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t349 =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 2) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t349
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 2) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 3 layout hlay htf (b := (cid.z : ℤ)) (row := ((sz.NM : ℤ) - 2) * 80 + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid; refine ⟨trivial, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdO
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t none iter (some 5120) box
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    obtain ⟨ht35, h81_all, _, _, _⟩ := read_tail_terms C hp0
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
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    dsimp only at hgd ⊢
    obtain ⟨h81, hNM_even⟩ := tail_read_t212_guards C hp0 (holdsIn_pbin_and_elim hgd).1
    obtain ⟨ht194, ht216, ht214⟩ := h81_all h81
    have ht214' : evalInt env M₀ t230 = some (((sz.NM : ℤ) - 2) * 80) := by rw [ht214]; congr 1; split_ifs <;> omega
    have ht216' : evalInt env M₀ t232 = some (((sz.NM : ℤ) - 2) / 2) := by rw [ht216]; congr 1; split_ifs <;> omega
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 10, indices := [t25, t350, t26, t278] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), ((sz.NM : ℤ) - 2) * 80 + (box : ℤ) / 64 % 80, (cid.y : ℤ), 64 + (box : ℤ) % 64] := by structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t351 =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 2) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t351
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 2) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 3 layout hlay htf (b := (cid.z : ℤ)) (row := ((sz.NM : ℤ) - 2) * 80 + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := 64 + (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid; refine ⟨trivial, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmQ
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t none iter (some 5120) box
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    obtain ⟨ht35, h81_all, _, _, _⟩ := read_tail_terms C hp0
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
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    dsimp only at hgd ⊢
    obtain ⟨h81, hNM_even⟩ := tail_read_t212_guards C hp0 (holdsIn_pbin_and_elim hgd).1
    obtain ⟨ht194, ht216, ht214⟩ := h81_all h81
    have ht214' : evalInt env M₀ t230 = some (((sz.NM : ℤ) - 2) * 80) := by rw [ht214]; congr 1; split_ifs <;> omega
    have ht216' : evalInt env M₀ t232 = some (((sz.NM : ℤ) - 2) / 2) := by rw [ht216]; congr 1; split_ifs <;> omega
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 0, indices := [t25, t356, t26, t261] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), ((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80, (cid.y : ℤ), (box : ℤ) % 64] := by structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t355 =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t355
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 0 layout hlay htf (b := (cid.z : ℤ)) (row := ((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid; refine ⟨trivial, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmQ
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t none iter (some 5120) box
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    obtain ⟨ht35, h81_all, _, _, _⟩ := read_tail_terms C hp0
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
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    dsimp only at hgd ⊢
    obtain ⟨h81, hNM_even⟩ := tail_read_t212_guards C hp0 (holdsIn_pbin_and_elim hgd).1
    obtain ⟨ht194, ht216, ht214⟩ := h81_all h81
    have ht214' : evalInt env M₀ t230 = some (((sz.NM : ℤ) - 2) * 80) := by rw [ht214]; congr 1; split_ifs <;> omega
    have ht216' : evalInt env M₀ t232 = some (((sz.NM : ℤ) - 2) / 2) := by rw [ht216]; congr 1; split_ifs <;> omega
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 0, indices := [t25, t356, t26, t278] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), ((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80, (cid.y : ℤ), 64 + (box : ℤ) % 64] := by structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t357 =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t357
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 0 layout hlay htf (b := (cid.z : ℤ)) (row := ((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := 64 + (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid; refine ⟨trivial, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdO
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t none iter (some 5120) box
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    obtain ⟨ht35, h81_all, ht222, ht326, _⟩ := read_tail_terms C hp0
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
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 10, indices := [t25, t363, t26, t261] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), ((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80, (cid.y : ℤ), (box : ℤ) % 64] := by structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t361 =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t361
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 3 layout hlay htf (b := (cid.z : ℤ)) (row := ((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · intro cid t hgrid; refine ⟨trivial, ?_⟩
    have hcy' := hcy cid t hgrid; have hcz' := hcz cid t hgrid
    have hcy16 : (cid.y : ℤ) < 2 ^ 16 := by have := hL.2.2.2.1; have := hgrid.2.1; omega
    have hcz16 : (cid.z : ℤ) < 2 ^ 16 := by have := hL.2.2.2.2.1; have := hgrid.2.2.1; omega
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 5120 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmdO
    dsimp only [ReadEventSummary.guard, ReadEventSummary.loop, ReadEventSummary.boxElems] at hgd
    set env := cutIterBoxEnv cuts L cid t none iter (some 5120) box
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    obtain ⟨ht35, h81_all, ht222, ht326, _⟩ := read_tail_terms C hp0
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
    have hsq_le : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) ≤ 1048576 := by rw [C.hseqq_eq ⟨0, C.hB_pos⟩]; exact h0_le
    structural_eval_guard hgd
    clean_dag_guards
    have hidx : ({ view := 10, indices := [t25, t363, t26, t278] } : ViewElem).indicesAt env M₀ =
        some [(cid.z : ℤ), ((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80, (cid.y : ℤ), 64 + (box : ℤ) % 64] := by structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ t364 =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
          (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t364
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) * ((s0 : ℤ) / 2 * 2) +
            (cid.y : ℤ) * ((s1 : ℤ) / 2 * 2) + (cid.z : ℤ) * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target C 3 layout hlay htf (b := (cid.z : ℤ)) (row := ((sz.NM : ℤ) - 1) * 80 + (box : ℤ) / 64 % 80) (h := (cid.y : ℤ)) (d := 64 + (box : ℤ) % 64) ⟨by omega, hcz'⟩ ⟨by omega, by dsimp only; omega⟩ ⟨by omega, hcy'⟩ ⟨by omega, by dsimp only; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  exact False.elim (List.not_mem_nil hr)


end StructuralProofs

end FA_3.FlashAttnBwdSm90.«0b2555204f».Structural
