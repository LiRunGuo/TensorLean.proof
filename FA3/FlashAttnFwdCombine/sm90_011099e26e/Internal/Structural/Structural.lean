import FA3.FlashAttnFwdCombine.sm90_011099e26e.Internal.Structural.Summary
import FA3.FlashAttnFwdCombine.GroupB

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero SMT, zero `sorryAx`,
zero `native_decide`) Structural proof for `FlashAttnFwdCombine`
(`011099e26e`, `kBlockM=16`, `kBlockK=64`, `kLogMaxSplits=8`, `Varlen=0`, `Element=float`, `sm90`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open FA_3.FlashAttnFwdCombine.Common FA_3.FlashAttnFwdCombine.GroupA FA_3.FlashAttnFwdCombine.GroupB
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi8ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«011099e26e».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private def cfg : NonVarlenCfg params binding where
  pName := "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi8ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0"
  kBlockM := 16
  kBlockK := 64
  kMaxSplits := 256
  oFmt := .fp32
  hkBlockM := by decide
  hkBlockK := by decide
  hparams := rfl
  hVarlen := rfl
  hBM := rfl
  hBK := rfl
  hMaxSplits := rfl
  hElemsLoad := rfl
  hMaxThr := rfl
  hGridX := rfl
  hGridY := rfl
  hGridZ := rfl
  hBlkX := rfl
  hBlkY := rfl
  hBlkZ := rfl
  hp_b := rfl
  hp_ptrOP := rfl
  hp_sOP1 := rfl
  hp_stOP0 := rfl
  hp_stOP1 := rfl
  hp_stOP2 := rfl
  hp_stOP3 := rfl
  hp_stOP4 := rfl
  hp_ptrLP := rfl
  hp_sLP0 := rfl
  hp_sLP1 := rfl
  hp_sLP2 := rfl
  hp_stLP0 := rfl
  hp_stLP1 := rfl
  hp_stLP2 := rfl
  hp_stLP3 := rfl
  hp_ptrO := rfl
  hp_stO0 := rfl
  hp_stO1 := rfl
  hp_stO2 := rfl
  hp_stO3 := rfl
  hp_ptrLSE := rfl
  hp_stLSE0 := rfl
  hp_stLSE1 := rfl
  hp_stLSE2 := rfl
  hp_fdDiv := rfl
  hp_fdMul := rfl
  hp_fdShr := rfl
  hp_cu := rfl
  hp_seqused := rfl
  hp_nsPtr := rfl
  hp_vbPtr := rfl
  hp_sem := rfl
  hp_nsPtr_none := fun k => by
    rw [expr_get_var_toString, String.append_assoc]
    exact list_lookup_append_none "params.num_splits_dynamic_ptr[" _ _ (by decide)
  hp_vbPtr_none := fun k => by
    rw [expr_get_var_toString, String.append_assoc]
    exact list_lookup_append_none "params.varlen_batch_idx_ptr[" _ _ (by decide)

def SafeNonVarlen (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (rv : RunVal 𝕜) : Prop :=
  SafeNonVarlenRV 16 params binding L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits rv

private theorem summary_reqParams :
    ∀ p ∈ reqParamsNV, p ∈ summary.params ∧ summary.isIntParam p.1 p.2 = true := by decide

private theorem launch_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀) :
    PreFactsNV 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits :=
  launch_pre_facts_nv cfg hL hM summary_reqParams hpre

private theorem hc : GbCutFacts summary where
  hntid := rfl
  hcf2 := List.getElem_mem (l := summary.cutFacts) (n := 2) (by decide)
  hcf4 := List.getElem_mem (l := summary.cutFacts) (n := 4) (by decide)
  hcf7 := List.getElem_mem (l := summary.cutFacts) (n := 7) (by decide)
  hcf10 := List.getElem_mem (l := summary.cutFacts) (n := 10) (by decide)
  hcf11 := List.getElem_mem (l := summary.cutFacts) (n := 11) (by decide)
  hcf12 := List.getElem_mem (l := summary.cutFacts) (n := 12) (by decide)

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda rfl ?_ hL
  let p0 : Param := params[0]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  intro p hp; change p ∈ summary.params at hp; dsimp only [summary] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"params.b", _, 0, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.varlen_batch_idx_ptr", _, 224, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_LSE_partial[2]", _, 88, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_LSE_partial[0]", _, 80, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.num_splits_dynamic_ptr", _, 216, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_LSE_partial[1]", _, 84, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_LSE_partial", _, 72, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE_partial[2]", _, 104, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_divmod.divisor", _, 176, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE_partial[3]", _, 112, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE_partial[1]", _, 96, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_O_partial[1]", _, 20, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_O_partial", _, 8, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O_partial[4]", _, 64, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O_partial[3]", _, 56, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O_partial[0]", _, 40, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O_partial[2]", _, 48, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_LSE", _, 152, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE[1]", _, 160, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE[2]", _, 168, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_O", _, 120, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O[0]", _, 128, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O[2]", _, 136, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O[3]", _, 144, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_divmod.multiplier", _, 180, .int .w32 false, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_divmod.shift_right", _, 184, .int .w32 false, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms :=
  view_forms_combine (fun sz : Sizes => sz.B) (fun sz => sz.H) (fun sz => sz.Dv)
    (fun sz => sz.seqlen_q) (fun sz => sz.numSplits) _

theorem writes_land :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ w ∈ summary.writes, summary.WriteEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv w := by
  intro L M₀ sz s_st i_in rv hL hM _ hpre hcuts w hw
  let F := launch_pre_facts hL hM hpre
  change w ∈ summary.writes at hw; dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact gb_lse_write_lands cfg rfl rfl rfl hc F hcuts rfl rfl rfl rfl rfl rfl
  · exact gb_o_write_lands_k cfg rfl rfl rfl hc F hcuts 0 1 2 (by decide) (by decide) (Or.inr ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl rfl rfl
  · exact gb_o_write_lands_k cfg rfl rfl rfl hc F hcuts 1 1 2 (by decide) (by decide) (Or.inr ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl rfl rfl
  · exact gb_o_write_lands_k cfg rfl rfl rfl hc F hcuts 2 1 2 (by decide) (by decide) (Or.inr ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl rfl rfl
  · exact gb_o_write_lands_k cfg rfl rfl rfl hc F hcuts 3 1 2 (by decide) (by decide) (Or.inr ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl rfl rfl

theorem read_events_land :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ r ∈ summary.reads, summary.ReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv r := by
  intro L M₀ sz s_st i_in rv hL hM _ hpre hcuts r hr
  let F := launch_pre_facts hL hM hpre
  change r ∈ summary.reads at hr; dsimp only [summary] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 0 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 16 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 32 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 48 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 64 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 80 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 96 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 112 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 128 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 144 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 160 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 176 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 192 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 208 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 224 (by decide) rfl rfl rfl rfl rfl
  · exact gb_lse_read_lands_k cfg rfl rfl rfl hc F hcuts 240 (by decide) rfl rfl rfl rfl rfl
  · exact gb_oaccum_unroll_lands cfg rfl rfl rfl hc F hcuts 0 (by decide) rfl rfl rfl rfl rfl
  · exact gb_oaccum_unroll_lands cfg rfl rfl rfl hc F hcuts 1 (by decide) rfl rfl rfl rfl rfl
  · exact gb_oaccum_unroll_lands cfg rfl rfl rfl hc F hcuts 2 (by decide) rfl rfl rfl rfl rfl
  · exact gb_oaccum_main_loop_lands cfg rfl rfl rfl hc F hcuts 0 (by decide) rfl rfl rfl rfl rfl
  · exact gb_oaccum_main_loop_lands cfg rfl rfl rfl hc F hcuts 1 (by decide) rfl rfl rfl rfl rfl
  · exact gb_oaccum_main_loop_lands cfg rfl rfl rfl hc F hcuts 2 (by decide) rfl rfl rfl rfl rfl
  · exact gb_oaccum_main_loop_lands cfg rfl rfl rfl hc F hcuts 3 (by decide) rfl rfl rfl rfl rfl
  · exact gb_oaccum_rem_loop_lands cfg rfl rfl rfl hc F hcuts rfl rfl rfl rfl rfl

theorem cuts_hold_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
      SafeNonVarlen L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro L M₀ sz s_st i_in rv hSafe hL hM _ hpre hcuts cl hcl
  let F := launch_pre_facts hL hM hpre
  change cl ∈ summary.cutLines at hcl; dsimp only [summary] at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gb_cuts_hold_site28 hc F rfl rfl rfl rfl rfl
  · exact gb_cuts_hold_site46 hc F rfl rfl rfl rfl rfl
  · intro _ _ _ _ _ _ _; exact ⟨fun h => by simp [isValueCutCall, t109] at h, fun _ h => by simp at h⟩
  · intro _ _ _ _ _ _ _; exact ⟨fun h => by simp [isValueCutCall, t112] at h, fun _ h => by simp at h⟩
  · intro _ _ _ _ _ _ _; exact ⟨fun h => by simp [isValueCutCall, t49] at h, fun _ h => by simp at h⟩
  · intro _ _ _ _ _ _ _; exact ⟨fun h => by simp [isValueCutCall, t58] at h, fun _ h => by simp at h⟩
  · exact gb_cuts_hold_site500 (raw500 := t19403) (tMod16 := t17) cfg rfl rfl rfl hc F hSafe hcuts rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ ctx => by have := ctx.ht_lt; slse16_eval_mvi ctx)
  · exact gb_cuts_hold_site638 (cl500 := summary.cutLines[6]'(by decide)) (raw500 := t19403) hc F hSafe hcuts
      (List.getElem_mem _) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · intro _ _ _ _ _ _ _; exact ⟨fun h => by simp [isValueCutCall, t49] at h, fun _ h => by simp at h⟩
  · intro _ _ _ _ _ _ _; exact ⟨fun h => by simp [isValueCutCall, t58] at h, fun _ h => by simp at h⟩
  · exact gb_cuts_hold_site675 hc F hcuts rfl rfl rfl rfl rfl rfl
  · exact gb_cuts_hold_site676 hc F hcuts rfl rfl rfl rfl rfl rfl
  · exact gb_cuts_hold_site687 (cl638 := summary.cutLines[7]'(by decide)) hc F hSafe hcuts
      (List.getElem_mem _) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem noPadding_writes :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
      SafeNonVarlen L M₀ sz rv → summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter →
      HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s_st i_in rv _ hL hM _ hpre hcuts layout hlay o ho cid t iter hg hit hgd idx hidx
  dsimp only [MemSpec.of, memSpec] at layout hlay o ho
  let F := launch_pre_facts hL hM hpre
  change w ∈ summary.writes at hw; dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact gb_noPadding_lse cfg rfl rfl rfl hc F hcuts hlay ho rfl rfl rfl rfl hg hit hgd hidx
  · exact gb_noPadding_o cfg rfl rfl rfl hc F hcuts 0 (by decide) (oW := .w32) rfl hlay ho rfl (by decide) rfl rfl hg hit hgd hidx
  · exact gb_noPadding_o cfg rfl rfl rfl hc F hcuts 1 (by decide) (oW := .w32) rfl hlay ho rfl (by decide) rfl rfl hg hit hgd hidx
  · exact gb_noPadding_o cfg rfl rfl rfl hc F hcuts 2 (by decide) (oW := .w32) rfl hlay ho rfl (by decide) rfl rfl hg hit hgd hidx
  · exact gb_noPadding_o cfg rfl rfl rfl hc F hcuts 3 (by decide) (oW := .w32) rfl hlay ho rfl (by decide) rfl rfl hg hit hgd hidx

theorem output_places :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
      SafeNonVarlen L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv → summary.WritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv →
      CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ → summary.PreservesUnwrittenRV L M₀ M₁ rv →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
        ∀ idx : view.shape.Index,
          eval binding params L M₁ (view.var[idx] + f_layout[idx]) =
            eval binding params L M₀ (view.var[idx] + f_layout[idx]) :=
  summary.outputPlacesRV_of_noPadding (memSpec (𝕜 := 𝕜)) noPadding_writes

theorem one_writer :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
      SafeNonVarlen L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv → summary.WritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv →
      ∀ w₁ ∈ summary.writes, summary.OneWriterWithRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv w₁ := by
  refine summary.oneWriterRV_of_aligned_noPadding (memSpec (𝕜 := 𝕜)) (fun _ => ⟨_, rfl⟩) noPadding_writes ?_
  intro w₁ hw₁ w₂ hw₂ hv
  change w₁ ∈ summary.writes at hw₁; change w₂ ∈ summary.writes at hw₂
  dsimp only [summary] at hw₁ hw₂; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
  rcases hw₁ with rfl | rfl | rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl | rfl | rfl <;>
    simp_all only [reduceCtorEq, Nat.one_ne_zero, Nat.zero_ne_one] <;>
    refine ⟨trivial, trivial, fun L M₀ sz s_st i_in rv _ _ _ _ _ _ cid t iter idx _ _ _ hidx => ⟨?_, one_dvd _⟩⟩ <;>
    · simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop] at hidx
      cases hidx_eq : idx with
      | nil => subst hidx_eq; simp [Option.bind_eq_some_iff] at hidx
      | cons _ _ => exact List.cons_ne_nil _ _

theorem elements_written_of_multi_split :
    ∀ k : Nat, summary.isAtomicAccumView k = false →
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
        (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
        (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
        SafeNonVarlen L M₀ sz rv →
        summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
        summary.CutValSatisfiesRV L M₀ rv →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
          ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = k ∧ ∃ cid t iter,
            w.writerAtRV L M₀ rv idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
            LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
            HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
            runPos idx.toInts w.span < w.span ∧
            (w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀).map
              (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro k _ L M₀ sz s_st i_in rv hSafe hL hM _ hpre hcuts layout hlay view hview idx
  let F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  match k with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hview; cases hview
    rcases idx with ⟨b, i_f, h_f, d_f, ⟨⟩⟩
    have h4 : (d_f : ℕ) % 4 = 0 ∨ (d_f : ℕ) % 4 = 1 ∨ (d_f : ℕ) % 4 = 2 ∨ (d_f : ℕ) % 4 = 3 := by omega
    rcases h4 with h0 | h1 | h2 | h3
    · exact gb_elements_written_o_k (wk := summary.writes[1]'(by decide)) hc F hSafe hcuts 0 1 (by decide)
        b i_f h_f d_f (by omega) (List.getElem_mem _) rfl rfl rfl rfl
        (gb_writerAtRV_o_fp32_k F b i_f h_f d_f 0 h0 rfl rfl rfl rfl rfl)
    · exact gb_elements_written_o_k (wk := summary.writes[2]'(by decide)) hc F hSafe hcuts 1 1 (by decide)
        b i_f h_f d_f (by omega) (List.getElem_mem _) rfl rfl rfl rfl
        (gb_writerAtRV_o_fp32_k F b i_f h_f d_f 1 h1 rfl rfl rfl rfl rfl)
    · exact gb_elements_written_o_k (wk := summary.writes[3]'(by decide)) hc F hSafe hcuts 2 1 (by decide)
        b i_f h_f d_f (by omega) (List.getElem_mem _) rfl rfl rfl rfl
        (gb_writerAtRV_o_fp32_k F b i_f h_f d_f 2 h2 rfl rfl rfl rfl rfl)
    · exact gb_elements_written_o_k (wk := summary.writes[4]'(by decide)) hc F hSafe hcuts 3 1 (by decide)
        b i_f h_f d_f (by omega) (List.getElem_mem _) rfl rfl rfl rfl
        (gb_writerAtRV_o_fp32_k F b i_f h_f d_f 3 h3 rfl rfl rfl rfl rfl)
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hview; cases hview
    rcases idx with ⟨b, h_f, i_f, ⟨⟩⟩
    exact gb_elements_written_lse (w0 := summary.writes[0]'(by decide)) hc F hSafe hcuts
      (List.getElem_mem _) rfl rfl rfl rfl rfl rfl rfl rfl b h_f i_f
  | _ + 2 => simp only [List.getElem?_cons_succ, List.getElem?_nil] at hview; cases hview

theorem all_structural_under_safe :
    summary.RunValAllStructuralUnder (memSpec (𝕜 := 𝕜)) (SafeNonVarlen (𝕜 := 𝕜)) where
  view_forms := view_forms
  output_places := output_places
  cuts_hold := cuts_hold_under_safe
  writes_land := fun L M₀ sz s i rv _ => writes_land L M₀ sz s i rv
  read_events_land := fun L M₀ sz s i rv _ => read_events_land L M₀ sz s i rv
  one_writer := one_writer
  elements_written := elements_written_of_multi_split

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms writes_land
#print axioms read_events_land
#print axioms cuts_hold_under_safe
#print axioms output_places
#print axioms one_writer
#print axioms elements_written_of_multi_split
#print axioms all_structural_under_safe

end FA_3.FlashAttnFwdCombine.«011099e26e».Structural
