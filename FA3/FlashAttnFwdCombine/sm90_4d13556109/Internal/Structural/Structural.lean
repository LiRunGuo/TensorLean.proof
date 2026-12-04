import FA3.FlashAttnFwdCombine.sm90_4d13556109.Internal.Structural.Summary
import FA3.FlashAttnFwdCombine.GroupA

/-! Standalone, release-clean (`ProofCore`-only) Structural proof for `FlashAttnFwdCombine`
(`4d13556109`, `kBlockM=16`, `kBlockK=64`, `kLogMaxSplits=7`, `Varlen=0`, `Element=float`, `sm90`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay PtxSem.Symbolic.Reconstruct.StructuralTactic
open FA_3.FlashAttnFwdCombine.Common FA_3.FlashAttnFwdCombine.NonVarlen FA_3.FlashAttnFwdCombine.NonVarlenDriver FA_3.FlashAttnFwdCombine.GroupA
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi7ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«4d13556109».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private def cfg : NonVarlenCfg params binding where
  pName := "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi7ELi256ELi1ELb0ELb0EffNS_4arch4Sm90EEEEEvNT_6ParamsE_param_0"
  kBlockM := 16
  kBlockK := 64
  kMaxSplits := 128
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
    ∀ p ∈ reqParamsNV, p ∈ summary.params ∧ summary.isIntParam p.1 p.2 = true := by
  decide

private theorem launch_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀) :
    PreFactsNV 16 64 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits :=
  launch_pre_facts_nv cfg hL hM summary_reqParams hpre

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L :=
  launch_fits_of_cuda_nv cfg rfl (by decide) hL

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms :=
  view_forms_combine (fun sz : Sizes => sz.B) (fun sz => sz.H) (fun sz => sz.Dv)
    (fun sz => sz.seqlen_q) (fun sz => sz.numSplits) _

private theorem hcf0_mem : ga_cf0 487 ∈ summary.cutFacts := List.getElem_mem (l := summary.cutFacts) (n := 0) (by decide)
private theorem hcf1_mem : ga_cf1 16 128 487 ∈ summary.cutFacts := List.getElem_mem (l := summary.cutFacts) (n := 1) (by decide)
private theorem hcf2_mem : ga_cf2 348 ∈ summary.cutFacts := List.getElem_mem (l := summary.cutFacts) (n := 2) (by decide)
private theorem hcf3_mem : ga_cf3 16 128 348 ∈ summary.cutFacts := List.getElem_mem (l := summary.cutFacts) (n := 3) (by decide)
private theorem hcf4_mem : ga_cf4 438 ∈ summary.cutFacts := List.getElem_mem (l := summary.cutFacts) (n := 4) (by decide)
private theorem hcf5_mem : ga_cf5 16 128 438 ∈ summary.cutFacts := List.getElem_mem (l := summary.cutFacts) (n := 5) (by decide)

theorem writes_land :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
      (rv : RunVal 𝕜),
      SafeNonVarlen L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ w ∈ summary.writes, summary.WriteEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv w := by
  intro L M₀ sz s_st i_in rv _ hL hM _ hpre _ w hw
  let F := launch_pre_facts hL hM hpre
  change w ∈ summary.writes at hw; dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact ga_lse_write_lands (div1Selp := false) cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F rfl rfl rfl rfl rfl
      (fun cid t b h_f i_f _ _ hbmem hh hi => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_lse_h64 cfg.kBlockM false = t21 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        dsimp only; eval_addr64_rv)
  · exact ga_o_write_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 0 1 4 (by decide) (by decide)
      (Or.inr ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl rfl
      (fun cid t b h_f i_f _ _ hbmem hh hi hc4 hcb => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_t37 cfg.kBlockM = t37 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)
  · exact ga_o_write_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 1 1 4 (by decide) (by decide)
      (Or.inr ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl rfl
      (fun cid t b h_f i_f _ _ hbmem hh hi hc4 hcb => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_t37 cfg.kBlockM = t37 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)
  · exact ga_o_write_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 2 1 4 (by decide) (by decide)
      (Or.inr ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl rfl
      (fun cid t b h_f i_f _ _ hbmem hh hi hc4 hcb => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_t37 cfg.kBlockM = t37 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)
  · exact ga_o_write_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 3 1 4 (by decide) (by decide)
      (Or.inr ⟨rfl, rfl, rfl⟩) rfl rfl rfl rfl rfl
      (fun cid t b h_f i_f _ _ hbmem hh hi hc4 hcb => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_t37 cfg.kBlockM = t37 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)

private theorem noPadding_writes :
    ∀ w ∈ summary.writes,
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
        (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
        (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
        (rv : RunVal 𝕜),
        SafeNonVarlen L M₀ sz rv →
        summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
        summary.CutValSatisfiesRV L M₀ rv →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
          ∀ view, layout.outputs[w.elem.view]? = some view →
            ∀ cid t iter, InGrid L summary.ntid cid t →
              LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter →
                HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard →
                  ∀ idx, w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx →
                    ∃ k < w.span, view.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s_st i_in rv _ hL hM _ hpre _ layout hlay view hview cid t iter hg hit hgd idx hidx
  let F := launch_pre_facts hL hM hpre
  change w ∈ summary.writes at hw; dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact ga_noPadding_lse (div1Selp := false) cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F rfl rfl rfl rfl hlay hview hg hit hgd hidx
  · exact ga_noPadding_o cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F rfl 0 1 (by decide) (by decide) rfl rfl rfl rfl hlay hview hg hit hgd hidx
  · exact ga_noPadding_o cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F rfl 1 1 (by decide) (by decide) rfl rfl rfl rfl hlay hview hg hit hgd hidx
  · exact ga_noPadding_o cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F rfl 2 1 (by decide) (by decide) rfl rfl rfl rfl hlay hview hg hit hgd hidx
  · exact ga_noPadding_o cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F rfl 3 1 (by decide) (by decide) rfl rfl rfl rfl hlay hview hg hit hgd hidx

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
  dsimp only [summary] at hw₁ hw₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
  rcases hw₁ with rfl | rfl | rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl | rfl | rfl <;>
    simp_all only [reduceCtorEq, Nat.one_ne_zero, Nat.zero_ne_one]
  all_goals
    refine ⟨trivial, trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ idx _ _ _ hidx => ⟨?_, one_dvd _⟩⟩
    cases hidx_eq : idx with
    | nil => subst hidx_eq; simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, Option.bind_eq_some_iff] at hidx
    | cons _ _ => exact List.cons_ne_nil _ _

theorem read_events_land :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
      (rv : RunVal 𝕜),
      SafeNonVarlen L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ r ∈ summary.reads, summary.ReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv r := by
  intro L M₀ sz s_st i_in rv _ hL hM _ hpre hcuts r hr
  let F := launch_pre_facts hL hM hpre
  change r ∈ summary.reads at hr; dsimp only [summary] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [StructuralSummary.ReadEventLandsRV]
  · simp [StructuralSummary.ReadEventLandsRV]
  · exact ga_lse_read_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 0 (by decide) rfl rfl rfl rfl
      (fun cid t b s_f h_f i_f _ _ hbmem hsp hh hi => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_lse_read_split32 cfg.kBlockM 0 = t16 from rfl] at hsp
        rw [show SymTerm.app2 (.zbin .ediv .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t65 from rfl] at hh
        rw [show SymTerm.app2 (.zbin .emod .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t67 from rfl] at hi
        dsimp only; eval_addr64_rv)
  · exact ga_lse_read_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 1 (by decide) rfl rfl rfl rfl
      (fun cid t b s_f h_f i_f _ _ hbmem hsp hh hi => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_lse_read_split32 cfg.kBlockM 1 = t74 from rfl] at hsp
        rw [show SymTerm.app2 (.zbin .ediv .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t65 from rfl] at hh
        rw [show SymTerm.app2 (.zbin .emod .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t67 from rfl] at hi
        dsimp only; eval_addr64_rv)
  · exact ga_lse_read_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 2 (by decide) rfl rfl rfl rfl
      (fun cid t b s_f h_f i_f _ _ hbmem hsp hh hi => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_lse_read_split32 cfg.kBlockM 2 = t75 from rfl] at hsp
        rw [show SymTerm.app2 (.zbin .ediv .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t65 from rfl] at hh
        rw [show SymTerm.app2 (.zbin .emod .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t67 from rfl] at hi
        dsimp only; eval_addr64_rv)
  · exact ga_lse_read_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 3 (by decide) rfl rfl rfl rfl
      (fun cid t b s_f h_f i_f _ _ hbmem hsp hh hi => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_lse_read_split32 cfg.kBlockM 3 = t76 from rfl] at hsp
        rw [show SymTerm.app2 (.zbin .ediv .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t65 from rfl] at hh
        rw [show SymTerm.app2 (.zbin .emod .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t67 from rfl] at hi
        dsimp only; eval_addr64_rv)
  · exact ga_lse_read_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 4 (by decide) rfl rfl rfl rfl
      (fun cid t b s_f h_f i_f _ _ hbmem hsp hh hi => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_lse_read_split32 cfg.kBlockM 4 = t77 from rfl] at hsp
        rw [show SymTerm.app2 (.zbin .ediv .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t65 from rfl] at hh
        rw [show SymTerm.app2 (.zbin .emod .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t67 from rfl] at hi
        dsimp only; eval_addr64_rv)
  · exact ga_lse_read_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 5 (by decide) rfl rfl rfl rfl
      (fun cid t b s_f h_f i_f _ _ hbmem hsp hh hi => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_lse_read_split32 cfg.kBlockM 5 = t78 from rfl] at hsp
        rw [show SymTerm.app2 (.zbin .ediv .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t65 from rfl] at hh
        rw [show SymTerm.app2 (.zbin .emod .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t67 from rfl] at hi
        dsimp only; eval_addr64_rv)
  · exact ga_lse_read_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 6 (by decide) rfl rfl rfl rfl
      (fun cid t b s_f h_f i_f _ _ hbmem hsp hh hi => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_lse_read_split32 cfg.kBlockM 6 = t79 from rfl] at hsp
        rw [show SymTerm.app2 (.zbin .ediv .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t65 from rfl] at hh
        rw [show SymTerm.app2 (.zbin .emod .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t67 from rfl] at hi
        dsimp only; eval_addr64_rv)
  · exact ga_lse_read_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 7 (by decide) rfl rfl rfl rfl
      (fun cid t b s_f h_f i_f _ _ hbmem hsp hh hi => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_lse_read_split32 cfg.kBlockM 7 = t80 from rfl] at hsp
        rw [show SymTerm.app2 (.zbin .ediv .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t65 from rfl] at hh
        rw [show SymTerm.app2 (.zbin .emod .int) (signedTerm (ga_lse_read_rowShift cfg.kBlockM)) ga_seq64 = t67 from rfl] at hi
        dsimp only; eval_addr64_rv)
  · exact ga_oaccum_unroll_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 0 (by decide) rfl rfl rfl rfl
      (fun cid t b h_f i_f _ _ hbmem hh hi hc4 hcb => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t21 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)
  · exact ga_oaccum_unroll_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 1 (by decide) rfl rfl rfl rfl
      (fun cid t b h_f i_f _ _ hbmem hh hi hc4 hcb => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t21 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)
  · exact ga_oaccum_unroll_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F 2 (by decide) rfl rfl rfl rfl
      (fun cid t b h_f i_f _ _ hbmem hh hi hc4 hcb => by
        have hte := envAgrees_threadEnv L cid t; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t21 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)
  · exact ga_oaccum_main_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hcuts 487 511 0 (by decide) hcf0_mem hcf1_mem rfl rfl rfl rfl
      (fun cid t iter b s_f h_f i_f _ _ hbmem hsp hh hi hc4 hcb => by
        have hte := envAgrees_envAt L cid t (some (ga_main_loop 16 487 511)) iter; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_main_sp32 0 = .app2 (.ibin .add ⟨.s, .w32⟩) t87 (.const 3) from rfl] at hsp
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t21 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)
  · exact ga_oaccum_main_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hcuts 487 511 1 (by decide) hcf0_mem hcf1_mem rfl rfl rfl rfl
      (fun cid t iter b s_f h_f i_f _ _ hbmem hsp hh hi hc4 hcb => by
        have hte := envAgrees_envAt L cid t (some (ga_main_loop 16 487 511)) iter; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_main_sp32 1 = .app2 (.ibin .add ⟨.s, .w32⟩) t87 (.const 4) from rfl] at hsp
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t21 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)
  · exact ga_oaccum_main_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hcuts 487 511 2 (by decide) hcf0_mem hcf1_mem rfl rfl rfl rfl
      (fun cid t iter b s_f h_f i_f _ _ hbmem hsp hh hi hc4 hcb => by
        have hte := envAgrees_envAt L cid t (some (ga_main_loop 16 487 511)) iter; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_main_sp32 2 = .app2 (.ibin .add ⟨.s, .w32⟩) t87 (.const 5) from rfl] at hsp
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t21 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)
  · exact ga_oaccum_main_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hcuts 487 511 3 (by decide) hcf0_mem hcf1_mem rfl rfl rfl rfl
      (fun cid t iter b s_f h_f i_f _ _ hbmem hsp hh hi hc4 hcb => by
        have hte := envAgrees_envAt L cid t (some (ga_main_loop 16 487 511)) iter; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_main_sp32 3 = .app2 (.ibin .add ⟨.s, .w32⟩) t87 (.const 6) from rfl] at hsp
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t21 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)
  · exact ga_oaccum_rem_lands cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hcuts 487 687 .pm'_p4_it hcf0_mem hcf1_mem rfl rfl rfl rfl
      (fun cid t iter b s_f h_f i_f _ _ hbmem hsp hh hi hc4 hcb => by
        have hte := envAgrees_envAt L cid t (some (ga_rem_loop 16 487 687)) iter; expose_nv_params F
        rw [show ga_bMem = t24 from rfl] at hbmem
        rw [show ga_rem_t95 487 = t100 from rfl] at hsp
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t21 from rfl] at hh
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) (signedTerm (ga_rowShift cfg.kBlockM)) ga_seq64) = t26 from rfl] at hi
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_col4 cfg.kBlockM) = t43 from rfl] at hc4
        rw [show SymTerm.app1 (.cvt true .w32 true .w64 .w64) (ga_colBase cfg.kBlockK) = t44 from rfl] at hcb
        dsimp only; eval_addr64_rv)

theorem cuts_hold_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
      (rv : RunVal 𝕜),
      SafeNonVarlen L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro L M₀ sz s_st i_in rv hSafe hL hM _ hpre hcuts cl hcl
  let F := launch_pre_facts hL hM hpre
  change cl ∈ summary.cutLines at hcl; dsimp only [summary] at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cutLine_trivial_rv rfl rfl
  · exact cutLine_trivial_rv rfl rfl
  · exact cutLine_trivial_rv rfl rfl
  · exact cutLine_trivial_rv rfl rfl
  · exact ga_mvi_cut_holds cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hSafe t1917 rfl rfl rfl rfl rfl
      (fun cid t b hg _ h10 hrow_lt ht1 hrb ht8 htSeq hbmem hmodRW hdivRW hLSE => by
        have hte := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
        have haddr0 : evalIntRV rv (threadEnv L cid t) M₀ t109 = some ((swiz16 t : ℤ) * 4) := by
          rw [show ga_tidModRW cfg.kBlockM = t13 from rfl] at hmodRW
          rw [show ga_tidDivRW cfg.kBlockM = t16 from rfl] at hdivRW
          unfold t109 t108; exact evalIntRV_swiz16_addr0 hmodRW hdivRW ht_lt
        rw [show ga_t10 cfg.kBlockM = t10 from rfl] at h10
        rw [show ga_rowBase cfg.kBlockM = t15 from rfl] at hrb
        rw [show ga_t1 = t1 from rfl] at ht1
        rw [show ga_t8 = t8 from rfl] at ht8
        rw [show ga_seq64 = t19 from rfl] at htSeq
        rw [show SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 112 .w64)) ga_bMem = t66 from rfl] at hbmem
        rw [show ga_tidModRW cfg.kBlockM = t13 from rfl] at hmodRW
        let ctx : Slse16Ctx rv (threadEnv L cid t) M₀ L cid t t10 t15 t15 t1 t8 t19 t66 t13 t109
            ((cid.x : ℤ) * 16) ((sz.H : ℤ) * (sz.seqlen_q b : ℤ)) (sz.numSplits b : ℤ) (sz.seqlen_q b : ℤ) (bMemOf L M₀ b) 128 := {
          he := hte, hp72 := F.hload_72, hp96 := F.hload_96, hp104 := F.hload_104,
          hact := h10, hrb47 := hrb, hrb19 := hrb, hmx := ht1, hns := ht8, hseq := htSeq,
          hbmem := hbmem, hmod16 := hmodRW, haddr0 := haddr0, ht_lt := ht_lt,
          hrow0 := by positivity, hrow_lt := hrow_lt, hmx_lt := F.hmax_idx_lt b,
          hns0 := by positivity, hns_lt := by have := F.hns_lt b; omega,
          hseq_pos := by by_contra h0; have h1 : (sz.seqlen_q b : ℤ) = 0 := (by omega); have h2 : 0 ≤ (cid.x : ℤ) * cfg.kBlockM + ((t / ga_rowW cfg.kBlockM : ℕ) : ℤ) := (by positivity); rw [h1, mul_zero] at hrow_lt; omega,
          hmaxS0 := by norm_num, hmaxS_le := by norm_num, hLSE := hLSE }
        slse16_eval_mvi ctx)
  · exact ga_wmax_cut_holds cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hSafe hcuts 348 t1929 hcf2_mem hcf3_mem rfl rfl rfl rfl rfl
      (fun cid t b ht_lt htid hcta hlane => by
        rw [show ga_ctaKey = t82 from rfl] at hcta
        nv_eval_warp_max htid hcta hlane ht_lt 16)
  · exact cutLine_trivial_rv rfl rfl
  · exact cutLine_trivial_rv rfl rfl
  · exact ga_bcast_cut_holds cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hSafe hcuts 438 8192 rfl (by decide) t1937 hcf4_mem hcf5_mem rfl rfl rfl rfl rfl
      (fun cid t ht_lt hdiv h0 h3 h9 h10 hcta => by
        rw [show ga_tidDivRW cfg.kBlockM = t16 from rfl] at hdiv
        rw [show ga_t0 = t0 from rfl] at h0
        rw [show ga_t3 cfg.kBlockM = t3 from rfl] at h3
        rw [show ga_t9 = t9 from rfl] at h9
        rw [show ga_t10 cfg.kBlockM = t10 from rfl] at h10
        rw [show ga_ctaKey = t82 from rfl] at hcta
        exact eval_nv_bcast16_val hdiv h0 h3 h9 h10 hcta ht_lt (by decide) (by decide))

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
  intro k _ L M₀ sz s_st i_in rv hSafe hL hM _ hpre _ layout hlay view hview idx
  let F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  match k with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hview; cases hview
    rcases idx with ⟨b, i_f, h_f, d_f, ⟨⟩⟩
    have h4 : (d_f : ℕ) % 4 = 0 ∨ (d_f : ℕ) % 4 = 1 ∨ (d_f : ℕ) % 4 = 2 ∨ (d_f : ℕ) % 4 = 3 := by omega
    rcases h4 with h0 | h1 | h2 | h3
    · exact ga_elements_written_o_k (wk := summary.writes[1]'(by decide)) cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hSafe 0 1 (by decide)
        b i_f h_f d_f (by omega) (List.getElem_mem _) rfl rfl rfl rfl
        (ga_writerAtRV_o_fp32 cfg (Or.inl ⟨rfl, rfl⟩) F b i_f h_f d_f rfl rfl rfl rfl rfl)
    · exact ga_elements_written_o_k (wk := summary.writes[2]'(by decide)) cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hSafe 1 1 (by decide)
        b i_f h_f d_f (by omega) (List.getElem_mem _) rfl rfl rfl rfl
        (ga_writerAtRV_o_fp32 cfg (Or.inl ⟨rfl, rfl⟩) F b i_f h_f d_f rfl rfl rfl rfl rfl)
    · exact ga_elements_written_o_k (wk := summary.writes[3]'(by decide)) cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hSafe 2 1 (by decide)
        b i_f h_f d_f (by omega) (List.getElem_mem _) rfl rfl rfl rfl
        (ga_writerAtRV_o_fp32 cfg (Or.inl ⟨rfl, rfl⟩) F b i_f h_f d_f rfl rfl rfl rfl rfl)
    · exact ga_elements_written_o_k (wk := summary.writes[4]'(by decide)) cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hSafe 3 1 (by decide)
        b i_f h_f d_f (by omega) (List.getElem_mem _) rfl rfl rfl rfl
        (ga_writerAtRV_o_fp32 cfg (Or.inl ⟨rfl, rfl⟩) F b i_f h_f d_f rfl rfl rfl rfl rfl)
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hview; cases hview
    rcases idx with ⟨b, h_f, i_f, ⟨⟩⟩
    exact ga_elements_written_lse (w0 := summary.writes[0]'(by decide)) (div1Selp := false) cfg (Or.inl ⟨rfl, rfl⟩) (by decide) rfl F hSafe
      (List.getElem_mem _) rfl rfl rfl rfl rfl rfl rfl rfl b h_f i_f
  | _ + 2 => simp only [List.getElem?_cons_succ, List.getElem?_nil] at hview; cases hview

theorem all_structural_under_safe :
    summary.RunValAllStructuralUnder (memSpec (𝕜 := 𝕜)) (SafeNonVarlen (𝕜 := 𝕜)) where
  view_forms := view_forms
  output_places := output_places
  cuts_hold := cuts_hold_under_safe
  writes_land := writes_land
  read_events_land := read_events_land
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

end FA_3.FlashAttnFwdCombine.«4d13556109».Structural
