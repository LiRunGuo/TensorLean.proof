import FA4.FlashAttentionBackwardPostprocess.sm100_458f0253a8.Internal.DRF.Summary

/-! Standalone, `ProofCore`-only Data-Race-Freedom & DRF-SC proof instantiating
this kernel's concrete `summary` (`sync`, `sharedAccesses`, `globalWrites`) and
`PTXGraph.spokernel_ptx_drf_sc_end_to_end` across all valid launches
(zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.DRF

private theorem sync_checked : summary.sync.checkMultiGroupBarSync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_multiGroupBarSync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

private def sharedDag : SymDag := #[
  SymDagNode.var (Var.tid),
  SymDagNode.const 32,
  SymDagNode.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) 0 1,
  SymDagNode.const 0,
  SymDagNode.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) 2 3,
  SymDagNode.app1 (Fn1.pnot) 4,
  SymDagNode.const 5,
  SymDagNode.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) 0 6,
  SymDagNode.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) 7 3,
  SymDagNode.app1 (Fn1.pnot) 8,
  SymDagNode.app2 (Fn2.pbin (PBin.and)) 5 9,
  SymDagNode.const 2,
  SymDagNode.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) 7 11,
  SymDagNode.const 7,
  SymDagNode.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) 2 13,
  SymDagNode.app1 (Fn1.pnot) 14,
  SymDagNode.app2 (Fn2.pbin (PBin.and)) 15 9,
  SymDagNode.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) 2 11,
  SymDagNode.app2 (Fn2.pbin (PBin.and)) 5 8
]

private def ps0 : PairSeq := raw_pairs! "0:0"
private def ps1 : PairSeq := raw_pairs! "0:0,1:4,2:8,3:12,4:16,5:20,6:24,7:28"
private def ps2 : PairSeq := raw_pairs! "32:4,64:8,96:12,128:16,160:20,192:24,224:28"

private def sharedSiteMetas : Array (Option DagSiteMeta) :=
  #[
  some { gIdx := 10, aIdx := 12, baseTerm? := none, boolBr? := none, empty := false, minLo := 0, maxLo := 0, seq := ps0 },
  some { gIdx := 16, aIdx := 17, baseTerm? := none, boolBr? := none, empty := false, minLo := 0, maxLo := 28, seq := ps1 },
  some { gIdx := 18, aIdx := 12, baseTerm? := none, boolBr? := none, empty := false, minLo := 4, maxLo := 28, seq := ps2 }
  ]

kernel_eq_true! shared_triv_ok : (summary.checkTrivialLeadBars && summary.checkTrivialInnerConds && sharedDag.wf)
kernel_eq_true! shared_metas_ok : summary.checkAllSiteMetasVec sharedDag sharedSiteMetas
kernel_eq_true! shared_ogs_ok : summary.checkAllOwnerGroups sharedSiteMetas []
kernel_eq_true! shared_pairs_ok : DrfSummary.buildPairRowsK summary.ntid [] 0 summary.sharedAccesses sharedSiteMetas.toList (fun rows => summary.checkPairsUpper sharedDag [] rows)

/-- Intra-CTA shared-memory Data-Race-Freedom across all pairs in `summary.sharedAccesses`. -/
theorem shared_drf :
    summary.SharedDataRaceFree (memSpec (𝕜 := ℝ)) params binding :=
  summary.sharedDataRaceFree_of_parts shared_triv_ok shared_metas_ok shared_ogs_ok shared_pairs_ok (by intro _ hp; cases hp)

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesUniformSpanBytes summary.structuralView = true := by decide

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ sz layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjoint layout.outputs = true := by
  intro sz layout hlay
  dsimp only [MemSpec.of, memSpec, CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess.DSinkReduceKernel_spec] at sz hlay ⊢
  repeat split at hlay
  all_goals
    injection hlay with hlay_eq; subst hlay_eq
    repeat split
    all_goals rfl

/-- Inter-CTA & intra-CTA global `OneWriter` freedom across all `summary.globalWrites`. -/
theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) (fun _ _ _ => True) := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := by
    intro sz
    dsimp only [MemSpec.of, memSpec, CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess.DSinkReduceKernel_spec]
    repeat split
    all_goals exact ⟨_, rfl⟩
  exact summary.globalOneWriter_of_uniformSpanBytes_distinctBuffers hlayout (hbuf_poly (𝕜 := ℝ)) global_writes_checked

/-- Master kernel-instantiated Data-Race-Freedom & Sequential-Consistency (`DRF-SC`) theorem. -/
theorem drf_holds :
    summary.DataRaceFree (memSpec (𝕜 := ℝ)) params binding :=
  summary.dataRaceFreeUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms shared_drf
#print axioms global_one_writer
#print axioms drf_holds

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.DRF
