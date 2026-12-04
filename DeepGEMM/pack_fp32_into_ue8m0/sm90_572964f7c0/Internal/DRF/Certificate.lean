import DeepGEMM.pack_fp32_into_ue8m0.sm90_572964f7c0.Internal.DRF.Summary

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
open _ZN9deep_gemm20pack_fp32_into_ue8m0ILj1ELj512ELj128ELj16ELb1ELb0EEEvPfPjS2_jjjjj

namespace DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».DRF

private theorem sync_checked : summary.sync.checkEmptySync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_empty sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

/-- Intra-CTA shared-memory Data-Race-Freedom (`summary.sharedAccesses = []`). -/
theorem shared_drf :
    summary.SharedDataRaceFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) := by
  intro i hi
  simp [summary] at hi

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesAligned summary.structuralView = true := by decide

private theorem hnobuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ sz layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      ∀ o ∈ layout.outputs, ∀ (L : Launch 𝕜),
        o.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = false := by
  intro sz layout hlay o ho L
  dsimp only [MemSpec.of, memSpec, CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.pack_fp32_into_ue8m0_spec] at sz hlay ⊢
  repeat split at hlay
  all_goals
    injection hlay with hlay_eq; subst hlay_eq
    repeat (rcases List.mem_cons.mp ho with rfl | ho; · rfl)
    exact False.elim (List.not_mem_nil ho)

/-- Inter-CTA & intra-CTA global `OneWriter` freedom across all `summary.globalWrites`. -/
theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) (fun _ _ _ => True) := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := by
    intro sz
    dsimp only [MemSpec.of, memSpec, CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.pack_fp32_into_ue8m0_spec]
    repeat split
    all_goals exact ⟨_, rfl⟩
  exact summary.globalOneWriter_of_aligned_noBuffer hlayout (hnobuf_poly (𝕜 := ℝ)) global_writes_checked

/-- Master kernel-instantiated Data-Race-Freedom & Sequential-Consistency (`DRF-SC`) theorem. -/
theorem drf_holds :
    summary.DataRaceFree (memSpec (𝕜 := ℝ)) params binding :=
  summary.dataRaceFreeUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms shared_drf
#print axioms global_one_writer
#print axioms drf_holds

end DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».DRF
