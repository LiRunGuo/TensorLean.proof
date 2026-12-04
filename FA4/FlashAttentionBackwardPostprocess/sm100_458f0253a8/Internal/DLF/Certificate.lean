import FA4.FlashAttentionBackwardPostprocess.sm100_458f0253a8.Internal.DLF.Summary

/-! Standalone, `ProofCore`-only Deadlock-Freedom proof instantiating this kernel's
concrete `summary.syncModel` and `summary.syncPlan` across all valid launches
(zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.DLF

private theorem sync_structure_checked : summary.checkMultiGroupBarSync = true := by decide

/-- Concrete kernel-instantiated Deadlock-Freedom & Termination theorem:
at every valid launch `(L, M₀, sz, s, i, cuts)` and CTA `cid`, this kernel's instantiated
`M := summary.syncModel L cid M₀ cuts` and `P := summary.syncPlan L cid M₀ cuts` satisfy
`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait`, `WellNumbered`,
`DeadlockFree`, `Terminates`, and operational `SCTADeadlockFree`. -/
theorem dlf_all_ctas :
    summary.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding :=
  summary.allCtasDeadlockFree_of_multiGroupBarSync sync_structure_checked (memSpec (𝕜 := ℝ)) params binding

/-- All six `SyncModel` conditions hold on this kernel's concrete `syncModel` & `syncPlan`. -/
theorem dlf_six_conditions :
    summary.AllCtasConditionsHoldHB (memSpec (𝕜 := ℝ)) params binding := by
  intro L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  obtain ⟨hE, hN, hG1, hG2, hO, hW, _⟩ :=
    dlf_all_ctas L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  exact ⟨hE, hN, hG1, hG2, hO, hW⟩

#print axioms dlf_six_conditions
#print axioms dlf_all_ctas

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.DLF
