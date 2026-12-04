import FA3.prepare_varlen_num_blocks_kernel.sm90_8c72912589.Internal.DLF.Summary
import Reconstruct.DlfDrf.ProofTrack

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
open _ZN5flash32prepare_varlen_num_blocks_kernelILi16ELb0EEEviiiPKiS2_S2_S2_S2_S2_iiiiiN7cutlass10FastDivmodES4_PiS5_S5_S5_S5_bbbi

namespace FA_3.prepare_varlen_num_blocks_kernel.«8c72912589».DLF

private theorem sync_structure_checked : summary.checkUniformBarSync = true := by decide

/-- Concrete kernel-instantiated Deadlock-Freedom & Termination theorem:
at every valid launch `(L, M₀, sz, s, i, cuts)` and CTA `cid`, this kernel's instantiated
`M := summary.syncModel L cid M₀ cuts` and `P := summary.syncPlan L cid M₀ cuts` satisfy
`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait`, `WellNumbered`,
`DeadlockFree`, `Terminates`, and operational `SCTADeadlockFree`. -/
theorem dlf_all_ctas :
    summary.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding :=
  summary.allCtasDeadlockFree_of_uniformBarSync sync_structure_checked (memSpec (𝕜 := ℝ)) params binding

/-- All six `SyncModel` conditions hold on this kernel's concrete `syncModel` & `syncPlan`. -/
theorem dlf_six_conditions :
    summary.AllCtasConditionsHoldHB (memSpec (𝕜 := ℝ)) params binding := by
  intro L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  obtain ⟨hE, hN, hG1, hG2, hO, hW, _⟩ :=
    dlf_all_ctas L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  exact ⟨hE, hN, hG1, hG2, hO, hW⟩

#print axioms dlf_six_conditions
#print axioms dlf_all_ctas

end FA_3.prepare_varlen_num_blocks_kernel.«8c72912589».DLF
