import FA3.FlashAttnFwdCombine.sm90_3e63ee1cdd.Internal.DLF.Summary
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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi6ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE

namespace FA_3.FlashAttnFwdCombine.«3e63ee1cdd».DLF

private theorem sync_structure_checked : summary.checkBarSyncCpAsync = true := by decide

/-- Concrete kernel-instantiated Deadlock-Freedom & Termination theorem:
at every valid launch `(L, M₀, sz, s, i, cuts)` and CTA `cid`, this kernel's instantiated
`M := summary.syncModel L cid M₀ cuts` and `P := summary.syncPlan L cid M₀ cuts` satisfy
`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait`, `WellNumbered`,
`DeadlockFree`, `Terminates`, and operational `SCTADeadlockFree`. -/
theorem dlf_all_ctas :
    summary.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding :=
  summary.allCtasDeadlockFree_of_barSyncCpAsync sync_structure_checked (memSpec (𝕜 := ℝ)) params binding

/-- All six `SyncModel` conditions hold on this kernel's concrete `syncModel` & `syncPlan`. -/
theorem dlf_six_conditions :
    summary.AllCtasConditionsHoldHB (memSpec (𝕜 := ℝ)) params binding := by
  intro L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  obtain ⟨hE, hN, hG1, hG2, hO, hW, _⟩ :=
    dlf_all_ctas L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  exact ⟨hE, hN, hG1, hG2, hO, hW⟩

#print axioms dlf_six_conditions
#print axioms dlf_all_ctas

end FA_3.FlashAttnFwdCombine.«3e63ee1cdd».DLF
