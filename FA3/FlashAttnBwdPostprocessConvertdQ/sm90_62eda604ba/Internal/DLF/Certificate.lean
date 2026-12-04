import FA3.FlashAttnBwdPostprocessConvertdQ.sm90_62eda604ba.Internal.DLF.Summary
import Reconstruct.DlfDrf.ProofTrack

/-! Standalone, `ProofCore`-only Deadlock-Freedom proof instantiating this kernel's
concrete `summary.syncModel` and `summary.syncPlan` across all valid launches
(zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN7cutlass13device_kernelIN5flash32FlashAttnBwdPostprocessConvertdQIN4cute5tupleIJNS3_1CILi128EEES6_EEENS_10bfloat16_tEfNS_4arch4Sm90ELi256ENS3_8TiledMMAINS3_8MMA_AtomIJNS3_4SM904GMMA28MMA_64x128x16_F32BF16BF16_RSILNSE_5MajorE0ELSG_1ELNSE_7ScaleInE1ELSH_1EEEEEENS3_6LayoutINS4_IJNS5_ILi2EEENS5_ILi1EEESM_EEENS4_IJSM_NS5_ILi0EEESO_EEEEENS4_IJNS3_10UnderscoreESR_SR_EEEEELb0EEEEEvNT_6ParamsE

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.«62eda604ba».DLF

private theorem sync_structure_checked : summary.checkGuardedStaticSync = true := by decide

/-- Concrete kernel-instantiated Deadlock-Freedom & Termination theorem:
at every valid launch `(L, M₀, sz, s, i, cuts)` and CTA `cid`, this kernel's instantiated
`M := summary.syncModel L cid M₀ cuts` and `P := summary.syncPlan L cid M₀ cuts` satisfy
`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait`, `WellNumbered`,
`DeadlockFree`, `Terminates`, and operational `SCTADeadlockFree`. -/
theorem dlf_all_ctas :
    summary.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding :=
  summary.allCtasDeadlockFree_of_guardedStaticSync sync_structure_checked (memSpec (𝕜 := ℝ)) params binding

/-- All six `SyncModel` conditions hold on this kernel's concrete `syncModel` & `syncPlan`. -/
theorem dlf_six_conditions :
    summary.AllCtasConditionsHoldHB (memSpec (𝕜 := ℝ)) params binding := by
  intro L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  obtain ⟨hE, hN, hG1, hG2, hO, hW, _⟩ :=
    dlf_all_ctas L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  exact ⟨hE, hN, hG1, hG2, hO, hW⟩

#print axioms dlf_six_conditions
#print axioms dlf_all_ctas

end FA_3.FlashAttnBwdPostprocessConvertdQ.«62eda604ba».DLF
