import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DLF.Case_inact
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DLF.Case_n1
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DLF.Case_n2
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DLF.Case_n3
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DLF.Case_m1
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DLF.Case_m2
import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DLF.Case_m0

/-! Standalone, `ProofCore`-only Deadlock-Freedom proof instantiating this kernel's
concrete `summary.syncModel` and `summary.syncPlan` across all valid launches
(zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN9deep_gemm19sm90_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj64ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0ELb0EN7cutlass10bfloat16_tEEEvPijjj14CUtensorMap_stS8_S8_

namespace DeepGEMM.sm90_bf16_gemm_impl.«a3e3a5db20».DLF

def tmapSpecs : List (Nat × Nat) := [(64, 16384), (192, 16384)]
private def tmapVals : List (Nat × ℤ) := tmapSpecs.map (fun x => (x.1, Int.ofNat x.2))

/-- All six `SyncModel` conditions hold on this kernel's concrete `syncModel` & `syncPlan`
across every valid launch satisfying `TmaBytesFit` (via `PipeDlf` + `PipeBridge`, zero SMT). -/
theorem dlf_six_conditions :
    summary.AllCtasConditionsHold (memSpec (𝕜 := ℝ)) params binding
      (fun L _ _ => DlfSummary.TmaBytesFit tmapSpecs L) := by
  intro L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  have htm := htmaps_of_tmaBytesFit (cid := cid) (cuts := cuts) hSafe
  exact dgPersistent_p3_conditionsHold (paramOff := 8) (numSMs := 132) (useAlt := false)
    (by omega) (by norm_num) (Nat.lt_trans hcid.1 hL.2.2.1) hL.2.2.2.2.2 htm
    chkAll_inact chkInactNone chkMatch_inact
    chkAll_n1 chkMatch_n1 chkAll_n2 chkMatch_n2 chkAll_n3 chkMatch_n3
    chkAll_m1 chkMatch_m1 chkAll_m2 chkMatch_m2 chkAll_m0 chkMatch_m0

/-- Concrete kernel-instantiated Deadlock-Freedom & Termination theorem across all valid launches. -/
theorem dlf_all_ctas :
    summary.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding
      (fun L _ _ => DlfSummary.TmaBytesFit tmapSpecs L) :=
  DlfSummary.allCtasDeadlockFree_of_conditions dlf_six_conditions

#print axioms dlf_six_conditions
#print axioms dlf_all_ctas

end DeepGEMM.sm90_bf16_gemm_impl.«a3e3a5db20».DLF
