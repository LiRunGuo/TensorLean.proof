import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_inact
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_n1
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_n2
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_n3
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_n4
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_n5
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_m1
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_m2
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_m3
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_m4
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_m0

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
open _ZN9deep_gemm19sm90_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj64ELj128ELj128ELj0ELj5ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0ELb1EfEEvPijjj14CUtensorMap_stS6_S6_

namespace DeepGEMM.sm90_bf16_gemm_impl.«d8119acd79».DLF

def tmapSpecs : List (Nat × Nat) := [(64, 16384), (192, 16384)]
private def tmapVals : List (Nat × ℤ) := tmapSpecs.map (fun x => (x.1, Int.ofNat x.2))

theorem dlf_six_conditions :
    summary.AllCtasConditionsHold (memSpec (𝕜 := ℝ)) params binding
      (fun L _ _ => DlfSummary.TmaBytesFit tmapSpecs L) := by
  intro L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  have htm := htmaps_of_tmaBytesFit (cid := cid) (cuts := cuts) hSafe
  exact dgPersistent_periodic_conditionsHold (paramOff := 8) (numSMs := 132) (P := 5) (qMax := 1626881) (useAlt := false)
    (by omega) (by omega) (by norm_num) (Nat.lt_trans hcid.1 hL.2.2.1) htm
    chkAll_inact chkInactNone chkMatch_inact
    (fun ⟨i, hi⟩ => match i with | 0 => aff_n1 | 1 => aff_n2 | 2 => aff_n3 | 3 => aff_n4 | 4 => aff_n5 | _ + 5 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shTop_n1 | 1 => shTop_n2 | 2 => shTop_n3 | 3 => shTop_n4 | 4 => shTop_n5 | _ + 5 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shLoop_n1 | 1 => shLoop_n2 | 2 => shLoop_n3 | 3 => shLoop_n4 | 4 => shLoop_n5 | _ + 5 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => unroll_n1 | 1 => unroll_n2 | 2 => unroll_n3 | 3 => unroll_n4 | 4 => unroll_n5 | _ + 5 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkAll_n1 | 1 => chkAll_n2 | 2 => chkAll_n3 | 3 => chkAll_n4 | 4 => chkAll_n5 | _ + 5 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkMatch_n1 | 1 => chkMatch_n2 | 2 => chkMatch_n3 | 3 => chkMatch_n4 | 4 => chkMatch_n5 | _ + 5 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => aff_m1 | 1 => aff_m2 | 2 => aff_m3 | 3 => aff_m4 | 4 => aff_m0 | _ + 5 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shTop_m1 | 1 => shTop_m2 | 2 => shTop_m3 | 3 => shTop_m4 | 4 => shTop_m0 | _ + 5 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shLoop_m1 | 1 => shLoop_m2 | 2 => shLoop_m3 | 3 => shLoop_m4 | 4 => shLoop_m0 | _ + 5 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => unroll_m1 | 1 => unroll_m2 | 2 => unroll_m3 | 3 => unroll_m4 | 4 => unroll_m0 | _ + 5 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkAll_m1 | 1 => chkAll_m2 | 2 => chkAll_m3 | 3 => chkAll_m4 | 4 => chkAll_m0 | _ + 5 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkMatch_m1 | 1 => chkMatch_m2 | 2 => chkMatch_m3 | 3 => chkMatch_m4 | 4 => chkMatch_m0 | _ + 5 => by omega)

theorem dlf_all_ctas :
    summary.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding
      (fun L _ _ => DlfSummary.TmaBytesFit tmapSpecs L) :=
  DlfSummary.allCtasDeadlockFree_of_conditions dlf_six_conditions

#print axioms dlf_six_conditions
#print axioms dlf_all_ctas

end DeepGEMM.sm90_bf16_gemm_impl.«d8119acd79».DLF
