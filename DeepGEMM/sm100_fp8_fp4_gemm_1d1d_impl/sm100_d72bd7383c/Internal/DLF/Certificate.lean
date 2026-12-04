import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_inact
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n1
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n2
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n3
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n4
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n5
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n6
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n7
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n8
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n9
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n10
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n11
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n12
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n13
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m2
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m3
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m4
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m5
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m6
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m7
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m8
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m9
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m10
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m11
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m0
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m1

/-! Standalone, `ProofCore`-only Deadlock-Freedom proof instantiating this kernel's
concrete `summary.syncModel` and `summary.syncPlan` across all valid launches
(zero `Check`, zero SMT, zero `sorryAx`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC_

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_d72bd7383c».DLF

def tmapSpecs : List (Nat × Nat) := [(320, 512), (448, 1024), (64, 16384), (192, 32768)]
private def tmapVals : List (Nat × ℤ) := tmapSpecs.map (fun x => (x.1, Int.ofNat x.2))

theorem dlf_six_conditions :
    summary.AllCtasConditionsHold (memSpec (𝕜 := ℝ)) params binding
      (fun L _ _ => DlfSummary.TmaBytesFit tmapSpecs L) := by
  intro L M₀ sz s i cuts cid hSafe hL hM hSpec hpre hcuts hcid
  have htm := htmaps_of_tmaBytesFit (cid := cid) (cuts := cuts) hSafe
  exact dgSm100Magic148_periodic_conditionsHold (paramOff := 8) (shlAmt := 6) (P := 12) (minHead := 2) (qMax := 2418337)
    (by omega) (by omega) (by omega) (by norm_num) (Nat.lt_trans hcid.1 hL.2.2.1) htm
    chkAll_inact chkInactNone chkMatch_inact
    (fun ⟨i, hi⟩ => match i with | 0 => aff_n1 | 1 => aff_n2 | 2 => aff_n3 | 3 => aff_n4 | 4 => aff_n5 | 5 => aff_n6 | 6 => aff_n7 | 7 => aff_n8 | 8 => aff_n9 | 9 => aff_n10 | 10 => aff_n11 | 11 => aff_n12 | 12 => aff_n13 | _ + 13 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shTop_n1 | 1 => shTop_n2 | 2 => shTop_n3 | 3 => shTop_n4 | 4 => shTop_n5 | 5 => shTop_n6 | 6 => shTop_n7 | 7 => shTop_n8 | 8 => shTop_n9 | 9 => shTop_n10 | 10 => shTop_n11 | 11 => shTop_n12 | 12 => shTop_n13 | _ + 13 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shLoop_n1 | 1 => shLoop_n2 | 2 => shLoop_n3 | 3 => shLoop_n4 | 4 => shLoop_n5 | 5 => shLoop_n6 | 6 => shLoop_n7 | 7 => shLoop_n8 | 8 => shLoop_n9 | 9 => shLoop_n10 | 10 => shLoop_n11 | 11 => shLoop_n12 | 12 => shLoop_n13 | _ + 13 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => unroll_n1 | 1 => unroll_n2 | 2 => unroll_n3 | 3 => unroll_n4 | 4 => unroll_n5 | 5 => unroll_n6 | 6 => unroll_n7 | 7 => unroll_n8 | 8 => unroll_n9 | 9 => unroll_n10 | 10 => unroll_n11 | 11 => unroll_n12 | 12 => unroll_n13 | _ + 13 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkAll_n1 | 1 => chkAll_n2 | 2 => chkAll_n3 | 3 => chkAll_n4 | 4 => chkAll_n5 | 5 => chkAll_n6 | 6 => chkAll_n7 | 7 => chkAll_n8 | 8 => chkAll_n9 | 9 => chkAll_n10 | 10 => chkAll_n11 | 11 => chkAll_n12 | 12 => chkAll_n13 | _ + 13 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkMatch_n1 | 1 => chkMatch_n2 | 2 => chkMatch_n3 | 3 => chkMatch_n4 | 4 => chkMatch_n5 | 5 => chkMatch_n6 | 6 => chkMatch_n7 | 7 => chkMatch_n8 | 8 => chkMatch_n9 | 9 => chkMatch_n10 | 10 => chkMatch_n11 | 11 => chkMatch_n12 | 12 => chkMatch_n13 | _ + 13 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => aff_m2 | 1 => aff_m3 | 2 => aff_m4 | 3 => aff_m5 | 4 => aff_m6 | 5 => aff_m7 | 6 => aff_m8 | 7 => aff_m9 | 8 => aff_m10 | 9 => aff_m11 | 10 => aff_m0 | 11 => aff_m1 | _ + 12 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shTop_m2 | 1 => shTop_m3 | 2 => shTop_m4 | 3 => shTop_m5 | 4 => shTop_m6 | 5 => shTop_m7 | 6 => shTop_m8 | 7 => shTop_m9 | 8 => shTop_m10 | 9 => shTop_m11 | 10 => shTop_m0 | 11 => shTop_m1 | _ + 12 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shLoop_m2 | 1 => shLoop_m3 | 2 => shLoop_m4 | 3 => shLoop_m5 | 4 => shLoop_m6 | 5 => shLoop_m7 | 6 => shLoop_m8 | 7 => shLoop_m9 | 8 => shLoop_m10 | 9 => shLoop_m11 | 10 => shLoop_m0 | 11 => shLoop_m1 | _ + 12 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => unroll_m2 | 1 => unroll_m3 | 2 => unroll_m4 | 3 => unroll_m5 | 4 => unroll_m6 | 5 => unroll_m7 | 6 => unroll_m8 | 7 => unroll_m9 | 8 => unroll_m10 | 9 => unroll_m11 | 10 => unroll_m0 | 11 => unroll_m1 | _ + 12 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkAll_m2 | 1 => chkAll_m3 | 2 => chkAll_m4 | 3 => chkAll_m5 | 4 => chkAll_m6 | 5 => chkAll_m7 | 6 => chkAll_m8 | 7 => chkAll_m9 | 8 => chkAll_m10 | 9 => chkAll_m11 | 10 => chkAll_m0 | 11 => chkAll_m1 | _ + 12 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkMatch_m2 | 1 => chkMatch_m3 | 2 => chkMatch_m4 | 3 => chkMatch_m5 | 4 => chkMatch_m6 | 5 => chkMatch_m7 | 6 => chkMatch_m8 | 7 => chkMatch_m9 | 8 => chkMatch_m10 | 9 => chkMatch_m11 | 10 => chkMatch_m0 | 11 => chkMatch_m1 | _ + 12 => by omega)

theorem dlf_all_ctas :
    summary.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding
      (fun L _ _ => DlfSummary.TmaBytesFit tmapSpecs L) :=
  DlfSummary.allCtasDeadlockFree_of_conditions dlf_six_conditions

#print axioms dlf_six_conditions
#print axioms dlf_all_ctas

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_d72bd7383c».DLF
