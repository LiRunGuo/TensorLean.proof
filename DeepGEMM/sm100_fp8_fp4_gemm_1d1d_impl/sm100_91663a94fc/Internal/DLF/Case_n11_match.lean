import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Internal.DLF.Case_n11_spec

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj1ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE0ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC_

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_91663a94fc».DLF

private theorem chkMatchHead_n11 : (!summary.dynamicCopyWg && summary.hasDynamicObjects && summary.ntid == aff_n11.ntid && dom_n11.tQ == 0 && dom_n11.tC == 1 && summary.groups.length == aff_n11.groups.length && unroll_n11.length == aff_n11.groups.length && base_n11.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) && shTop_n11.all isCtaUniformAtom && shLoop_n11.all noIter1 && (match extendAtoms dom_n11 tmapVals_n11 none 64 base_n11 shTop_n11 with | none => false | some atomsTop => atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2))) = true := by native_decide
private theorem chkMatchAt_n11 : (extendAtoms dom_n11 tmapVals_n11 none 64 base_n11 shTop_n11).isSome = true := by native_decide
private theorem chkMatchG_n11_0 : checkDlfMatchesGroupAt summary aff_n11 dom_n11 tmapVals_n11 base_n11 shTop_n11 shLoop_n11 unroll_n11 64 0 = true := by native_decide
private theorem chkMatchG_n11_1 : checkDlfMatchesGroupAt summary aff_n11 dom_n11 tmapVals_n11 base_n11 shTop_n11 shLoop_n11 unroll_n11 64 1 = true := by native_decide
private theorem chkMatchG_n11_2 : checkDlfMatchesGroupAt summary aff_n11 dom_n11 tmapVals_n11 base_n11 shTop_n11 shLoop_n11 unroll_n11 64 2 = true := by native_decide
private theorem chkMatchG_n11_3 : checkDlfMatchesGroupAt summary aff_n11 dom_n11 tmapVals_n11 base_n11 shTop_n11 shLoop_n11 unroll_n11 64 3 = true := by native_decide
private theorem chkMatchG_n11_4 : checkDlfMatchesGroupAt summary aff_n11 dom_n11 tmapVals_n11 base_n11 shTop_n11 shLoop_n11 unroll_n11 64 4 = true := by native_decide
private theorem chkMatchG_n11_5 : checkDlfMatchesGroupAt summary aff_n11 dom_n11 tmapVals_n11 base_n11 shTop_n11 shLoop_n11 unroll_n11 64 5 = true := by native_decide
private theorem chkMatchG_n11_6 : checkDlfMatchesGroupAt summary aff_n11 dom_n11 tmapVals_n11 base_n11 shTop_n11 shLoop_n11 unroll_n11 64 6 = true := by native_decide
private theorem chkMatchG_n11_7 : checkDlfMatchesGroupAt summary aff_n11 dom_n11 tmapVals_n11 base_n11 shTop_n11 shLoop_n11 unroll_n11 64 7 = true := by native_decide
private theorem chkMatchObs_n11 : (match extendAtoms dom_n11 tmapVals_n11 none 64 base_n11 shTop_n11 with | none => false | some atomsTop => checkObjectsMatchAff dom_n11 tmapVals_n11 64 atomsTop summary.objects aff_n11.objects) = true := by native_decide
theorem chkMatch_n11 :
    checkDlfMatchesAffSpec summary aff_n11 dom_n11 tmapVals_n11 base_n11 shTop_n11 shLoop_n11 unroll_n11 64 = true :=
  checkDlfMatchesAffSpec_of_split chkMatchHead_n11
    (checkDlfMatchesGroups_of_idx (n := 8) (by native_decide) chkMatchAt_n11 (by intro i hi; match i with | 0 => exact chkMatchG_n11_0 | 1 => exact chkMatchG_n11_1 | 2 => exact chkMatchG_n11_2 | 3 => exact chkMatchG_n11_3 | 4 => exact chkMatchG_n11_4 | 5 => exact chkMatchG_n11_5 | 6 => exact chkMatchG_n11_6 | 7 => exact chkMatchG_n11_7 | _ + 8 => omega))
    chkMatchObs_n11

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_91663a94fc».DLF
