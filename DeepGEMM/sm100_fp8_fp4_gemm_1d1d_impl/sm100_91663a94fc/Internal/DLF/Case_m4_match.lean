import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Internal.DLF.Case_m4_spec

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

private theorem chkMatchHead_m4 : (!summary.dynamicCopyWg && summary.hasDynamicObjects && summary.ntid == aff_m4.ntid && dom_m4.tQ == 0 && dom_m4.tC == 1 && summary.groups.length == aff_m4.groups.length && unroll_m4.length == aff_m4.groups.length && base_m4.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) && shTop_m4.all isCtaUniformAtom && shLoop_m4.all noIter1 && (match extendAtoms dom_m4 tmapVals_m4 none 64 base_m4 shTop_m4 with | none => false | some atomsTop => atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2))) = true := by native_decide
private theorem chkMatchAt_m4 : (extendAtoms dom_m4 tmapVals_m4 none 64 base_m4 shTop_m4).isSome = true := by native_decide
private theorem chkMatchG_m4_0 : checkDlfMatchesGroupAt summary aff_m4 dom_m4 tmapVals_m4 base_m4 shTop_m4 shLoop_m4 unroll_m4 64 0 = true := by native_decide
private theorem chkMatchG_m4_1 : checkDlfMatchesGroupAt summary aff_m4 dom_m4 tmapVals_m4 base_m4 shTop_m4 shLoop_m4 unroll_m4 64 1 = true := by native_decide
private theorem chkMatchG_m4_2 : checkDlfMatchesGroupAt summary aff_m4 dom_m4 tmapVals_m4 base_m4 shTop_m4 shLoop_m4 unroll_m4 64 2 = true := by native_decide
private theorem chkMatchG_m4_3 : checkDlfMatchesGroupAt summary aff_m4 dom_m4 tmapVals_m4 base_m4 shTop_m4 shLoop_m4 unroll_m4 64 3 = true := by native_decide
private theorem chkMatchG_m4_4 : checkDlfMatchesGroupAt summary aff_m4 dom_m4 tmapVals_m4 base_m4 shTop_m4 shLoop_m4 unroll_m4 64 4 = true := by native_decide
private theorem chkMatchG_m4_5 : checkDlfMatchesGroupAt summary aff_m4 dom_m4 tmapVals_m4 base_m4 shTop_m4 shLoop_m4 unroll_m4 64 5 = true := by native_decide
private theorem chkMatchG_m4_6 : checkDlfMatchesGroupAt summary aff_m4 dom_m4 tmapVals_m4 base_m4 shTop_m4 shLoop_m4 unroll_m4 64 6 = true := by native_decide
private theorem chkMatchG_m4_7 : checkDlfMatchesGroupAt summary aff_m4 dom_m4 tmapVals_m4 base_m4 shTop_m4 shLoop_m4 unroll_m4 64 7 = true := by native_decide
private theorem chkMatchObs_m4 : (match extendAtoms dom_m4 tmapVals_m4 none 64 base_m4 shTop_m4 with | none => false | some atomsTop => checkObjectsMatchAff dom_m4 tmapVals_m4 64 atomsTop summary.objects aff_m4.objects) = true := by native_decide
theorem chkMatch_m4 :
    checkDlfMatchesAffSpec summary aff_m4 dom_m4 tmapVals_m4 base_m4 shTop_m4 shLoop_m4 unroll_m4 64 = true :=
  checkDlfMatchesAffSpec_of_split chkMatchHead_m4
    (checkDlfMatchesGroups_of_idx (n := 8) (by native_decide) chkMatchAt_m4 (by intro i hi; match i with | 0 => exact chkMatchG_m4_0 | 1 => exact chkMatchG_m4_1 | 2 => exact chkMatchG_m4_2 | 3 => exact chkMatchG_m4_3 | 4 => exact chkMatchG_m4_4 | 5 => exact chkMatchG_m4_5 | 6 => exact chkMatchG_m4_6 | 7 => exact chkMatchG_m4_7 | _ + 8 => omega))
    chkMatchObs_m4

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_91663a94fc».DLF
