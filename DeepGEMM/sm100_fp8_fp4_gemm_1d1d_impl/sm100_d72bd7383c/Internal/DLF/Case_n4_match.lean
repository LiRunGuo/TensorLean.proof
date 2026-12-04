import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n4_spec

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC_

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_d72bd7383c».DLF

private theorem chkMatchHead_n4 : (!summary.dynamicCopyWg && summary.hasDynamicObjects && summary.ntid == aff_n4.ntid && dom_n4.tQ == 0 && dom_n4.tC == 1 && summary.groups.length == aff_n4.groups.length && unroll_n4.length == aff_n4.groups.length && base_n4.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) && shTop_n4.all isCtaUniformAtom && shLoop_n4.all noIter1 && (match extendAtoms dom_n4 tmapVals_n4 none 64 base_n4 shTop_n4 with | none => false | some atomsTop => atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2))) = true := by native_decide
private theorem chkMatchAt_n4 : (extendAtoms dom_n4 tmapVals_n4 none 64 base_n4 shTop_n4).isSome = true := by native_decide
private theorem chkMatchG_n4_0 : checkDlfMatchesGroupAt summary aff_n4 dom_n4 tmapVals_n4 base_n4 shTop_n4 shLoop_n4 unroll_n4 64 0 = true := by native_decide
private theorem chkMatchG_n4_1 : checkDlfMatchesGroupAt summary aff_n4 dom_n4 tmapVals_n4 base_n4 shTop_n4 shLoop_n4 unroll_n4 64 1 = true := by native_decide
private theorem chkMatchG_n4_2 : checkDlfMatchesGroupAt summary aff_n4 dom_n4 tmapVals_n4 base_n4 shTop_n4 shLoop_n4 unroll_n4 64 2 = true := by native_decide
private theorem chkMatchG_n4_3 : checkDlfMatchesGroupAt summary aff_n4 dom_n4 tmapVals_n4 base_n4 shTop_n4 shLoop_n4 unroll_n4 64 3 = true := by native_decide
private theorem chkMatchG_n4_4 : checkDlfMatchesGroupAt summary aff_n4 dom_n4 tmapVals_n4 base_n4 shTop_n4 shLoop_n4 unroll_n4 64 4 = true := by native_decide
private theorem chkMatchG_n4_5 : checkDlfMatchesGroupAt summary aff_n4 dom_n4 tmapVals_n4 base_n4 shTop_n4 shLoop_n4 unroll_n4 64 5 = true := by native_decide
private theorem chkMatchG_n4_6 : checkDlfMatchesGroupAt summary aff_n4 dom_n4 tmapVals_n4 base_n4 shTop_n4 shLoop_n4 unroll_n4 64 6 = true := by native_decide
private theorem chkMatchG_n4_7 : checkDlfMatchesGroupAt summary aff_n4 dom_n4 tmapVals_n4 base_n4 shTop_n4 shLoop_n4 unroll_n4 64 7 = true := by native_decide
private theorem chkMatchObs_n4 : (match extendAtoms dom_n4 tmapVals_n4 none 64 base_n4 shTop_n4 with | none => false | some atomsTop => checkObjectsMatchAff dom_n4 tmapVals_n4 64 atomsTop summary.objects aff_n4.objects) = true := by native_decide
theorem chkMatch_n4 :
    checkDlfMatchesAffSpec summary aff_n4 dom_n4 tmapVals_n4 base_n4 shTop_n4 shLoop_n4 unroll_n4 64 = true :=
  checkDlfMatchesAffSpec_of_split chkMatchHead_n4
    (checkDlfMatchesGroups_of_idx (n := 8) (by native_decide) chkMatchAt_n4 (by intro i hi; match i with | 0 => exact chkMatchG_n4_0 | 1 => exact chkMatchG_n4_1 | 2 => exact chkMatchG_n4_2 | 3 => exact chkMatchG_n4_3 | 4 => exact chkMatchG_n4_4 | 5 => exact chkMatchG_n4_5 | 6 => exact chkMatchG_n4_6 | 7 => exact chkMatchG_n4_7 | _ + 8 => omega))
    chkMatchObs_n4

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_d72bd7383c».DLF
