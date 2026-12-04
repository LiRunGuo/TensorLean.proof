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

private theorem chkPart_m4 : aff_m4.checkPartition = true := by native_decide
private theorem chkWn_m4 : aff_m4.checkWellNumbered = true := by native_decide
private theorem chkEn_m4 : aff_m4.checkEnough = true := by native_decide
private theorem chkCs_m4 : aff_m4.checkCopySlots = true := by native_decide
private theorem chkGp_m4 : aff_m4.checkNoCircularWaitGrpProg = true := by native_decide
private theorem chkSt_m4 : checkPhaseSitePairs aff_m4.staticContribSites aff_m4.staticWaitSites = true := by native_decide
private theorem chkWg_m4 : checkPhaseSitePairs aff_m4.wgIssueSites aff_m4.wgWaitSites = true := by native_decide
private theorem chkNt_m4 : aff_m4.checkNoCircularWaitTail = true := by native_decide
private theorem chkExSt_m4 : aff_m4.staticContribSites.all (fun (o, _, _, _, _) => aff_m4.objects.any (·.objId == o)) = true := by native_decide
private theorem chkExWg_m4 : aff_m4.checkWgExact = true := by native_decide
private theorem chkExOb_m4_0 : (match aff_m4.objects[0]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_1 : (match aff_m4.objects[1]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_2 : (match aff_m4.objects[2]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_3 : (match aff_m4.objects[3]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_4 : (match aff_m4.objects[4]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_5 : (match aff_m4.objects[5]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_6 : (match aff_m4.objects[6]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_7 : (match aff_m4.objects[7]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_8 : (match aff_m4.objects[8]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_9 : (match aff_m4.objects[9]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_10 : (match aff_m4.objects[10]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_11 : (match aff_m4.objects[11]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_12 : (match aff_m4.objects[12]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_13 : (match aff_m4.objects[13]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_14 : (match aff_m4.objects[14]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_15 : (match aff_m4.objects[15]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_16 : (match aff_m4.objects[16]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_17 : (match aff_m4.objects[17]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_18 : (match aff_m4.objects[18]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m4_19 : (match aff_m4.objects[19]? with | some ob => aff_m4.checkObjExact ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_0 : (match aff_m4.objects[0]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_1 : (match aff_m4.objects[1]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_2 : (match aff_m4.objects[2]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_3 : (match aff_m4.objects[3]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_4 : (match aff_m4.objects[4]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_5 : (match aff_m4.objects[5]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_6 : (match aff_m4.objects[6]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_7 : (match aff_m4.objects[7]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_8 : (match aff_m4.objects[8]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_9 : (match aff_m4.objects[9]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_10 : (match aff_m4.objects[10]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_11 : (match aff_m4.objects[11]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_12 : (match aff_m4.objects[12]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_13 : (match aff_m4.objects[13]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_14 : (match aff_m4.objects[14]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_15 : (match aff_m4.objects[15]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_16 : (match aff_m4.objects[16]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_17 : (match aff_m4.objects[17]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_18 : (match aff_m4.objects[18]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m4_19 : (match aff_m4.objects[19]? with | some ob => aff_m4.checkObjOrderRule ob | none => true) = true := by native_decide
theorem chkAll_m4 : aff_m4.checkAll = true :=
  AffSpec.checkAll_of_split chkPart_m4 chkWn_m4 chkEn_m4 chkCs_m4 chkGp_m4 chkSt_m4 chkWg_m4 chkNt_m4
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkExOb_m4_0 | 1 => exact chkExOb_m4_1 | 2 => exact chkExOb_m4_2 | 3 => exact chkExOb_m4_3 | 4 => exact chkExOb_m4_4 | 5 => exact chkExOb_m4_5 | 6 => exact chkExOb_m4_6 | 7 => exact chkExOb_m4_7 | 8 => exact chkExOb_m4_8 | 9 => exact chkExOb_m4_9 | 10 => exact chkExOb_m4_10 | 11 => exact chkExOb_m4_11 | 12 => exact chkExOb_m4_12 | 13 => exact chkExOb_m4_13 | 14 => exact chkExOb_m4_14 | 15 => exact chkExOb_m4_15 | 16 => exact chkExOb_m4_16 | 17 => exact chkExOb_m4_17 | 18 => exact chkExOb_m4_18 | 19 => exact chkExOb_m4_19 | _ + 20 => omega))
    chkExSt_m4 chkExWg_m4
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkOrdOb_m4_0 | 1 => exact chkOrdOb_m4_1 | 2 => exact chkOrdOb_m4_2 | 3 => exact chkOrdOb_m4_3 | 4 => exact chkOrdOb_m4_4 | 5 => exact chkOrdOb_m4_5 | 6 => exact chkOrdOb_m4_6 | 7 => exact chkOrdOb_m4_7 | 8 => exact chkOrdOb_m4_8 | 9 => exact chkOrdOb_m4_9 | 10 => exact chkOrdOb_m4_10 | 11 => exact chkOrdOb_m4_11 | 12 => exact chkOrdOb_m4_12 | 13 => exact chkOrdOb_m4_13 | 14 => exact chkOrdOb_m4_14 | 15 => exact chkOrdOb_m4_15 | 16 => exact chkOrdOb_m4_16 | 17 => exact chkOrdOb_m4_17 | 18 => exact chkOrdOb_m4_18 | 19 => exact chkOrdOb_m4_19 | _ + 20 => omega))

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_91663a94fc».DLF
