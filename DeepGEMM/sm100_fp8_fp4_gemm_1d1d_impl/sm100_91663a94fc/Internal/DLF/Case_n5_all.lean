import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Internal.DLF.Case_n5_spec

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

private theorem chkPart_n5 : aff_n5.checkPartition = true := by native_decide
private theorem chkWn_n5 : aff_n5.checkWellNumbered = true := by native_decide
private theorem chkEn_n5 : aff_n5.checkEnough = true := by native_decide
private theorem chkCs_n5 : aff_n5.checkCopySlots = true := by native_decide
private theorem chkGp_n5 : aff_n5.checkNoCircularWaitGrpProg = true := by native_decide
private theorem chkSt_n5 : checkPhaseSitePairs aff_n5.staticContribSites aff_n5.staticWaitSites = true := by native_decide
private theorem chkWg_n5 : checkPhaseSitePairs aff_n5.wgIssueSites aff_n5.wgWaitSites = true := by native_decide
private theorem chkNt_n5 : aff_n5.checkNoCircularWaitTail = true := by native_decide
private theorem chkExSt_n5 : aff_n5.staticContribSites.all (fun (o, _, _, _, _) => aff_n5.objects.any (·.objId == o)) = true := by native_decide
private theorem chkExWg_n5 : aff_n5.checkWgExact = true := by native_decide
private theorem chkExOb_n5_0 : (match aff_n5.objects[0]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_1 : (match aff_n5.objects[1]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_2 : (match aff_n5.objects[2]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_3 : (match aff_n5.objects[3]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_4 : (match aff_n5.objects[4]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_5 : (match aff_n5.objects[5]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_6 : (match aff_n5.objects[6]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_7 : (match aff_n5.objects[7]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_8 : (match aff_n5.objects[8]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_9 : (match aff_n5.objects[9]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_10 : (match aff_n5.objects[10]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_11 : (match aff_n5.objects[11]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_12 : (match aff_n5.objects[12]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_13 : (match aff_n5.objects[13]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_14 : (match aff_n5.objects[14]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_15 : (match aff_n5.objects[15]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_16 : (match aff_n5.objects[16]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_17 : (match aff_n5.objects[17]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_18 : (match aff_n5.objects[18]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n5_19 : (match aff_n5.objects[19]? with | some ob => aff_n5.checkObjExact ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_0 : (match aff_n5.objects[0]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_1 : (match aff_n5.objects[1]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_2 : (match aff_n5.objects[2]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_3 : (match aff_n5.objects[3]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_4 : (match aff_n5.objects[4]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_5 : (match aff_n5.objects[5]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_6 : (match aff_n5.objects[6]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_7 : (match aff_n5.objects[7]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_8 : (match aff_n5.objects[8]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_9 : (match aff_n5.objects[9]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_10 : (match aff_n5.objects[10]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_11 : (match aff_n5.objects[11]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_12 : (match aff_n5.objects[12]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_13 : (match aff_n5.objects[13]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_14 : (match aff_n5.objects[14]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_15 : (match aff_n5.objects[15]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_16 : (match aff_n5.objects[16]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_17 : (match aff_n5.objects[17]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_18 : (match aff_n5.objects[18]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n5_19 : (match aff_n5.objects[19]? with | some ob => aff_n5.checkObjOrderRule ob | none => true) = true := by native_decide
theorem chkAll_n5 : aff_n5.checkAll = true :=
  AffSpec.checkAll_of_split chkPart_n5 chkWn_n5 chkEn_n5 chkCs_n5 chkGp_n5 chkSt_n5 chkWg_n5 chkNt_n5
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkExOb_n5_0 | 1 => exact chkExOb_n5_1 | 2 => exact chkExOb_n5_2 | 3 => exact chkExOb_n5_3 | 4 => exact chkExOb_n5_4 | 5 => exact chkExOb_n5_5 | 6 => exact chkExOb_n5_6 | 7 => exact chkExOb_n5_7 | 8 => exact chkExOb_n5_8 | 9 => exact chkExOb_n5_9 | 10 => exact chkExOb_n5_10 | 11 => exact chkExOb_n5_11 | 12 => exact chkExOb_n5_12 | 13 => exact chkExOb_n5_13 | 14 => exact chkExOb_n5_14 | 15 => exact chkExOb_n5_15 | 16 => exact chkExOb_n5_16 | 17 => exact chkExOb_n5_17 | 18 => exact chkExOb_n5_18 | 19 => exact chkExOb_n5_19 | _ + 20 => omega))
    chkExSt_n5 chkExWg_n5
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkOrdOb_n5_0 | 1 => exact chkOrdOb_n5_1 | 2 => exact chkOrdOb_n5_2 | 3 => exact chkOrdOb_n5_3 | 4 => exact chkOrdOb_n5_4 | 5 => exact chkOrdOb_n5_5 | 6 => exact chkOrdOb_n5_6 | 7 => exact chkOrdOb_n5_7 | 8 => exact chkOrdOb_n5_8 | 9 => exact chkOrdOb_n5_9 | 10 => exact chkOrdOb_n5_10 | 11 => exact chkOrdOb_n5_11 | 12 => exact chkOrdOb_n5_12 | 13 => exact chkOrdOb_n5_13 | 14 => exact chkOrdOb_n5_14 | 15 => exact chkOrdOb_n5_15 | 16 => exact chkOrdOb_n5_16 | 17 => exact chkOrdOb_n5_17 | 18 => exact chkOrdOb_n5_18 | 19 => exact chkOrdOb_n5_19 | _ + 20 => omega))

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_91663a94fc».DLF
