import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n9_spec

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

private theorem chkPart_n9 : aff_n9.checkPartition = true := by native_decide
private theorem chkWn_n9 : aff_n9.checkWellNumbered = true := by native_decide
private theorem chkEn_n9 : aff_n9.checkEnough = true := by native_decide
private theorem chkCs_n9 : aff_n9.checkCopySlots = true := by native_decide
private theorem chkGp_n9 : aff_n9.checkNoCircularWaitGrpProg = true := by native_decide
private theorem chkSt_n9 : checkPhaseSitePairs aff_n9.staticContribSites aff_n9.staticWaitSites = true := by native_decide
private theorem chkWg_n9 : checkPhaseSitePairs aff_n9.wgIssueSites aff_n9.wgWaitSites = true := by native_decide
private theorem chkNt_n9 : aff_n9.checkNoCircularWaitTail = true := by native_decide
private theorem chkExSt_n9 : aff_n9.staticContribSites.all (fun (o, _, _, _, _) => aff_n9.objects.any (·.objId == o)) = true := by native_decide
private theorem chkExWg_n9 : aff_n9.checkWgExact = true := by native_decide
private theorem chkExOb_n9_0 : (match aff_n9.objects[0]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_1 : (match aff_n9.objects[1]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_2 : (match aff_n9.objects[2]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_3 : (match aff_n9.objects[3]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_4 : (match aff_n9.objects[4]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_5 : (match aff_n9.objects[5]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_6 : (match aff_n9.objects[6]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_7 : (match aff_n9.objects[7]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_8 : (match aff_n9.objects[8]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_9 : (match aff_n9.objects[9]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_10 : (match aff_n9.objects[10]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_11 : (match aff_n9.objects[11]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_12 : (match aff_n9.objects[12]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_13 : (match aff_n9.objects[13]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_14 : (match aff_n9.objects[14]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_15 : (match aff_n9.objects[15]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_16 : (match aff_n9.objects[16]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_17 : (match aff_n9.objects[17]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_18 : (match aff_n9.objects[18]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n9_19 : (match aff_n9.objects[19]? with | some ob => aff_n9.checkObjExact ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_0 : (match aff_n9.objects[0]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_1 : (match aff_n9.objects[1]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_2 : (match aff_n9.objects[2]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_3 : (match aff_n9.objects[3]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_4 : (match aff_n9.objects[4]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_5 : (match aff_n9.objects[5]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_6 : (match aff_n9.objects[6]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_7 : (match aff_n9.objects[7]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_8 : (match aff_n9.objects[8]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_9 : (match aff_n9.objects[9]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_10 : (match aff_n9.objects[10]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_11 : (match aff_n9.objects[11]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_12 : (match aff_n9.objects[12]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_13 : (match aff_n9.objects[13]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_14 : (match aff_n9.objects[14]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_15 : (match aff_n9.objects[15]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_16 : (match aff_n9.objects[16]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_17 : (match aff_n9.objects[17]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_18 : (match aff_n9.objects[18]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n9_19 : (match aff_n9.objects[19]? with | some ob => aff_n9.checkObjOrderRule ob | none => true) = true := by native_decide
theorem chkAll_n9 : aff_n9.checkAll = true :=
  AffSpec.checkAll_of_split chkPart_n9 chkWn_n9 chkEn_n9 chkCs_n9 chkGp_n9 chkSt_n9 chkWg_n9 chkNt_n9
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkExOb_n9_0 | 1 => exact chkExOb_n9_1 | 2 => exact chkExOb_n9_2 | 3 => exact chkExOb_n9_3 | 4 => exact chkExOb_n9_4 | 5 => exact chkExOb_n9_5 | 6 => exact chkExOb_n9_6 | 7 => exact chkExOb_n9_7 | 8 => exact chkExOb_n9_8 | 9 => exact chkExOb_n9_9 | 10 => exact chkExOb_n9_10 | 11 => exact chkExOb_n9_11 | 12 => exact chkExOb_n9_12 | 13 => exact chkExOb_n9_13 | 14 => exact chkExOb_n9_14 | 15 => exact chkExOb_n9_15 | 16 => exact chkExOb_n9_16 | 17 => exact chkExOb_n9_17 | 18 => exact chkExOb_n9_18 | 19 => exact chkExOb_n9_19 | _ + 20 => omega))
    chkExSt_n9 chkExWg_n9
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkOrdOb_n9_0 | 1 => exact chkOrdOb_n9_1 | 2 => exact chkOrdOb_n9_2 | 3 => exact chkOrdOb_n9_3 | 4 => exact chkOrdOb_n9_4 | 5 => exact chkOrdOb_n9_5 | 6 => exact chkOrdOb_n9_6 | 7 => exact chkOrdOb_n9_7 | 8 => exact chkOrdOb_n9_8 | 9 => exact chkOrdOb_n9_9 | 10 => exact chkOrdOb_n9_10 | 11 => exact chkOrdOb_n9_11 | 12 => exact chkOrdOb_n9_12 | 13 => exact chkOrdOb_n9_13 | 14 => exact chkOrdOb_n9_14 | 15 => exact chkOrdOb_n9_15 | 16 => exact chkOrdOb_n9_16 | 17 => exact chkOrdOb_n9_17 | 18 => exact chkOrdOb_n9_18 | 19 => exact chkOrdOb_n9_19 | _ + 20 => omega))

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_d72bd7383c».DLF
