import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_n13_spec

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

private theorem chkPart_n13 : aff_n13.checkPartition = true := by native_decide
private theorem chkWn_n13 : aff_n13.checkWellNumbered = true := by native_decide
private theorem chkEn_n13 : aff_n13.checkEnough = true := by native_decide
private theorem chkCs_n13 : aff_n13.checkCopySlots = true := by native_decide
private theorem chkGp_n13 : aff_n13.checkNoCircularWaitGrpProg = true := by native_decide
private theorem chkSt_n13 : checkPhaseSitePairs aff_n13.staticContribSites aff_n13.staticWaitSites = true := by native_decide
private theorem chkWg_n13 : checkPhaseSitePairs aff_n13.wgIssueSites aff_n13.wgWaitSites = true := by native_decide
private theorem chkNt_n13 : aff_n13.checkNoCircularWaitTail = true := by native_decide
private theorem chkExSt_n13 : aff_n13.staticContribSites.all (fun (o, _, _, _, _) => aff_n13.objects.any (·.objId == o)) = true := by native_decide
private theorem chkExWg_n13 : aff_n13.checkWgExact = true := by native_decide
private theorem chkExOb_n13_0 : (match aff_n13.objects[0]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_1 : (match aff_n13.objects[1]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_2 : (match aff_n13.objects[2]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_3 : (match aff_n13.objects[3]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_4 : (match aff_n13.objects[4]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_5 : (match aff_n13.objects[5]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_6 : (match aff_n13.objects[6]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_7 : (match aff_n13.objects[7]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_8 : (match aff_n13.objects[8]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_9 : (match aff_n13.objects[9]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_10 : (match aff_n13.objects[10]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_11 : (match aff_n13.objects[11]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_12 : (match aff_n13.objects[12]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_13 : (match aff_n13.objects[13]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_14 : (match aff_n13.objects[14]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_15 : (match aff_n13.objects[15]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_16 : (match aff_n13.objects[16]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_17 : (match aff_n13.objects[17]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_18 : (match aff_n13.objects[18]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n13_19 : (match aff_n13.objects[19]? with | some ob => aff_n13.checkObjExact ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_0 : (match aff_n13.objects[0]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_1 : (match aff_n13.objects[1]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_2 : (match aff_n13.objects[2]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_3 : (match aff_n13.objects[3]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_4 : (match aff_n13.objects[4]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_5 : (match aff_n13.objects[5]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_6 : (match aff_n13.objects[6]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_7 : (match aff_n13.objects[7]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_8 : (match aff_n13.objects[8]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_9 : (match aff_n13.objects[9]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_10 : (match aff_n13.objects[10]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_11 : (match aff_n13.objects[11]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_12 : (match aff_n13.objects[12]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_13 : (match aff_n13.objects[13]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_14 : (match aff_n13.objects[14]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_15 : (match aff_n13.objects[15]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_16 : (match aff_n13.objects[16]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_17 : (match aff_n13.objects[17]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_18 : (match aff_n13.objects[18]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n13_19 : (match aff_n13.objects[19]? with | some ob => aff_n13.checkObjOrderRule ob | none => true) = true := by native_decide
theorem chkAll_n13 : aff_n13.checkAll = true :=
  AffSpec.checkAll_of_split chkPart_n13 chkWn_n13 chkEn_n13 chkCs_n13 chkGp_n13 chkSt_n13 chkWg_n13 chkNt_n13
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkExOb_n13_0 | 1 => exact chkExOb_n13_1 | 2 => exact chkExOb_n13_2 | 3 => exact chkExOb_n13_3 | 4 => exact chkExOb_n13_4 | 5 => exact chkExOb_n13_5 | 6 => exact chkExOb_n13_6 | 7 => exact chkExOb_n13_7 | 8 => exact chkExOb_n13_8 | 9 => exact chkExOb_n13_9 | 10 => exact chkExOb_n13_10 | 11 => exact chkExOb_n13_11 | 12 => exact chkExOb_n13_12 | 13 => exact chkExOb_n13_13 | 14 => exact chkExOb_n13_14 | 15 => exact chkExOb_n13_15 | 16 => exact chkExOb_n13_16 | 17 => exact chkExOb_n13_17 | 18 => exact chkExOb_n13_18 | 19 => exact chkExOb_n13_19 | _ + 20 => omega))
    chkExSt_n13 chkExWg_n13
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkOrdOb_n13_0 | 1 => exact chkOrdOb_n13_1 | 2 => exact chkOrdOb_n13_2 | 3 => exact chkOrdOb_n13_3 | 4 => exact chkOrdOb_n13_4 | 5 => exact chkOrdOb_n13_5 | 6 => exact chkOrdOb_n13_6 | 7 => exact chkOrdOb_n13_7 | 8 => exact chkOrdOb_n13_8 | 9 => exact chkOrdOb_n13_9 | 10 => exact chkOrdOb_n13_10 | 11 => exact chkOrdOb_n13_11 | 12 => exact chkOrdOb_n13_12 | 13 => exact chkOrdOb_n13_13 | 14 => exact chkOrdOb_n13_14 | 15 => exact chkOrdOb_n13_15 | 16 => exact chkOrdOb_n13_16 | 17 => exact chkOrdOb_n13_17 | 18 => exact chkOrdOb_n13_18 | 19 => exact chkOrdOb_n13_19 | _ + 20 => omega))

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_d72bd7383c».DLF
