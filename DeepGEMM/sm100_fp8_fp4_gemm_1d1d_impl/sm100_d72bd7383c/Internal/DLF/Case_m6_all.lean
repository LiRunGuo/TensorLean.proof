import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Case_m6_spec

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

private theorem chkPart_m6 : aff_m6.checkPartition = true := by native_decide
private theorem chkWn_m6 : aff_m6.checkWellNumbered = true := by native_decide
private theorem chkEn_m6 : aff_m6.checkEnough = true := by native_decide
private theorem chkCs_m6 : aff_m6.checkCopySlots = true := by native_decide
private theorem chkGp_m6 : aff_m6.checkNoCircularWaitGrpProg = true := by native_decide
private theorem chkSt_m6 : checkPhaseSitePairs aff_m6.staticContribSites aff_m6.staticWaitSites = true := by native_decide
private theorem chkWg_m6 : checkPhaseSitePairs aff_m6.wgIssueSites aff_m6.wgWaitSites = true := by native_decide
private theorem chkNt_m6 : aff_m6.checkNoCircularWaitTail = true := by native_decide
private theorem chkExSt_m6 : aff_m6.staticContribSites.all (fun (o, _, _, _, _) => aff_m6.objects.any (·.objId == o)) = true := by native_decide
private theorem chkExWg_m6 : aff_m6.checkWgExact = true := by native_decide
private theorem chkExOb_m6_0 : (match aff_m6.objects[0]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_1 : (match aff_m6.objects[1]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_2 : (match aff_m6.objects[2]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_3 : (match aff_m6.objects[3]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_4 : (match aff_m6.objects[4]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_5 : (match aff_m6.objects[5]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_6 : (match aff_m6.objects[6]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_7 : (match aff_m6.objects[7]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_8 : (match aff_m6.objects[8]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_9 : (match aff_m6.objects[9]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_10 : (match aff_m6.objects[10]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_11 : (match aff_m6.objects[11]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_12 : (match aff_m6.objects[12]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_13 : (match aff_m6.objects[13]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_14 : (match aff_m6.objects[14]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_15 : (match aff_m6.objects[15]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_16 : (match aff_m6.objects[16]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_17 : (match aff_m6.objects[17]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_18 : (match aff_m6.objects[18]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_m6_19 : (match aff_m6.objects[19]? with | some ob => aff_m6.checkObjExact ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_0 : (match aff_m6.objects[0]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_1 : (match aff_m6.objects[1]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_2 : (match aff_m6.objects[2]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_3 : (match aff_m6.objects[3]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_4 : (match aff_m6.objects[4]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_5 : (match aff_m6.objects[5]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_6 : (match aff_m6.objects[6]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_7 : (match aff_m6.objects[7]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_8 : (match aff_m6.objects[8]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_9 : (match aff_m6.objects[9]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_10 : (match aff_m6.objects[10]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_11 : (match aff_m6.objects[11]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_12 : (match aff_m6.objects[12]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_13 : (match aff_m6.objects[13]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_14 : (match aff_m6.objects[14]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_15 : (match aff_m6.objects[15]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_16 : (match aff_m6.objects[16]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_17 : (match aff_m6.objects[17]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_18 : (match aff_m6.objects[18]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_m6_19 : (match aff_m6.objects[19]? with | some ob => aff_m6.checkObjOrderRule ob | none => true) = true := by native_decide
theorem chkAll_m6 : aff_m6.checkAll = true :=
  AffSpec.checkAll_of_split chkPart_m6 chkWn_m6 chkEn_m6 chkCs_m6 chkGp_m6 chkSt_m6 chkWg_m6 chkNt_m6
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkExOb_m6_0 | 1 => exact chkExOb_m6_1 | 2 => exact chkExOb_m6_2 | 3 => exact chkExOb_m6_3 | 4 => exact chkExOb_m6_4 | 5 => exact chkExOb_m6_5 | 6 => exact chkExOb_m6_6 | 7 => exact chkExOb_m6_7 | 8 => exact chkExOb_m6_8 | 9 => exact chkExOb_m6_9 | 10 => exact chkExOb_m6_10 | 11 => exact chkExOb_m6_11 | 12 => exact chkExOb_m6_12 | 13 => exact chkExOb_m6_13 | 14 => exact chkExOb_m6_14 | 15 => exact chkExOb_m6_15 | 16 => exact chkExOb_m6_16 | 17 => exact chkExOb_m6_17 | 18 => exact chkExOb_m6_18 | 19 => exact chkExOb_m6_19 | _ + 20 => omega))
    chkExSt_m6 chkExWg_m6
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkOrdOb_m6_0 | 1 => exact chkOrdOb_m6_1 | 2 => exact chkOrdOb_m6_2 | 3 => exact chkOrdOb_m6_3 | 4 => exact chkOrdOb_m6_4 | 5 => exact chkOrdOb_m6_5 | 6 => exact chkOrdOb_m6_6 | 7 => exact chkOrdOb_m6_7 | 8 => exact chkOrdOb_m6_8 | 9 => exact chkOrdOb_m6_9 | 10 => exact chkOrdOb_m6_10 | 11 => exact chkOrdOb_m6_11 | 12 => exact chkOrdOb_m6_12 | 13 => exact chkOrdOb_m6_13 | 14 => exact chkOrdOb_m6_14 | 15 => exact chkOrdOb_m6_15 | 16 => exact chkOrdOb_m6_16 | 17 => exact chkOrdOb_m6_17 | 18 => exact chkOrdOb_m6_18 | 19 => exact chkOrdOb_m6_19 | _ + 20 => omega))

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_d72bd7383c».DLF
