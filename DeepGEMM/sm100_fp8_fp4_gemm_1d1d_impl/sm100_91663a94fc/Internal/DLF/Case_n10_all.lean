import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Internal.DLF.Case_n10_spec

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

private theorem chkPart_n10 : aff_n10.checkPartition = true := by native_decide
private theorem chkWn_n10 : aff_n10.checkWellNumbered = true := by native_decide
private theorem chkEn_n10 : aff_n10.checkEnough = true := by native_decide
private theorem chkCs_n10 : aff_n10.checkCopySlots = true := by native_decide
private theorem chkGp_n10 : aff_n10.checkNoCircularWaitGrpProg = true := by native_decide
private theorem chkSt_n10 : checkPhaseSitePairs aff_n10.staticContribSites aff_n10.staticWaitSites = true := by native_decide
private theorem chkWg_n10 : checkPhaseSitePairs aff_n10.wgIssueSites aff_n10.wgWaitSites = true := by native_decide
private theorem chkNt_n10 : aff_n10.checkNoCircularWaitTail = true := by native_decide
private theorem chkExSt_n10 : aff_n10.staticContribSites.all (fun (o, _, _, _, _) => aff_n10.objects.any (·.objId == o)) = true := by native_decide
private theorem chkExWg_n10 : aff_n10.checkWgExact = true := by native_decide
private theorem chkExOb_n10_0 : (match aff_n10.objects[0]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_1 : (match aff_n10.objects[1]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_2 : (match aff_n10.objects[2]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_3 : (match aff_n10.objects[3]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_4 : (match aff_n10.objects[4]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_5 : (match aff_n10.objects[5]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_6 : (match aff_n10.objects[6]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_7 : (match aff_n10.objects[7]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_8 : (match aff_n10.objects[8]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_9 : (match aff_n10.objects[9]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_10 : (match aff_n10.objects[10]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_11 : (match aff_n10.objects[11]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_12 : (match aff_n10.objects[12]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_13 : (match aff_n10.objects[13]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_14 : (match aff_n10.objects[14]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_15 : (match aff_n10.objects[15]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_16 : (match aff_n10.objects[16]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_17 : (match aff_n10.objects[17]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_18 : (match aff_n10.objects[18]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkExOb_n10_19 : (match aff_n10.objects[19]? with | some ob => aff_n10.checkObjExact ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_0 : (match aff_n10.objects[0]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_1 : (match aff_n10.objects[1]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_2 : (match aff_n10.objects[2]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_3 : (match aff_n10.objects[3]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_4 : (match aff_n10.objects[4]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_5 : (match aff_n10.objects[5]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_6 : (match aff_n10.objects[6]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_7 : (match aff_n10.objects[7]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_8 : (match aff_n10.objects[8]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_9 : (match aff_n10.objects[9]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_10 : (match aff_n10.objects[10]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_11 : (match aff_n10.objects[11]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_12 : (match aff_n10.objects[12]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_13 : (match aff_n10.objects[13]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_14 : (match aff_n10.objects[14]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_15 : (match aff_n10.objects[15]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_16 : (match aff_n10.objects[16]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_17 : (match aff_n10.objects[17]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_18 : (match aff_n10.objects[18]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
private theorem chkOrdOb_n10_19 : (match aff_n10.objects[19]? with | some ob => aff_n10.checkObjOrderRule ob | none => true) = true := by native_decide
theorem chkAll_n10 : aff_n10.checkAll = true :=
  AffSpec.checkAll_of_split chkPart_n10 chkWn_n10 chkEn_n10 chkCs_n10 chkGp_n10 chkSt_n10 chkWg_n10 chkNt_n10
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkExOb_n10_0 | 1 => exact chkExOb_n10_1 | 2 => exact chkExOb_n10_2 | 3 => exact chkExOb_n10_3 | 4 => exact chkExOb_n10_4 | 5 => exact chkExOb_n10_5 | 6 => exact chkExOb_n10_6 | 7 => exact chkExOb_n10_7 | 8 => exact chkExOb_n10_8 | 9 => exact chkExOb_n10_9 | 10 => exact chkExOb_n10_10 | 11 => exact chkExOb_n10_11 | 12 => exact chkExOb_n10_12 | 13 => exact chkExOb_n10_13 | 14 => exact chkExOb_n10_14 | 15 => exact chkExOb_n10_15 | 16 => exact chkExOb_n10_16 | 17 => exact chkExOb_n10_17 | 18 => exact chkExOb_n10_18 | 19 => exact chkExOb_n10_19 | _ + 20 => omega))
    chkExSt_n10 chkExWg_n10
    (list_all_of_idx (n := 20) rfl (by intro i hi; match i with | 0 => exact chkOrdOb_n10_0 | 1 => exact chkOrdOb_n10_1 | 2 => exact chkOrdOb_n10_2 | 3 => exact chkOrdOb_n10_3 | 4 => exact chkOrdOb_n10_4 | 5 => exact chkOrdOb_n10_5 | 6 => exact chkOrdOb_n10_6 | 7 => exact chkOrdOb_n10_7 | 8 => exact chkOrdOb_n10_8 | 9 => exact chkOrdOb_n10_9 | 10 => exact chkOrdOb_n10_10 | 11 => exact chkOrdOb_n10_11 | 12 => exact chkOrdOb_n10_12 | 13 => exact chkOrdOb_n10_13 | 14 => exact chkOrdOb_n10_14 | 15 => exact chkOrdOb_n10_15 | 16 => exact chkOrdOb_n10_16 | 17 => exact chkOrdOb_n10_17 | 18 => exact chkOrdOb_n10_18 | 19 => exact chkOrdOb_n10_19 | _ + 20 => omega))

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.«sm100_91663a94fc».DLF
