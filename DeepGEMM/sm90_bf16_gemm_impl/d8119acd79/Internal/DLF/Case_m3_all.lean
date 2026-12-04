import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm90_bf16_gemm_impl.d8119acd79.Internal.DLF.Case_m3_spec

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN9deep_gemm19sm90_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj64ELj128ELj128ELj0ELj5ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0ELb1EfEEvPijjj14CUtensorMap_stS6_S6_

namespace DeepGEMM.sm90_bf16_gemm_impl.«d8119acd79».DLF

private theorem chkPart_m3 : aff_m3.checkPartition = true := by decide +kernel
private theorem chkWn_m3 : aff_m3.checkWellNumbered = true := by decide +kernel
private theorem chkEn_m3 : aff_m3.checkEnough = true := by decide +kernel
private theorem chkCs_m3 : aff_m3.checkCopySlots = true := by decide +kernel
private theorem chkGp_m3 : aff_m3.checkNoCircularWaitGrpProg = true := by decide +kernel
private theorem chkSt_m3 : checkPhaseSitePairs aff_m3.staticContribSites aff_m3.staticWaitSites = true := by decide +kernel
private theorem chkWg_m3 : checkPhaseSitePairs aff_m3.wgIssueSites aff_m3.wgWaitSites = true := by decide +kernel
private theorem chkNt_m3 : aff_m3.checkNoCircularWaitTail = true := by decide +kernel
private theorem chkExSt_m3 : aff_m3.staticContribSites.all (fun (o, _, _, _, _) => aff_m3.objects.any (·.objId == o)) = true := by decide +kernel
private theorem chkExWg_m3 : aff_m3.checkWgExact = true := by decide +kernel
private theorem chkExOb_m3_0 : (match aff_m3.objects[0]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m3_1 : (match aff_m3.objects[1]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m3_2 : (match aff_m3.objects[2]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m3_3 : (match aff_m3.objects[3]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m3_4 : (match aff_m3.objects[4]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m3_5 : (match aff_m3.objects[5]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m3_6 : (match aff_m3.objects[6]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m3_7 : (match aff_m3.objects[7]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m3_8 : (match aff_m3.objects[8]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m3_9 : (match aff_m3.objects[9]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m3_10 : (match aff_m3.objects[10]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m3_11 : (match aff_m3.objects[11]? with | some ob => aff_m3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_0 : (match aff_m3.objects[0]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_1 : (match aff_m3.objects[1]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_2 : (match aff_m3.objects[2]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_3 : (match aff_m3.objects[3]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_4 : (match aff_m3.objects[4]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_5 : (match aff_m3.objects[5]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_6 : (match aff_m3.objects[6]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_7 : (match aff_m3.objects[7]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_8 : (match aff_m3.objects[8]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_9 : (match aff_m3.objects[9]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_10 : (match aff_m3.objects[10]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m3_11 : (match aff_m3.objects[11]? with | some ob => aff_m3.checkObjOrderRule ob | none => true) = true := by decide +kernel
theorem chkAll_m3 : aff_m3.checkAll = true :=
  AffSpec.checkAll_of_split chkPart_m3 chkWn_m3 chkEn_m3 chkCs_m3 chkGp_m3 chkSt_m3 chkWg_m3 chkNt_m3
    (list_all_of_idx (n := 12) rfl (by intro i hi; match i with | 0 => exact chkExOb_m3_0 | 1 => exact chkExOb_m3_1 | 2 => exact chkExOb_m3_2 | 3 => exact chkExOb_m3_3 | 4 => exact chkExOb_m3_4 | 5 => exact chkExOb_m3_5 | 6 => exact chkExOb_m3_6 | 7 => exact chkExOb_m3_7 | 8 => exact chkExOb_m3_8 | 9 => exact chkExOb_m3_9 | 10 => exact chkExOb_m3_10 | 11 => exact chkExOb_m3_11 | _ + 12 => omega))
    chkExSt_m3 chkExWg_m3
    (list_all_of_idx (n := 12) rfl (by intro i hi; match i with | 0 => exact chkOrdOb_m3_0 | 1 => exact chkOrdOb_m3_1 | 2 => exact chkOrdOb_m3_2 | 3 => exact chkOrdOb_m3_3 | 4 => exact chkOrdOb_m3_4 | 5 => exact chkOrdOb_m3_5 | 6 => exact chkOrdOb_m3_6 | 7 => exact chkOrdOb_m3_7 | 8 => exact chkOrdOb_m3_8 | 9 => exact chkOrdOb_m3_9 | 10 => exact chkOrdOb_m3_10 | 11 => exact chkOrdOb_m3_11 | _ + 12 => omega))

end DeepGEMM.sm90_bf16_gemm_impl.«d8119acd79».DLF
