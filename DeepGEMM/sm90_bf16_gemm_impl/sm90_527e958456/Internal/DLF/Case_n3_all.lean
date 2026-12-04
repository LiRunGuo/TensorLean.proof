import DeepGEMM.sm90_bf16_gemm_impl.sm90_527e958456.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm90_bf16_gemm_impl.sm90_527e958456.Internal.DLF.Case_n3_spec

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN9deep_gemm19sm90_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj4ELj128ELj128ELj64ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE1ELb0EN7cutlass10bfloat16_tEEEvPijjj14CUtensorMap_stS8_S8_

namespace DeepGEMM.sm90_bf16_gemm_impl.«527e958456».DLF

private theorem chkPart_n3 : aff_n3.checkPartition = true := by decide +kernel
private theorem chkWn_n3 : aff_n3.checkWellNumbered = true := by decide +kernel
private theorem chkEn_n3 : aff_n3.checkEnough = true := by decide +kernel
private theorem chkCs_n3 : aff_n3.checkCopySlots = true := by decide +kernel
private theorem chkGp_n3 : aff_n3.checkNoCircularWaitGrpProg = true := by decide +kernel
private theorem chkSt_n3 : checkPhaseSitePairs aff_n3.staticContribSites aff_n3.staticWaitSites = true := by decide +kernel
private theorem chkWg_n3 : checkPhaseSitePairs aff_n3.wgIssueSites aff_n3.wgWaitSites = true := by decide +kernel
private theorem chkNt_n3 : aff_n3.checkNoCircularWaitTail = true := by decide +kernel
private theorem chkExSt_n3 : aff_n3.staticContribSites.all (fun (o, _, _, _, _) => aff_n3.objects.any (·.objId == o)) = true := by decide +kernel
private theorem chkExWg_n3 : aff_n3.checkWgExact = true := by decide +kernel
private theorem chkExOb_n3_0 : (match aff_n3.objects[0]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_1 : (match aff_n3.objects[1]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_2 : (match aff_n3.objects[2]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_3 : (match aff_n3.objects[3]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_4 : (match aff_n3.objects[4]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_5 : (match aff_n3.objects[5]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_6 : (match aff_n3.objects[6]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_7 : (match aff_n3.objects[7]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_8 : (match aff_n3.objects[8]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_9 : (match aff_n3.objects[9]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_10 : (match aff_n3.objects[10]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_11 : (match aff_n3.objects[11]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_12 : (match aff_n3.objects[12]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n3_13 : (match aff_n3.objects[13]? with | some ob => aff_n3.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_0 : (match aff_n3.objects[0]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_1 : (match aff_n3.objects[1]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_2 : (match aff_n3.objects[2]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_3 : (match aff_n3.objects[3]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_4 : (match aff_n3.objects[4]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_5 : (match aff_n3.objects[5]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_6 : (match aff_n3.objects[6]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_7 : (match aff_n3.objects[7]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_8 : (match aff_n3.objects[8]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_9 : (match aff_n3.objects[9]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_10 : (match aff_n3.objects[10]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_11 : (match aff_n3.objects[11]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_12 : (match aff_n3.objects[12]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n3_13 : (match aff_n3.objects[13]? with | some ob => aff_n3.checkObjOrderRule ob | none => true) = true := by decide +kernel
theorem chkAll_n3 : aff_n3.checkAll = true :=
  AffSpec.checkAll_of_split chkPart_n3 chkWn_n3 chkEn_n3 chkCs_n3 chkGp_n3 chkSt_n3 chkWg_n3 chkNt_n3
    (list_all_of_idx (n := 14) rfl (by intro i hi; match i with | 0 => exact chkExOb_n3_0 | 1 => exact chkExOb_n3_1 | 2 => exact chkExOb_n3_2 | 3 => exact chkExOb_n3_3 | 4 => exact chkExOb_n3_4 | 5 => exact chkExOb_n3_5 | 6 => exact chkExOb_n3_6 | 7 => exact chkExOb_n3_7 | 8 => exact chkExOb_n3_8 | 9 => exact chkExOb_n3_9 | 10 => exact chkExOb_n3_10 | 11 => exact chkExOb_n3_11 | 12 => exact chkExOb_n3_12 | 13 => exact chkExOb_n3_13 | _ + 14 => omega))
    chkExSt_n3 chkExWg_n3
    (list_all_of_idx (n := 14) rfl (by intro i hi; match i with | 0 => exact chkOrdOb_n3_0 | 1 => exact chkOrdOb_n3_1 | 2 => exact chkOrdOb_n3_2 | 3 => exact chkOrdOb_n3_3 | 4 => exact chkOrdOb_n3_4 | 5 => exact chkOrdOb_n3_5 | 6 => exact chkOrdOb_n3_6 | 7 => exact chkOrdOb_n3_7 | 8 => exact chkOrdOb_n3_8 | 9 => exact chkOrdOb_n3_9 | 10 => exact chkOrdOb_n3_10 | 11 => exact chkOrdOb_n3_11 | 12 => exact chkOrdOb_n3_12 | 13 => exact chkOrdOb_n3_13 | _ + 14 => omega))

end DeepGEMM.sm90_bf16_gemm_impl.«527e958456».DLF
