import DeepGEMM.sm90_bf16_gemm_impl.sm90_527e958456.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm90_bf16_gemm_impl.sm90_527e958456.Internal.DLF.Case_n1_spec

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

private theorem chkPart_n1 : aff_n1.checkPartition = true := by decide +kernel
private theorem chkWn_n1 : aff_n1.checkWellNumbered = true := by decide +kernel
private theorem chkEn_n1 : aff_n1.checkEnough = true := by decide +kernel
private theorem chkCs_n1 : aff_n1.checkCopySlots = true := by decide +kernel
private theorem chkGp_n1 : aff_n1.checkNoCircularWaitGrpProg = true := by decide +kernel
private theorem chkSt_n1 : checkPhaseSitePairs aff_n1.staticContribSites aff_n1.staticWaitSites = true := by decide +kernel
private theorem chkWg_n1 : checkPhaseSitePairs aff_n1.wgIssueSites aff_n1.wgWaitSites = true := by decide +kernel
private theorem chkNt_n1 : aff_n1.checkNoCircularWaitTail = true := by decide +kernel
private theorem chkExSt_n1 : aff_n1.staticContribSites.all (fun (o, _, _, _, _) => aff_n1.objects.any (·.objId == o)) = true := by decide +kernel
private theorem chkExWg_n1 : aff_n1.checkWgExact = true := by decide +kernel
private theorem chkExOb_n1_0 : (match aff_n1.objects[0]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_1 : (match aff_n1.objects[1]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_2 : (match aff_n1.objects[2]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_3 : (match aff_n1.objects[3]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_4 : (match aff_n1.objects[4]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_5 : (match aff_n1.objects[5]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_6 : (match aff_n1.objects[6]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_7 : (match aff_n1.objects[7]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_8 : (match aff_n1.objects[8]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_9 : (match aff_n1.objects[9]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_10 : (match aff_n1.objects[10]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_11 : (match aff_n1.objects[11]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_12 : (match aff_n1.objects[12]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_13 : (match aff_n1.objects[13]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_0 : (match aff_n1.objects[0]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_1 : (match aff_n1.objects[1]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_2 : (match aff_n1.objects[2]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_3 : (match aff_n1.objects[3]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_4 : (match aff_n1.objects[4]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_5 : (match aff_n1.objects[5]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_6 : (match aff_n1.objects[6]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_7 : (match aff_n1.objects[7]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_8 : (match aff_n1.objects[8]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_9 : (match aff_n1.objects[9]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_10 : (match aff_n1.objects[10]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_11 : (match aff_n1.objects[11]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_12 : (match aff_n1.objects[12]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_13 : (match aff_n1.objects[13]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
theorem chkAll_n1 : aff_n1.checkAll = true :=
  AffSpec.checkAll_of_split chkPart_n1 chkWn_n1 chkEn_n1 chkCs_n1 chkGp_n1 chkSt_n1 chkWg_n1 chkNt_n1
    (list_all_of_idx (n := 14) rfl (by intro i hi; match i with | 0 => exact chkExOb_n1_0 | 1 => exact chkExOb_n1_1 | 2 => exact chkExOb_n1_2 | 3 => exact chkExOb_n1_3 | 4 => exact chkExOb_n1_4 | 5 => exact chkExOb_n1_5 | 6 => exact chkExOb_n1_6 | 7 => exact chkExOb_n1_7 | 8 => exact chkExOb_n1_8 | 9 => exact chkExOb_n1_9 | 10 => exact chkExOb_n1_10 | 11 => exact chkExOb_n1_11 | 12 => exact chkExOb_n1_12 | 13 => exact chkExOb_n1_13 | _ + 14 => omega))
    chkExSt_n1 chkExWg_n1
    (list_all_of_idx (n := 14) rfl (by intro i hi; match i with | 0 => exact chkOrdOb_n1_0 | 1 => exact chkOrdOb_n1_1 | 2 => exact chkOrdOb_n1_2 | 3 => exact chkOrdOb_n1_3 | 4 => exact chkOrdOb_n1_4 | 5 => exact chkOrdOb_n1_5 | 6 => exact chkOrdOb_n1_6 | 7 => exact chkOrdOb_n1_7 | 8 => exact chkOrdOb_n1_8 | 9 => exact chkOrdOb_n1_9 | 10 => exact chkOrdOb_n1_10 | 11 => exact chkOrdOb_n1_11 | 12 => exact chkOrdOb_n1_12 | 13 => exact chkOrdOb_n1_13 | _ + 14 => omega))

end DeepGEMM.sm90_bf16_gemm_impl.«527e958456».DLF
