import DeepGEMM.sm90_bf16_gemm_impl.sm90_527e958456.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm90_bf16_gemm_impl.sm90_527e958456.Internal.DLF.Case_m0_spec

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

private theorem chkPart_m0 : aff_m0.checkPartition = true := by decide +kernel
private theorem chkWn_m0 : aff_m0.checkWellNumbered = true := by decide +kernel
private theorem chkEn_m0 : aff_m0.checkEnough = true := by decide +kernel
private theorem chkCs_m0 : aff_m0.checkCopySlots = true := by decide +kernel
private theorem chkGp_m0 : aff_m0.checkNoCircularWaitGrpProg = true := by decide +kernel
private theorem chkSt_m0 : checkPhaseSitePairs aff_m0.staticContribSites aff_m0.staticWaitSites = true := by decide +kernel
private theorem chkWg_m0 : checkPhaseSitePairs aff_m0.wgIssueSites aff_m0.wgWaitSites = true := by decide +kernel
private theorem chkNt_m0 : aff_m0.checkNoCircularWaitTail = true := by decide +kernel
private theorem chkExSt_m0 : aff_m0.staticContribSites.all (fun (o, _, _, _, _) => aff_m0.objects.any (·.objId == o)) = true := by decide +kernel
private theorem chkExWg_m0 : aff_m0.checkWgExact = true := by decide +kernel
private theorem chkExOb_m0_0 : (match aff_m0.objects[0]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_1 : (match aff_m0.objects[1]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_2 : (match aff_m0.objects[2]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_3 : (match aff_m0.objects[3]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_4 : (match aff_m0.objects[4]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_5 : (match aff_m0.objects[5]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_6 : (match aff_m0.objects[6]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_7 : (match aff_m0.objects[7]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_8 : (match aff_m0.objects[8]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_9 : (match aff_m0.objects[9]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_10 : (match aff_m0.objects[10]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_11 : (match aff_m0.objects[11]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_12 : (match aff_m0.objects[12]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_m0_13 : (match aff_m0.objects[13]? with | some ob => aff_m0.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_0 : (match aff_m0.objects[0]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_1 : (match aff_m0.objects[1]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_2 : (match aff_m0.objects[2]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_3 : (match aff_m0.objects[3]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_4 : (match aff_m0.objects[4]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_5 : (match aff_m0.objects[5]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_6 : (match aff_m0.objects[6]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_7 : (match aff_m0.objects[7]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_8 : (match aff_m0.objects[8]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_9 : (match aff_m0.objects[9]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_10 : (match aff_m0.objects[10]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_11 : (match aff_m0.objects[11]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_12 : (match aff_m0.objects[12]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_m0_13 : (match aff_m0.objects[13]? with | some ob => aff_m0.checkObjOrderRule ob | none => true) = true := by decide +kernel
theorem chkAll_m0 : aff_m0.checkAll = true :=
  AffSpec.checkAll_of_split chkPart_m0 chkWn_m0 chkEn_m0 chkCs_m0 chkGp_m0 chkSt_m0 chkWg_m0 chkNt_m0
    (list_all_of_idx (n := 14) rfl (by intro i hi; match i with | 0 => exact chkExOb_m0_0 | 1 => exact chkExOb_m0_1 | 2 => exact chkExOb_m0_2 | 3 => exact chkExOb_m0_3 | 4 => exact chkExOb_m0_4 | 5 => exact chkExOb_m0_5 | 6 => exact chkExOb_m0_6 | 7 => exact chkExOb_m0_7 | 8 => exact chkExOb_m0_8 | 9 => exact chkExOb_m0_9 | 10 => exact chkExOb_m0_10 | 11 => exact chkExOb_m0_11 | 12 => exact chkExOb_m0_12 | 13 => exact chkExOb_m0_13 | _ + 14 => omega))
    chkExSt_m0 chkExWg_m0
    (list_all_of_idx (n := 14) rfl (by intro i hi; match i with | 0 => exact chkOrdOb_m0_0 | 1 => exact chkOrdOb_m0_1 | 2 => exact chkOrdOb_m0_2 | 3 => exact chkOrdOb_m0_3 | 4 => exact chkOrdOb_m0_4 | 5 => exact chkOrdOb_m0_5 | 6 => exact chkOrdOb_m0_6 | 7 => exact chkOrdOb_m0_7 | 8 => exact chkOrdOb_m0_8 | 9 => exact chkOrdOb_m0_9 | 10 => exact chkOrdOb_m0_10 | 11 => exact chkOrdOb_m0_11 | 12 => exact chkOrdOb_m0_12 | 13 => exact chkOrdOb_m0_13 | _ + 14 => omega))

end DeepGEMM.sm90_bf16_gemm_impl.«527e958456».DLF
