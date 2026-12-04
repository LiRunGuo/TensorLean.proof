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

private theorem chkMatchHead_n3 : (!summary.dynamicCopyWg && summary.hasDynamicObjects && summary.ntid == aff_n3.ntid && dom_n3.tQ == 0 && dom_n3.tC == 1 && summary.groups.length == aff_n3.groups.length && unroll_n3.length == aff_n3.groups.length && base_n3.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) && shTop_n3.all isCtaUniformAtom && shLoop_n3.all noIter1 && (match extendAtoms dom_n3 tmapVals_n3 none 64 base_n3 shTop_n3 with | none => false | some atomsTop => atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2))) = true := by decide +kernel
private theorem chkMatchAt_n3 : (extendAtoms dom_n3 tmapVals_n3 none 64 base_n3 shTop_n3).isSome = true := by decide +kernel
private theorem chkMatchG_n3_0 : checkDlfMatchesGroupAt summary aff_n3 dom_n3 tmapVals_n3 base_n3 shTop_n3 shLoop_n3 unroll_n3 64 0 = true := by decide +kernel
private theorem chkMatchG_n3_1 : checkDlfMatchesGroupAt summary aff_n3 dom_n3 tmapVals_n3 base_n3 shTop_n3 shLoop_n3 unroll_n3 64 1 = true := by decide +kernel
private theorem chkMatchG_n3_2 : checkDlfMatchesGroupAt summary aff_n3 dom_n3 tmapVals_n3 base_n3 shTop_n3 shLoop_n3 unroll_n3 64 2 = true := by decide +kernel
private theorem chkMatchG_n3_3 : checkDlfMatchesGroupAt summary aff_n3 dom_n3 tmapVals_n3 base_n3 shTop_n3 shLoop_n3 unroll_n3 64 3 = true := by decide +kernel
private theorem chkMatchG_n3_4 : checkDlfMatchesGroupAt summary aff_n3 dom_n3 tmapVals_n3 base_n3 shTop_n3 shLoop_n3 unroll_n3 64 4 = true := by decide +kernel
private theorem chkMatchG_n3_5 : checkDlfMatchesGroupAt summary aff_n3 dom_n3 tmapVals_n3 base_n3 shTop_n3 shLoop_n3 unroll_n3 64 5 = true := by decide +kernel
private theorem chkMatchG_n3_6 : checkDlfMatchesGroupAt summary aff_n3 dom_n3 tmapVals_n3 base_n3 shTop_n3 shLoop_n3 unroll_n3 64 6 = true := by decide +kernel
private theorem chkMatchG_n3_7 : checkDlfMatchesGroupAt summary aff_n3 dom_n3 tmapVals_n3 base_n3 shTop_n3 shLoop_n3 unroll_n3 64 7 = true := by decide +kernel
private theorem chkMatchG_n3_8 : checkDlfMatchesGroupAt summary aff_n3 dom_n3 tmapVals_n3 base_n3 shTop_n3 shLoop_n3 unroll_n3 64 8 = true := by decide +kernel
private theorem chkMatchG_n3_9 : checkDlfMatchesGroupAt summary aff_n3 dom_n3 tmapVals_n3 base_n3 shTop_n3 shLoop_n3 unroll_n3 64 9 = true := by decide +kernel
private theorem chkMatchObs_n3 : (match extendAtoms dom_n3 tmapVals_n3 none 64 base_n3 shTop_n3 with | none => false | some atomsTop => checkObjectsMatchAff dom_n3 tmapVals_n3 64 atomsTop summary.objects aff_n3.objects) = true := by decide +kernel
theorem chkMatch_n3 :
    checkDlfMatchesAffSpec summary aff_n3 dom_n3 tmapVals_n3 base_n3 shTop_n3 shLoop_n3 unroll_n3 64 = true :=
  checkDlfMatchesAffSpec_of_split chkMatchHead_n3
    (checkDlfMatchesGroups_of_idx (n := 10) (by decide +kernel) chkMatchAt_n3 (by intro i hi; match i with | 0 => exact chkMatchG_n3_0 | 1 => exact chkMatchG_n3_1 | 2 => exact chkMatchG_n3_2 | 3 => exact chkMatchG_n3_3 | 4 => exact chkMatchG_n3_4 | 5 => exact chkMatchG_n3_5 | 6 => exact chkMatchG_n3_6 | 7 => exact chkMatchG_n3_7 | 8 => exact chkMatchG_n3_8 | 9 => exact chkMatchG_n3_9 | _ + 10 => omega))
    chkMatchObs_n3

end DeepGEMM.sm90_bf16_gemm_impl.«527e958456».DLF
