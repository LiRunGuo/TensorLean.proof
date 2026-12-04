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

private theorem chkMatchHead_n1 : (!summary.dynamicCopyWg && summary.hasDynamicObjects && summary.ntid == aff_n1.ntid && dom_n1.tQ == 0 && dom_n1.tC == 1 && summary.groups.length == aff_n1.groups.length && unroll_n1.length == aff_n1.groups.length && base_n1.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) && shTop_n1.all isCtaUniformAtom && shLoop_n1.all noIter1 && (match extendAtoms dom_n1 tmapVals_n1 none 64 base_n1 shTop_n1 with | none => false | some atomsTop => atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2))) = true := by decide +kernel
private theorem chkMatchAt_n1 : (extendAtoms dom_n1 tmapVals_n1 none 64 base_n1 shTop_n1).isSome = true := by decide +kernel
private theorem chkMatchG_n1_0 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 0 = true := by decide +kernel
private theorem chkMatchG_n1_1 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 1 = true := by decide +kernel
private theorem chkMatchG_n1_2 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 2 = true := by decide +kernel
private theorem chkMatchG_n1_3 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 3 = true := by decide +kernel
private theorem chkMatchG_n1_4 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 4 = true := by decide +kernel
private theorem chkMatchG_n1_5 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 5 = true := by decide +kernel
private theorem chkMatchG_n1_6 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 6 = true := by decide +kernel
private theorem chkMatchG_n1_7 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 7 = true := by decide +kernel
private theorem chkMatchG_n1_8 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 8 = true := by decide +kernel
private theorem chkMatchG_n1_9 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 9 = true := by decide +kernel
private theorem chkMatchObs_n1 : (match extendAtoms dom_n1 tmapVals_n1 none 64 base_n1 shTop_n1 with | none => false | some atomsTop => checkObjectsMatchAff dom_n1 tmapVals_n1 64 atomsTop summary.objects aff_n1.objects) = true := by decide +kernel
theorem chkMatch_n1 :
    checkDlfMatchesAffSpec summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 = true :=
  checkDlfMatchesAffSpec_of_split chkMatchHead_n1
    (checkDlfMatchesGroups_of_idx (n := 10) (by decide +kernel) chkMatchAt_n1 (by intro i hi; match i with | 0 => exact chkMatchG_n1_0 | 1 => exact chkMatchG_n1_1 | 2 => exact chkMatchG_n1_2 | 3 => exact chkMatchG_n1_3 | 4 => exact chkMatchG_n1_4 | 5 => exact chkMatchG_n1_5 | 6 => exact chkMatchG_n1_6 | 7 => exact chkMatchG_n1_7 | 8 => exact chkMatchG_n1_8 | 9 => exact chkMatchG_n1_9 | _ + 10 => omega))
    chkMatchObs_n1

end DeepGEMM.sm90_bf16_gemm_impl.«527e958456».DLF
