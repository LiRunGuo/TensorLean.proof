import DeepGEMM.sm90_bf16_gemm_impl.sm90_527e958456.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge
import DeepGEMM.sm90_bf16_gemm_impl.sm90_527e958456.Internal.DLF.Case_n2_spec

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

private theorem chkMatchHead_n2 : (!summary.dynamicCopyWg && summary.hasDynamicObjects && summary.ntid == aff_n2.ntid && dom_n2.tQ == 0 && dom_n2.tC == 1 && summary.groups.length == aff_n2.groups.length && unroll_n2.length == aff_n2.groups.length && base_n2.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) && shTop_n2.all isCtaUniformAtom && shLoop_n2.all noIter1 && (match extendAtoms dom_n2 tmapVals_n2 none 64 base_n2 shTop_n2 with | none => false | some atomsTop => atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2))) = true := by decide +kernel
private theorem chkMatchAt_n2 : (extendAtoms dom_n2 tmapVals_n2 none 64 base_n2 shTop_n2).isSome = true := by decide +kernel
private theorem chkMatchG_n2_0 : checkDlfMatchesGroupAt summary aff_n2 dom_n2 tmapVals_n2 base_n2 shTop_n2 shLoop_n2 unroll_n2 64 0 = true := by decide +kernel
private theorem chkMatchG_n2_1 : checkDlfMatchesGroupAt summary aff_n2 dom_n2 tmapVals_n2 base_n2 shTop_n2 shLoop_n2 unroll_n2 64 1 = true := by decide +kernel
private theorem chkMatchG_n2_2 : checkDlfMatchesGroupAt summary aff_n2 dom_n2 tmapVals_n2 base_n2 shTop_n2 shLoop_n2 unroll_n2 64 2 = true := by decide +kernel
private theorem chkMatchG_n2_3 : checkDlfMatchesGroupAt summary aff_n2 dom_n2 tmapVals_n2 base_n2 shTop_n2 shLoop_n2 unroll_n2 64 3 = true := by decide +kernel
private theorem chkMatchG_n2_4 : checkDlfMatchesGroupAt summary aff_n2 dom_n2 tmapVals_n2 base_n2 shTop_n2 shLoop_n2 unroll_n2 64 4 = true := by decide +kernel
private theorem chkMatchG_n2_5 : checkDlfMatchesGroupAt summary aff_n2 dom_n2 tmapVals_n2 base_n2 shTop_n2 shLoop_n2 unroll_n2 64 5 = true := by decide +kernel
private theorem chkMatchG_n2_6 : checkDlfMatchesGroupAt summary aff_n2 dom_n2 tmapVals_n2 base_n2 shTop_n2 shLoop_n2 unroll_n2 64 6 = true := by decide +kernel
private theorem chkMatchG_n2_7 : checkDlfMatchesGroupAt summary aff_n2 dom_n2 tmapVals_n2 base_n2 shTop_n2 shLoop_n2 unroll_n2 64 7 = true := by decide +kernel
private theorem chkMatchG_n2_8 : checkDlfMatchesGroupAt summary aff_n2 dom_n2 tmapVals_n2 base_n2 shTop_n2 shLoop_n2 unroll_n2 64 8 = true := by decide +kernel
private theorem chkMatchG_n2_9 : checkDlfMatchesGroupAt summary aff_n2 dom_n2 tmapVals_n2 base_n2 shTop_n2 shLoop_n2 unroll_n2 64 9 = true := by decide +kernel
private theorem chkMatchObs_n2 : (match extendAtoms dom_n2 tmapVals_n2 none 64 base_n2 shTop_n2 with | none => false | some atomsTop => checkObjectsMatchAff dom_n2 tmapVals_n2 64 atomsTop summary.objects aff_n2.objects) = true := by decide +kernel
theorem chkMatch_n2 :
    checkDlfMatchesAffSpec summary aff_n2 dom_n2 tmapVals_n2 base_n2 shTop_n2 shLoop_n2 unroll_n2 64 = true :=
  checkDlfMatchesAffSpec_of_split chkMatchHead_n2
    (checkDlfMatchesGroups_of_idx (n := 10) (by decide +kernel) chkMatchAt_n2 (by intro i hi; match i with | 0 => exact chkMatchG_n2_0 | 1 => exact chkMatchG_n2_1 | 2 => exact chkMatchG_n2_2 | 3 => exact chkMatchG_n2_3 | 4 => exact chkMatchG_n2_4 | 5 => exact chkMatchG_n2_5 | 6 => exact chkMatchG_n2_6 | 7 => exact chkMatchG_n2_7 | 8 => exact chkMatchG_n2_8 | 9 => exact chkMatchG_n2_9 | _ + 10 => omega))
    chkMatchObs_n2

end DeepGEMM.sm90_bf16_gemm_impl.«527e958456».DLF
