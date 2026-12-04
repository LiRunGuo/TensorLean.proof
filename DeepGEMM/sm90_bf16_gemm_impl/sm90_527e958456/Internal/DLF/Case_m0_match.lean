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

private theorem chkMatchHead_m0 : (!summary.dynamicCopyWg && summary.hasDynamicObjects && summary.ntid == aff_m0.ntid && dom_m0.tQ == 0 && dom_m0.tC == 1 && summary.groups.length == aff_m0.groups.length && unroll_m0.length == aff_m0.groups.length && base_m0.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) && shTop_m0.all isCtaUniformAtom && shLoop_m0.all noIter1 && (match extendAtoms dom_m0 tmapVals_m0 none 64 base_m0 shTop_m0 with | none => false | some atomsTop => atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2))) = true := by decide +kernel
private theorem chkMatchAt_m0 : (extendAtoms dom_m0 tmapVals_m0 none 64 base_m0 shTop_m0).isSome = true := by decide +kernel
private theorem chkMatchG_m0_0 : checkDlfMatchesGroupAt summary aff_m0 dom_m0 tmapVals_m0 base_m0 shTop_m0 shLoop_m0 unroll_m0 64 0 = true := by decide +kernel
private theorem chkMatchG_m0_1 : checkDlfMatchesGroupAt summary aff_m0 dom_m0 tmapVals_m0 base_m0 shTop_m0 shLoop_m0 unroll_m0 64 1 = true := by decide +kernel
private theorem chkMatchG_m0_2 : checkDlfMatchesGroupAt summary aff_m0 dom_m0 tmapVals_m0 base_m0 shTop_m0 shLoop_m0 unroll_m0 64 2 = true := by decide +kernel
private theorem chkMatchG_m0_3 : checkDlfMatchesGroupAt summary aff_m0 dom_m0 tmapVals_m0 base_m0 shTop_m0 shLoop_m0 unroll_m0 64 3 = true := by decide +kernel
private theorem chkMatchG_m0_4 : checkDlfMatchesGroupAt summary aff_m0 dom_m0 tmapVals_m0 base_m0 shTop_m0 shLoop_m0 unroll_m0 64 4 = true := by decide +kernel
private theorem chkMatchG_m0_5 : checkDlfMatchesGroupAt summary aff_m0 dom_m0 tmapVals_m0 base_m0 shTop_m0 shLoop_m0 unroll_m0 64 5 = true := by decide +kernel
private theorem chkMatchG_m0_6 : checkDlfMatchesGroupAt summary aff_m0 dom_m0 tmapVals_m0 base_m0 shTop_m0 shLoop_m0 unroll_m0 64 6 = true := by decide +kernel
private theorem chkMatchG_m0_7 : checkDlfMatchesGroupAt summary aff_m0 dom_m0 tmapVals_m0 base_m0 shTop_m0 shLoop_m0 unroll_m0 64 7 = true := by decide +kernel
private theorem chkMatchG_m0_8 : checkDlfMatchesGroupAt summary aff_m0 dom_m0 tmapVals_m0 base_m0 shTop_m0 shLoop_m0 unroll_m0 64 8 = true := by decide +kernel
private theorem chkMatchG_m0_9 : checkDlfMatchesGroupAt summary aff_m0 dom_m0 tmapVals_m0 base_m0 shTop_m0 shLoop_m0 unroll_m0 64 9 = true := by decide +kernel
private theorem chkMatchObs_m0 : (match extendAtoms dom_m0 tmapVals_m0 none 64 base_m0 shTop_m0 with | none => false | some atomsTop => checkObjectsMatchAff dom_m0 tmapVals_m0 64 atomsTop summary.objects aff_m0.objects) = true := by decide +kernel
theorem chkMatch_m0 :
    checkDlfMatchesAffSpec summary aff_m0 dom_m0 tmapVals_m0 base_m0 shTop_m0 shLoop_m0 unroll_m0 64 = true :=
  checkDlfMatchesAffSpec_of_split chkMatchHead_m0
    (checkDlfMatchesGroups_of_idx (n := 10) (by decide +kernel) chkMatchAt_m0 (by intro i hi; match i with | 0 => exact chkMatchG_m0_0 | 1 => exact chkMatchG_m0_1 | 2 => exact chkMatchG_m0_2 | 3 => exact chkMatchG_m0_3 | 4 => exact chkMatchG_m0_4 | 5 => exact chkMatchG_m0_5 | 6 => exact chkMatchG_m0_6 | 7 => exact chkMatchG_m0_7 | 8 => exact chkMatchG_m0_8 | 9 => exact chkMatchG_m0_9 | _ + 10 => omega))
    chkMatchObs_m0

end DeepGEMM.sm90_bf16_gemm_impl.«527e958456».DLF
