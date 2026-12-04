import FA3.FlashAttnFwdCombine.sm90_53f260899f.Internal.Structural.ElementsWrittenBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay PtxSem.Symbolic.Reconstruct.StructuralTactic
open FA_3.FlashAttnFwdCombine.Common FA_3.FlashAttnFwdCombine.NonVarlen FA_3.FlashAttnFwdCombine.NonVarlenDriver
open FA_3.FlashAttnFwdCombine.VarlenBase FA_3.FlashAttnFwdCombine.Varlen
open FA_3.FlashAttnFwdCombine.VarlenSlse FA_3.FlashAttnFwdCombine.VarlenDriver
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi6ELi256ELi1ELb0ELb1EffNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«53f260899f».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]


theorem eval_o_wr_w0_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 64 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 0)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t418 (SymTerm.app3 Fn3.selp t364 t420 (SymTerm.app3 Fn3.selp t367 t418 t430))) = some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t436 (SymTerm.app3 Fn3.selp t364 t441 (SymTerm.app3 Fn3.selp t367 t436 t484))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((d_f : ℤ) * 4 % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  have hrm2 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16 < 2 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t418 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t436 t441 t454 t465 t476 t449 t460 t471 t482 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))


theorem eval_o_wr_w0_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 64 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 1)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t544 (SymTerm.app3 Fn3.selp t364 t420 (SymTerm.app3 Fn3.selp t367 t544 t430))) = some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t547 (SymTerm.app3 Fn3.selp t364 t549 (SymTerm.app3 Fn3.selp t367 t547 t567))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((-4 + (d_f : ℤ) * 4) % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  have hrm2 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16 < 2 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t544 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t547 t549 t555 t559 t563 t553 t557 t561 t565 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))


theorem eval_o_wr_w0_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 64 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 2)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t620 (SymTerm.app3 Fn3.selp t364 t420 (SymTerm.app3 Fn3.selp t367 t620 t430))) = some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t623 (SymTerm.app3 Fn3.selp t364 t625 (SymTerm.app3 Fn3.selp t367 t623 t643))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((-8 + (d_f : ℤ) * 4) % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  have hrm2 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16 < 2 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t620 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t623 t625 t631 t635 t639 t629 t633 t637 t641 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))


theorem eval_o_wr_w0_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 64 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 3)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t696 (SymTerm.app3 Fn3.selp t364 t420 (SymTerm.app3 Fn3.selp t367 t696 t430))) = some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t699 (SymTerm.app3 Fn3.selp t364 t701 (SymTerm.app3 Fn3.selp t367 t699 t719))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((-12 + (d_f : ℤ) * 4) % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  have hrm2 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16 < 2 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t696 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t699 t701 t707 t711 t715 t705 t709 t713 t717 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«53f260899f».Structural
