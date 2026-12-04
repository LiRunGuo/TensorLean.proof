import FA3.FlashAttnFwdCombine.sm90_2bf9be86c6.Internal.Structural.ElementsWrittenBase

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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi8ELi256ELi1ELb0ELb1EffNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«2bf9be86c6».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]


theorem eval_o_wr_w0_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 0)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (t408) = some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t362 t416 (SymTerm.app3 Fn3.selp t363 t421 (SymTerm.app3 Fn3.selp t366 t416 t464))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((d_f : ℤ) * 4 % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  have hrm2 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16 < 2 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t396 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t416 t421 t434 t445 t456 t429 t440 t451 t462 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))


theorem eval_o_wr_w0_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 1)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (t408) = some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t362 t512 (SymTerm.app3 Fn3.selp t363 t514 (SymTerm.app3 Fn3.selp t366 t512 t532))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((-4 + (d_f : ℤ) * 4) % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  have hrm2 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16 < 2 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t396 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t512 t514 t520 t524 t528 t518 t522 t526 t530 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))


theorem eval_o_wr_w0_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 2)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (t408) = some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t362 t573 (SymTerm.app3 Fn3.selp t363 t575 (SymTerm.app3 Fn3.selp t366 t573 t593))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((-8 + (d_f : ℤ) * 4) % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  have hrm2 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16 < 2 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t396 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t573 t575 t581 t585 t589 t579 t583 t587 t591 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))


theorem eval_o_wr_w0_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 3)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (t408) = some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t362 t634 (SymTerm.app3 Fn3.selp t363 t636 (SymTerm.app3 Fn3.selp t366 t634 t654))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((-12 + (d_f : ℤ) * 4) % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  have hrm2 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16 < 2 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t396 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t634 t636 t642 t646 t650 t640 t644 t648 t652 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«2bf9be86c6».Structural
