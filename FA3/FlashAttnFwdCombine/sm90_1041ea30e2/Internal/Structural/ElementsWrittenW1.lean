import FA3.FlashAttnFwdCombine.sm90_1041ea30e2.Internal.Structural.ElementsWrittenBase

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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi8EEENS5_ILi128EEEEEELi7ELi256ELi1ELb0ELb1EffNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«1041ea30e2».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]


theorem eval_o_wr_w1_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 = 0)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t307 t598 (SymTerm.app3 Fn3.selp t308 t600 (SymTerm.app3 Fn3.selp t311 t598 t616))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hr_div, hr_mod, hrb_div, hrb_mod, hrc_div, hrc_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((d_f : ℤ) * 4) % 512 / 2 ^ 4 = ((d_f : ℤ) % 128) / 4 := by omega
  exact eval_o_wr_selp16 F b i_f h_f d_f t598 t600 t604 t608 t612 t602 t606 t610 t614 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
    (fun h208 h224 => by vl_eval_arm_11 F b h208 h224)


theorem eval_o_wr_w1_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 = 1)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t307 t647 (SymTerm.app3 Fn3.selp t308 t648 (SymTerm.app3 Fn3.selp t311 t647 t657))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hr_div, hr_mod, hrb_div, hrb_mod, hrc_div, hrc_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : (-4 + (d_f : ℤ) * 4) % 512 / 2 ^ 4 = ((d_f : ℤ) % 128) / 4 := by omega
  exact eval_o_wr_selp16 F b i_f h_f d_f t647 t648 t650 t652 t654 t649 t651 t653 t655 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
    (fun h208 h224 => by vl_eval_arm_11 F b h208 h224)


theorem eval_o_wr_w1_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 = 2)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t307 t688 (SymTerm.app3 Fn3.selp t308 t689 (SymTerm.app3 Fn3.selp t311 t688 t698))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hr_div, hr_mod, hrb_div, hrb_mod, hrc_div, hrc_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : (-8 + (d_f : ℤ) * 4) % 512 / 2 ^ 4 = ((d_f : ℤ) % 128) / 4 := by omega
  exact eval_o_wr_selp16 F b i_f h_f d_f t688 t689 t691 t693 t695 t690 t692 t694 t696 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
    (fun h208 h224 => by vl_eval_arm_11 F b h208 h224)


theorem eval_o_wr_w1_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 = 3)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t307 t729 (SymTerm.app3 Fn3.selp t308 t730 (SymTerm.app3 Fn3.selp t311 t729 t739))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hr_div, hr_mod, hrb_div, hrb_mod, hrc_div, hrc_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : (-12 + (d_f : ℤ) * 4) % 512 / 2 ^ 4 = ((d_f : ℤ) % 128) / 4 := by omega
  exact eval_o_wr_selp16 F b i_f h_f d_f t729 t730 t732 t734 t736 t731 t733 t735 t737 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
    (fun h208 h224 => by vl_eval_arm_11 F b h208 h224)


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«1041ea30e2».Structural
