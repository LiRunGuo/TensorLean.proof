import FA3.FlashAttnFwdCombine.sm90_0586ad3ee5.Internal.Structural.ElementsWrittenBase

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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi7ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«0586ad3ee5».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]


theorem eval_o_wr_w1_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 / 2 = 0)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t725 (SymTerm.app3 Fn3.selp t364 t422 (SymTerm.app3 Fn3.selp t367 t725 t432))) = some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t728 (SymTerm.app3 Fn3.selp t364 t730 (SymTerm.app3 Fn3.selp t367 t728 t746))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow2_div, hrow2_mod, hrow2b_div, hrow2b_mod, hrow2c_div, hrow2c_mod⟩ := eval_o_row2_facts F b i_f h_f
  have hcol_div : ((d_f : ℤ) % 2 * -2 + (d_f : ℤ) * 2) % 128 / 2 ^ 3 = ((d_f : ℤ) % 64) / 4 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t725 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t728 t730 t734 t738 t742 t732 t736 t740 t744 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))


theorem eval_o_wr_w1_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 128 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 / 2 = 1)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t789 (SymTerm.app3 Fn3.selp t364 t422 (SymTerm.app3 Fn3.selp t367 t789 t432))) = some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t363 t791 (SymTerm.app3 Fn3.selp t364 t792 (SymTerm.app3 Fn3.selp t367 t791 t801))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow2_div, hrow2_mod, hrow2b_div, hrow2b_mod, hrow2c_div, hrow2c_mod⟩ := eval_o_row2_facts F b i_f h_f
  have hcol_div : (-4 + (d_f : ℤ) % 2 * -2 + (d_f : ℤ) * 2) % 128 / 2 ^ 3 = ((d_f : ℤ) % 64) / 4 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t789 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t791 t792 t794 t796 t798 t793 t795 t797 t799 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«0586ad3ee5».Structural
