import FA3.FlashAttnFwdCombine.sm90_52cb2de993.Internal.Structural.ElementsWrittenBase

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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi8EEENS5_ILi128EEEEEELi8ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«52cb2de993».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]


theorem eval_o_wr_w1_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 / 2 = 0)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t307 t543 (SymTerm.app3 Fn3.selp t308 t545 (SymTerm.app3 Fn3.selp t311 t543 t561))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hr_div, hr_mod, hrb_div, hrb_mod, hrc_div, hrc_mod⟩ := eval_o_row2_facts F b i_f h_f
  have hcol_div : ((d_f : ℤ) % 2 * -2 + (d_f : ℤ) * 2) % 256 / 2 ^ 3 = ((d_f : ℤ) % 128) / 4 := by omega
  exact eval_o_wr_selp16 F b i_f h_f d_f t543 t545 t549 t553 t557 t547 t551 t555 t559 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
    (fun h208 h224 => by vl_eval_arm_11 F b h208 h224)


theorem eval_o_wr_w1_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 / 2 = 1)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t307 t592 (SymTerm.app3 Fn3.selp t308 t593 (SymTerm.app3 Fn3.selp t311 t592 t602))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hr_div, hr_mod, hrb_div, hrb_mod, hrc_div, hrc_mod⟩ := eval_o_row2_facts F b i_f h_f
  have hcol_div : (-4 + (d_f : ℤ) % 2 * -2 + (d_f : ℤ) * 2) % 256 / 2 ^ 3 = ((d_f : ℤ) % 128) / 4 := by omega
  exact eval_o_wr_selp16 F b i_f h_f d_f t592 t593 t595 t597 t599 t594 t596 t598 t600 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
    (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
    (fun h208 h224 => by vl_eval_arm_11 F b h208 h224)


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«52cb2de993».Structural
