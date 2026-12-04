import FA3.FlashAttnFwdCombine.sm90_6f43da42e4.Internal.Structural.ElementsWrittenBase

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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb1EffNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«6f43da42e4».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem eval_o_wr_w1_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 16 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 0)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (.app3 .selp t361 t868 (.app3 .selp t362 t418 (.app3 .selp t365 t868 t428))) =
      some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (.app3 .selp t361 t871 (.app3 .selp t362 t873 (.app3 .selp t365 t871 t889))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((d_f : ℤ) * 4 % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t868 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t871 t873 t877 t881 t885 t875 t879 t883 t887 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))

theorem eval_o_wr_w1_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 16 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 1)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (.app3 .selp t361 t932 (.app3 .selp t362 t418 (.app3 .selp t365 t932 t428))) =
      some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (.app3 .selp t361 t934 (.app3 .selp t362 t935 (.app3 .selp t365 t934 t944))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((-4 + (d_f : ℤ) * 4) % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t932 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t934 t935 t937 t939 t941 t936 t938 t940 t942 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))

theorem eval_o_wr_w1_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 16 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 2)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (.app3 .selp t361 t987 (.app3 .selp t362 t418 (.app3 .selp t365 t987 t428))) =
      some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (.app3 .selp t361 t989 (.app3 .selp t362 t990 (.app3 .selp t365 t989 t999))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((-8 + (d_f : ℤ) * 4) % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t987 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t989 t990 t992 t994 t996 t991 t993 t995 t997 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))

theorem eval_o_wr_w1_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 16 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (cx : ℕ)
    (hcx : (paramInt L 288 .w32 = 0 ∧ (cx : ℤ) = ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16) ∨
           (paramInt L 288 .w32 = 1 ∧ rv.cover [141, 143] [(b : ℤ), (((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) / 16)] = some (cx : ℤ)))
    (hd : d_f.val % 4 = 3)
    (hwarp : 32 ≤ ((h_f.val * sz.seqlen_q b + i_f.val) % 16) * 16 + (d_f.val % 64) / 4) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (.app3 .selp t361 t1042 (.app3 .selp t362 t418 (.app3 .selp t365 t1042 t428))) =
      some (cx : ℤ) ∧
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (.app3 .selp t361 t1044 (.app3 .selp t362 t1045 (.app3 .selp t365 t1044 t1054))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 16) * 16 + ((d_f : ℤ) % 64) / 4) := by
  obtain ⟨hrow_lt, hrow_i_lt, hrow4_div, hrow4_mod, hrow4b_div, hrow4b_mod⟩ := eval_o_row4_facts F b i_f h_f
  have hcol_div : ((-12 + (d_f : ℤ) * 4) % 256) / 2 ^ 4 = ((d_f : ℤ) % 64) / 4 := by omega
  refine eval_o_wr_xt_case F b i_f h_f d_f cx hcx t1042 _
    (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
    (eval_o_wr_selp16 F b i_f h_f d_f t1044 t1045 t1047 t1049 t1051 t1046 t1048 t1050 t1052 _
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun halgo h208 h224 => by vl_eval_arm_00 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_01 F b i_f h_f h208 h224)
      (fun h208 h224 => by vl_eval_arm_10 F b h208 h224)
      (fun h208 h224 => by vl_eval_arm_11 F b h208 h224))


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«6f43da42e4».Structural
