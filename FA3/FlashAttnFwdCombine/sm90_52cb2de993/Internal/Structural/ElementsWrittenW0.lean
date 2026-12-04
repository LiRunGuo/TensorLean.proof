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


theorem eval_o_wr_w0_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 / 2 = 0)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t307 t360 (SymTerm.app3 Fn3.selp t308 t360 (SymTerm.app3 Fn3.selp t311 t360 t366))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  have hDv_lt := F.hDv_lt
  have hrm0 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8 = 0 := by omega
  have hcol_div : ((d_f : ℤ) % 2 * -2 + (d_f : ℤ) * 2) % 256 / 2 ^ 3 = ((d_f : ℤ) % 128) / 4 := by omega
  have harm : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ t360 =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
    rw [hrm0]; simp only [zero_mul, zero_add]; vl_eval_rv
  exact eval_o_wr_selp16 F b i_f h_f d_f t360 t360 t360 t360 t360 t364 t364 t364 t364 _
    (fun _ _ _ => harm) (fun _ _ _ => harm) (fun _ _ => harm) (fun _ _ => harm) (fun _ _ => harm)


theorem eval_o_wr_w0_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 / 2 = 1)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t307 t413 (SymTerm.app3 Fn3.selp t308 t413 (SymTerm.app3 Fn3.selp t311 t413 t419))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  have hDv_lt := F.hDv_lt
  have hrm0 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8 = 0 := by omega
  have hcol_div : (-4 + (d_f : ℤ) % 2 * -2 + (d_f : ℤ) * 2) % 256 / 2 ^ 3 = ((d_f : ℤ) % 128) / 4 := by omega
  have harm : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ t413 =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
    rw [hrm0]; simp only [zero_mul, zero_add]; vl_eval_rv
  exact eval_o_wr_selp16 F b i_f h_f d_f t413 t413 t413 t413 t413 t417 t417 t417 t417 _
    (fun _ _ _ => harm) (fun _ _ _ => harm) (fun _ _ => harm) (fun _ _ => harm) (fun _ _ => harm)


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«52cb2de993».Structural
