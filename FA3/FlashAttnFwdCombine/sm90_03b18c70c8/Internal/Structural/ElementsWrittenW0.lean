import FA3.FlashAttnFwdCombine.sm90_03b18c70c8.Internal.Structural.ElementsWrittenBase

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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi8EEENS5_ILi128EEEEEELi5ELi256ELi1ELb0ELb1EffNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«03b18c70c8».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]


theorem eval_o_wr_w0_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 32 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 = 0)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t305 t356 (SymTerm.app3 Fn3.selp t306 t356 (SymTerm.app3 Fn3.selp t309 t356 t362))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  have hDv_lt := F.hDv_lt
  have hrm0 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8 = 0 := by omega
  have hcol_div : ((d_f : ℤ) * 4) % 512 / 2 ^ 4 = ((d_f : ℤ) % 128) / 4 := by omega
  have harm : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ t356 =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
    rw [hrm0]; simp only [zero_mul, zero_add]; vl_eval_rv
  exact eval_o_wr_selp16 F b i_f h_f d_f t356 t356 t356 t356 t356 t360 t360 t360 t360 _
    (fun _ _ _ => harm) (fun _ _ _ => harm) (fun _ _ => harm) (fun _ _ => harm) (fun _ _ => harm)


theorem eval_o_wr_w0_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 32 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 = 1)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t305 t406 (SymTerm.app3 Fn3.selp t306 t406 (SymTerm.app3 Fn3.selp t309 t406 t412))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  have hDv_lt := F.hDv_lt
  have hrm0 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8 = 0 := by omega
  have hcol_div : (-4 + (d_f : ℤ) * 4) % 512 / 2 ^ 4 = ((d_f : ℤ) % 128) / 4 := by omega
  have harm : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ t406 =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
    rw [hrm0]; simp only [zero_mul, zero_add]; vl_eval_rv
  exact eval_o_wr_selp16 F b i_f h_f d_f t406 t406 t406 t406 t406 t410 t410 t410 t410 _
    (fun _ _ _ => harm) (fun _ _ _ => harm) (fun _ _ => harm) (fun _ _ => harm) (fun _ _ => harm)


theorem eval_o_wr_w0_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 32 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 = 2)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t305 t436 (SymTerm.app3 Fn3.selp t306 t436 (SymTerm.app3 Fn3.selp t309 t436 t442))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  have hDv_lt := F.hDv_lt
  have hrm0 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8 = 0 := by omega
  have hcol_div : (-8 + (d_f : ℤ) * 4) % 512 / 2 ^ 4 = ((d_f : ℤ) % 128) / 4 := by omega
  have harm : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ t436 =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
    rw [hrm0]; simp only [zero_mul, zero_add]; vl_eval_rv
  exact eval_o_wr_selp16 F b i_f h_f d_f t436 t436 t436 t436 t436 t440 t440 t440 t440 _
    (fun _ _ _ => harm) (fun _ _ _ => harm) (fun _ _ => harm) (fun _ _ => harm) (fun _ _ => harm)


theorem eval_o_wr_w0_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 8 128 32 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (b : Fin sz.B) (i_f : Fin (sz.seqlen_q b)) (h_f : Fin sz.H) (d_f : Fin sz.Dv)
    (hd : d_f.val % 4 = 3)
    (hwarp : ((h_f.val * sz.seqlen_q b + i_f.val) % 8) * 32 + (d_f.val % 128) / 4 < 32) :
    evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀
      (SymTerm.app3 Fn3.selp t305 t466 (SymTerm.app3 Fn3.selp t306 t466 (SymTerm.app3 Fn3.selp t309 t466 t472))) =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
  have hDv_lt := F.hDv_lt
  have hrm0 : ((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8 = 0 := by omega
  have hcol_div : (-12 + (d_f : ℤ) * 4) % 512 / 2 ^ 4 = ((d_f : ℤ) % 128) / 4 := by omega
  have harm : evalIntRV rv (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) M₀ t466 =
      some ((((h_f : ℤ) * (sz.seqlen_q b : ℤ) + (i_f : ℤ)) % 8) * 32 + ((d_f : ℤ) % 128) / 4) := by
    rw [hrm0]; simp only [zero_mul, zero_add]; vl_eval_rv
  exact eval_o_wr_selp16 F b i_f h_f d_f t466 t466 t466 t466 t466 t470 t470 t470 t470 _
    (fun _ _ _ => harm) (fun _ _ _ => harm) (fun _ _ => harm) (fun _ _ => harm) (fun _ _ => harm)


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«03b18c70c8».Structural
