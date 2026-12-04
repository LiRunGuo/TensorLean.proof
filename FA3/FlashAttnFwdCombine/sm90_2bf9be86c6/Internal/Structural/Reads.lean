import FA3.FlashAttnFwdCombine.sm90_2bf9be86c6.Internal.Structural.Core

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

private theorem elim_lse_read_guard_k {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (hg : InGrid L 256 cid t)
    (k : ℕ) (hk : k < 16)
    (tS : SymTerm) (htS : evalIntRV rv (threadEnv L cid t) M₀ tS = some ((t : ℤ) / 16 + 16 * (k : ℤ)))
    (hG : HoldsInRV rv (threadEnv L cid t) M₀ (.app2 (.pbin .and) t990 (.app2 (.setp .lt ⟨.s, .w32⟩) tS t23))) :
    ∃ (b : Fin sz.B) (mb : ℕ) (s_f : Fin (sz.numSplits b)) (h_f : Fin sz.H) (i_f : Fin (sz.seqlen_q b)),
      ctaBidb L rv cid = (b : ℤ) ∧ ctaMBlock L rv cid = (mb : ℤ) ∧
      (s_f : ℤ) = (t : ℤ) / 16 + 16 * (k : ℤ) ∧
      (mb : ℤ) * 16 + (t : ℤ) % 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) ∧
      (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) % 16) / (sz.seqlen_q b : ℤ) ∧
      (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) % 16) % (sz.seqlen_q b : ℤ) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t2 = some (b : ℤ) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t5 = some (mb : ℤ) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t14 = some (cuStartOf L M₀ b) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t84 = some (cuStartOf L M₀ b) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t16 = some (sz.seqlen_q b : ℤ) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t38 = some (sz.seqlen_q b : ℤ) := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have ⟨hrow_all, hslt⟩ := holdsInRV_pbin_and_elim hG
  have ⟨h24, hrowg⟩ := holdsInRV_pbin_and_elim hrow_all
  obtain ⟨b, mb, hb, hmb, _, hnsle, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, ht84, ht16, ht17, ht23, ht38, _⟩ :=
    evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
  have ⟨_, ht33, _⟩ := evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt
  have hbm_lt := (hSafe.2.1.1 b).2; have hmax_lt := F.hmax_idx_lt b
  have ht35 := evalIntRV_shl32_exact (bas := .b) (k := 4) ht5 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  have htRow := evalIntRV_add32_exact (bas := .s) ht35 ht33 (by omega) (by omega)
  have hge := evalIntRV_setp_s32 (c := .ge) htRow ht17
  have hnp := evalIntRV_pnot hge
  have hrgv := (holdsInRV_iff_evalIntRV hnp).mp hrowg
  simp only [toSigned_w32_of_lt (by omega : (mb : ℤ) * 2 ^ 4 + (t : ℤ) % 16 < 2 ^ 31),
    toSigned_w32_of_lt hmax_lt, Cmp.eval] at hrgv
  have hrow_lt : (mb : ℤ) * 16 + (t : ℤ) % 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by
    simp at hrgv; omega
  have hlt_s := evalIntRV_setp_s32 (c := .lt) htS ht23
  have hsv := (holdsInRV_iff_evalIntRV hlt_s).mp hslt
  simp only [toSigned_w32_of_lt (by omega : (t : ℤ) / 16 + 16 * (k : ℤ) < 2 ^ 31),
    toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31), Cmp.eval] at hsv
  have hs_lt : (t : ℤ) / 16 + 16 * (k : ℤ) < (sz.numSplits b : ℤ) := by simp at hsv; omega
  have ⟨hd0, hdH, hm0, hmS⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
  refine ⟨b, mb, ⟨((t : ℤ) / 16 + 16 * (k : ℤ)).toNat, by omega⟩,
    ⟨(((mb : ℤ) * 16 + (t : ℤ) % 16) / (sz.seqlen_q b : ℤ)).toNat, by omega⟩,
    ⟨(((mb : ℤ) * 16 + (t : ℤ) % 16) % (sz.seqlen_q b : ℤ)).toNat, by omega⟩,
    hb, hmb, by dsimp; omega, hrow_lt, by dsimp; omega, by dsimp; omega, ht2, ht5, ht14, ht84, ht16, ht38⟩

private theorem eval_lse_addr_from_base {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (he : EnvAgrees L cid t env) (b : Fin sz.B) (s_f : Fin (sz.numSplits b)) (h_f : Fin sz.H) (i_f : Fin (sz.seqlen_q b))
    {tBase tS : SymTerm}
    (hbase : evalIntRV rv env M₀ tBase =
      some (((h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) % 2 ^ 64))
    (htS : evalIntRV rv env M₀ tS = some (s_f : ℤ)) :
    evalIntRV rv env M₀
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 72 .w64))
        (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) tBase
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) tS))) (.const 2))) =
      some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
        (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) := by
  have hsf_lt : (s_f : ℤ) < 2 ^ 31 := by have := F.hns_lt b; have := s_f.2; omega
  have hcvt := evalIntRV_cvt_s32_64 (ds := true) htS (Int.natCast_nonneg _) hsf_lt
  have hmul := evalIntRV_mulLo64_of_hasMod64 (bas := .s)
    (hasMod64RV_of_signed (evalIntRV_env_param (rv := rv) he M₀ F.hload_96)) (hasMod64RV_of_eq hcvt)
  have hsum := evalIntRV_add64_of_hasMod64 (bas := .s) (hasMod64RV_of_mod hbase) (hasMod64RV_of_mod hmul)
  have hshl := evalIntRV_shl64_of_hasMod64 (bas := .b) (k := 2) (hasMod64RV_of_mod hsum) (evalIntRV_const _ _ _ 2) (by decide)
  have htot := evalIntRV_add64_of_hasMod64 (bas := .s)
    (hasMod64RV_of_eq (evalIntRV_env_param (rv := rv) he M₀ F.hload_72)) (hasMod64RV_of_mod hshl)
  exact evalIntRV_mod64_congr htot (by ring)

private theorem eval_lse_read_shared_w0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hg : InGrid L 256 cid t)
    (b : Fin sz.B) (mb : ℕ) (h_f : Fin sz.H) (i_f : Fin (sz.seqlen_q b))
    (hb : ctaBidb L rv cid = (b : ℤ)) (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hrow_lt : (mb : ℤ) * 16 + (t : ℤ) % 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) % 16) / (sz.seqlen_q b : ℤ))
    (hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) % 16) % (sz.seqlen_q b : ℤ))
    (ht2 : evalIntRV rv (threadEnv L cid t) M₀ t2 = some (b : ℤ))
    (ht5 : evalIntRV rv (threadEnv L cid t) M₀ t5 = some (mb : ℤ))
    (ht14 : evalIntRV rv (threadEnv L cid t) M₀ t14 = some (cuStartOf L M₀ b))
    (ht84 : evalIntRV rv (threadEnv L cid t) M₀ t84 = some (cuStartOf L M₀ b))
    (ht16 : evalIntRV rv (threadEnv L cid t) M₀ t16 = some (sz.seqlen_q b : ℤ))
    (ht38 : evalIntRV rv (threadEnv L cid t) M₀ t38 = some (sz.seqlen_q b : ℤ)) :
    evalIntRV rv (threadEnv L cid t) M₀ (t1002) =
      some (((h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) % 2 ^ 64) ∧
    evalIntRV rv (threadEnv L cid t) M₀ (t96) = some (b : ℤ) ∧
    evalIntRV rv (threadEnv L cid t) M₀ (t1005) = some ((t : ℤ) / 16) ∧
    evalIntRV rv (threadEnv L cid t) M₀ (t1013) = some (h_f : ℤ) ∧
    evalIntRV rv (threadEnv L cid t) M₀ (t1016) = some (i_f : ℤ) := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have hseq0 : 0 < (sz.seqlen_q b : ℤ) := by have := i_f.2; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
  · vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
  · vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
  · vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
  · vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb

private theorem eval_lse_read_shared_w1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hg : InGrid L 256 cid t)
    (b : Fin sz.B) (mb : ℕ) (h_f : Fin sz.H) (i_f : Fin (sz.seqlen_q b))
    (hb : ctaBidb L rv cid = (b : ℤ)) (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hrow_lt : (mb : ℤ) * 16 + (t : ℤ) % 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) % 16) / (sz.seqlen_q b : ℤ))
    (hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) % 16) % (sz.seqlen_q b : ℤ))
    (ht2 : evalIntRV rv (threadEnv L cid t) M₀ t2 = some (b : ℤ))
    (ht5 : evalIntRV rv (threadEnv L cid t) M₀ t5 = some (mb : ℤ))
    (ht14 : evalIntRV rv (threadEnv L cid t) M₀ t14 = some (cuStartOf L M₀ b))
    (ht84 : evalIntRV rv (threadEnv L cid t) M₀ t84 = some (cuStartOf L M₀ b))
    (ht16 : evalIntRV rv (threadEnv L cid t) M₀ t16 = some (sz.seqlen_q b : ℤ))
    (ht38 : evalIntRV rv (threadEnv L cid t) M₀ t38 = some (sz.seqlen_q b : ℤ)) :
    evalIntRV rv (threadEnv L cid t) M₀ (t1159) =
      some (((h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) % 2 ^ 64) ∧
    evalIntRV rv (threadEnv L cid t) M₀ (t713) = some (b : ℤ) ∧
    evalIntRV rv (threadEnv L cid t) M₀ (t1005) = some ((t : ℤ) / 16) ∧
    evalIntRV rv (threadEnv L cid t) M₀ (t1168) = some (h_f : ℤ) ∧
    evalIntRV rv (threadEnv L cid t) M₀ (t1171) = some (i_f : ℤ) := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have hseq0 : 0 < (sz.seqlen_q b : ℤ) := by have := i_f.2; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
  · vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
  · vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
  · vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
  · vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb

private theorem eval_op_base_w0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t)
    (b : Fin sz.B) (mb : ℕ) (h_f : Fin sz.H) (i_f : Fin (sz.seqlen_q b))
    (hb : ctaBidb L rv cid = (b : ℤ)) (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hrow_lt : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (hcol3 : (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ))
    (hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ))
    (hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ))
    (ht2 : evalIntRV rv env M₀ t2 = some (b : ℤ))
    (ht5 : evalIntRV rv env M₀ t5 = some (mb : ℤ))
    (ht14 : evalIntRV rv env M₀ t14 = some (cuStartOf L M₀ b))
    (ht84 : evalIntRV rv env M₀ t84 = some (cuStartOf L M₀ b))
    (ht16 : evalIntRV rv env M₀ t16 = some (sz.seqlen_q b : ℤ))
    (ht38 : evalIntRV rv env M₀ t38 = some (sz.seqlen_q b : ℤ)) :
    evalIntRV rv env M₀ t1094 =
      some ((cuStartOf L M₀ b * signedBits .w64 (paramInt L 40 .w64) +
        (i_f : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
        (h_f : ℤ) * signedBits .w64 (paramInt L 56 .w64) +
        ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4)) % 2 ^ 64) ∧
    evalIntRV rv env M₀ t96 = some (b : ℤ) ∧
    evalIntRV rv env M₀ t1096 = some (h_f : ℤ) ∧
    evalIntRV rv env M₀ t1098 = some (i_f : ℤ) ∧
    evalIntRV rv env M₀ t1099 = some ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4) := by
  have ht_lt : t < 256 := hg.2.2.2; have hseq0 : 0 < (sz.seqlen_q b : ℤ) := by have := i_f.2; omega
  have hDv_lt := F.hDv_lt
  refine ⟨by vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb,
          by vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb,
          by vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb,
          by vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb,
          by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv⟩

private theorem eval_op_base_w1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t)
    (b : Fin sz.B) (mb : ℕ) (h_f : Fin sz.H) (i_f : Fin (sz.seqlen_q b))
    (hb : ctaBidb L rv cid = (b : ℤ)) (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hrow_lt : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (hcol3 : (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ))
    (hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ))
    (hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ))
    (ht2 : evalIntRV rv env M₀ t2 = some (b : ℤ))
    (ht5 : evalIntRV rv env M₀ t5 = some (mb : ℤ))
    (ht14 : evalIntRV rv env M₀ t14 = some (cuStartOf L M₀ b))
    (ht84 : evalIntRV rv env M₀ t84 = some (cuStartOf L M₀ b))
    (ht16 : evalIntRV rv env M₀ t16 = some (sz.seqlen_q b : ℤ))
    (ht38 : evalIntRV rv env M₀ t38 = some (sz.seqlen_q b : ℤ)) :
    evalIntRV rv env M₀ t1189 =
      some ((cuStartOf L M₀ b * signedBits .w64 (paramInt L 40 .w64) +
        (i_f : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
        (h_f : ℤ) * signedBits .w64 (paramInt L 56 .w64) +
        ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4)) % 2 ^ 64) ∧
    evalIntRV rv env M₀ t713 = some (b : ℤ) ∧
    evalIntRV rv env M₀ t1191 = some (h_f : ℤ) ∧
    evalIntRV rv env M₀ t1193 = some (i_f : ℤ) ∧
    evalIntRV rv env M₀ t1194 = some ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4) := by
  have ht_lt : t < 256 := hg.2.2.2; have hseq0 : 0 < (sz.seqlen_q b : ℤ) := by have := i_f.2; omega
  have hDv_lt := F.hDv_lt
  refine ⟨by vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb,
          by vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb,
          by vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb,
          by vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb,
          by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv⟩

private theorem eval_op_addr_from_base {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (he : EnvAgrees L cid t env) (b : Fin sz.B) (s_f : Fin (sz.numSplits b)) (h_f : Fin sz.H) (i_f : Fin (sz.seqlen_q b))
    {tBase tSOff : SymTerm}
    (hbase : evalIntRV rv env M₀ tBase =
      some ((cuStartOf L M₀ b * signedBits .w64 (paramInt L 40 .w64) +
        (i_f : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
        (h_f : ℤ) * signedBits .w64 (paramInt L 56 .w64) +
        ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4)) % 2 ^ 64))
    (hsOff : HasMod64RV rv env M₀ tSOff ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64))) :
    evalIntRV rv env M₀
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64))
        (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) tBase tSOff) (.const 2))) =
      some ((paramInt L 8 .w64 +
        ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64) +
         cuStartOf L M₀ b * signedBits .w64 (paramInt L 40 .w64) +
         (i_f : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
         (h_f : ℤ) * signedBits .w64 (paramInt L 56 .w64) +
         ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4)) * 4) % 2 ^ 64) := by
  have hsum := evalIntRV_add64_of_hasMod64 (bas := .s) (hasMod64RV_of_mod hbase) hsOff
  have hshl := evalIntRV_shl64_of_hasMod64 (bas := .b) (k := 2) (hasMod64RV_of_mod hsum) (evalIntRV_const _ _ _ 2) (by decide)
  have htot := evalIntRV_add64_of_hasMod64 (bas := .s)
    (hasMod64RV_of_eq (evalIntRV_env_param (rv := rv) he M₀ F.hload_8)) (hasMod64RV_of_mod hshl)
  exact evalIntRV_mod64_congr htot (by ring)

/-- Extract `0 ≤ toSigned .w32 (rv.cuts 953 cta t) < numSplits b` (and `m` bounds) from `t1105` and `vlCF.hcf20`. -/
private theorem elim_t1153 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t)
    (h1153 : HoldsInRV rv env M₀ t1105) :
    ∃ (b : Fin sz.B) (mb : ℕ),
      ctaBidb L rv cid = (b : ℤ) ∧ ctaMBlock L rv cid = (mb : ℤ) ∧
      2 ≤ (sz.numSplits b : ℤ) ∧ (sz.numSplits b : ℤ) ≤ 256 ∧
      (mb : ℤ) * 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) ∧ 0 < (sz.seqlen_q b : ℤ) ∧
      0 ≤ rv.cuts 953 (ctaKeyVal cid) t ∧ rv.cuts 953 (ctaKeyVal cid) t < 256 ∧
      ((mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) →
        rv.cuts 953 (ctaKeyVal cid) t < (sz.numSplits b : ℤ)) ∧
      evalIntRV rv env M₀ t1104 = some (rv.cuts 953 (ctaKeyVal cid) t) ∧
      evalIntRV rv env M₀ t2 = some (b : ℤ) ∧
      evalIntRV rv env M₀ t5 = some (mb : ℤ) ∧
      evalIntRV rv env M₀ t14 = some (cuStartOf L M₀ b) ∧
      evalIntRV rv env M₀ t84 = some (cuStartOf L M₀ b) ∧
      evalIntRV rv env M₀ t16 = some (sz.seqlen_q b : ℤ) ∧
      evalIntRV rv env M₀ t17 = some ((sz.H : ℤ) * (sz.seqlen_q b : ℤ)) ∧
      evalIntRV rv env M₀ t23 = some (sz.numSplits b : ℤ) ∧
      evalIntRV rv env M₀ t38 = some (sz.seqlen_q b : ℤ) := by
  have ⟨h24, hge0⟩ := holdsInRV_pbin_and_elim h1153
  obtain ⟨b, mb, hb, hmb, hns2, hnsle, hcxlt, hseq0, hcx31, hcy31, hcz31, ht2, ht5, ht14, ht84, ht16, ht17, ht23, ht38, ht24⟩ :=
    evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
  have ht_lt : t < 256 := hg.2.2.2
  have hcta := evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he
  have htid := evalIntRV_env_tid (rv := rv) (M₀ := M₀) he
  have ht1152 : evalIntRV rv env M₀ t1104 = some (rv.cuts 953 (ctaKeyVal cid) t) :=
    evalIntRV_cutValue (s := 953) (w := .w32) hcta htid
  have hte := envAgrees_threadEnv L cid t
  have h24_te : evalIntRV rv (threadEnv L cid t) M₀ (vl_t24 16) = some 1 :=
    evalIntRV_vl_t24_intro vlCF F (Or.inl rfl) (by decide) hL.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts hte hg b mb hb hmb hns2 hcxlt
  have hcta_te := evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) hte
  have htid_te := evalIntRV_env_tid (rv := rv) (M₀ := M₀) hte
  have ht1152_te : evalIntRV rv (threadEnv L cid t) M₀ t1104 = some (rv.cuts 953 (ctaKeyVal cid) t) :=
    evalIntRV_cutValue (s := 953) (w := .w32) hcta_te htid_te
  have hcf20 := hcuts _ vlCF.hcf20 cid t hg
  have hbd : 0 ≤ rv.cuts 953 (ctaKeyVal cid) t ∧ rv.cuts 953 (ctaKeyVal cid) t < 2 ^ 32 ∧
      -1 ≤ toSigned .w32 (rv.cuts 953 (ctaKeyVal cid) t) ∧
      toSigned .w32 (rv.cuts 953 (ctaKeyVal cid) t) < 256 ∧
      ((mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) →
        toSigned .w32 (rv.cuts 953 (ctaKeyVal cid) t) < (sz.numSplits b : ℤ)) := by
    obtain ⟨b0, mb0, hb0, hmb0, _, _, _, _, _, _, _, ht2_te, ht5_te, _, _, _, _, _, ht38_te, _⟩ :=
      evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
        (fun b' => (hSafe.2.1.1 b').2) hcuts hte hg ((holdsInRV_iff_evalIntRV h24_te).mpr rfl)
    have hbb0 : b0 = b := Fin.ext (by omega); subst b0
    have hmm0 : mb0 = mb := by omega
    subst mb0
    have hmax_lt := F.hmax_idx_lt b
    by_cases hw0 : t < 32
    · have hact : evalIntRV rv (threadEnv L cid t) M₀ t1418 = some 1 := by
        have h24s : evalIntRV rv (threadEnv L cid t) M₀ t24 = some 1 := h24_te
        vl_eval_rv
      have hrow : evalIntRV rv (threadEnv L cid t) M₀ t51 = some ((mb : ℤ) * 16 + (t : ℤ) / 16) := by
        vl_eval_rv_cta F hSafe cid hte hg b mb hb hmb
      have hmx : evalIntRV rv (threadEnv L cid t) M₀ (.app3 .selp t31 t39332 t39387) = some ((sz.H : ℤ) * (sz.seqlen_q b : ℤ)) := by
        by_cases hcy0 : cid.y = 0 <;> vl_eval_split_mem_cta L M₀ F hSafe cid hte hg b mb hb hmb
      have hns : evalIntRV rv (threadEnv L cid t) M₀ t39335 = some (sz.numSplits b : ℤ) := by
        have h54 : evalIntRV rv (threadEnv L cid t) M₀ t54 = some (b : ℤ) := by
          vl_eval_rv_cta F hSafe cid hte hg b mb hb hmb
        have hs := evalIntRV_signed32_selp (evalIntRV_vl_ns F hte b h54)
        rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
      have hcf21 := hcuts _ (List.getElem_mem (l := summary.cutFacts) (n := 21) (by decide)) cid t hg
      exact extract_vl_bcast_bounds ht1152_te hact hrow hmx hns hcf20 hcf21
    · have hw1 : 31 < t := by omega
      have hact : evalIntRV rv (threadEnv L cid t) M₀ t39399 = some 1 := by
        have h24s : evalIntRV rv (threadEnv L cid t) M₀ t24 = some 1 := h24_te
        vl_eval_rv
      have hrow : evalIntRV rv (threadEnv L cid t) M₀ t692 = some ((mb : ℤ) * 16 + (t : ℤ) / 16) := by
        vl_eval_rv_cta F hSafe cid hte hg b mb hb hmb
      have hmx : evalIntRV rv (threadEnv L cid t) M₀ (.app3 .selp t686 t47611 t39387) = some ((sz.H : ℤ) * (sz.seqlen_q b : ℤ)) := by
        by_cases hcy0 : cid.y = 0 <;> vl_eval_split_mem_cta L M₀ F hSafe cid hte hg b mb hb hmb
      have hns : evalIntRV rv (threadEnv L cid t) M₀ t47614 = some (sz.numSplits b : ℤ) := by
        have h762 : evalIntRV rv (threadEnv L cid t) M₀ t693 = some (b : ℤ) := by
          vl_eval_rv_cta F hSafe cid hte hg b mb hb hmb
        have hs := evalIntRV_signed32_selp (evalIntRV_vl_ns F hte b h762)
        rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
      have hcf22 := hcuts _ (List.getElem_mem (l := summary.cutFacts) (n := 22) (by decide)) cid t hg
      exact extract_vl_bcast_bounds ht1152_te hact hrow hmx hns hcf20 hcf22
  have hlt0_0 := evalIntRV_pnot (evalIntRV_setp_s32 (c := .lt) ht1152 (evalIntRV_const _ _ _ 0))
  have hge0v := (holdsInRV_iff_evalIntRV hlt0_0).mp hge0
  simp only [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] at hge0v
  have hts0 : 0 ≤ toSigned .w32 (rv.cuts 953 (ctaKeyVal cid) t) := by simp at hge0v; omega
  have hrv_eq : rv.cuts 953 (ctaKeyVal cid) t = toSigned .w32 (rv.cuts 953 (ctaKeyVal cid) t) := by
    have ⟨h0, h32, _, _⟩ := hbd
    unfold toSigned at hts0 ⊢; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hts0 ⊢
    split_ifs at hts0 ⊢ <;> omega
  refine ⟨b, mb, hb, hmb, hns2, hnsle, hcxlt, hseq0, by omega, by omega, fun hrow => ?_,
    ht1152, ht2, ht5, ht14, ht84, ht16, ht17, ht23, ht38⟩
  rw [hrv_eq]; exact hbd.2.2.2.2 hrow

private theorem not_right1_of_pnot_or {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} (hnotOr : HoldsInRV rv env M₀ (.app1 .pnot (.app2 (.pbin .or) a b))) :
    evalIntRV rv env M₀ b ≠ some 1 := fun hb1 =>
  absurd ((holdsInRV_iff_evalIntRV (evalIntRV_pnot_one (evalIntRV_pbin_or_right (a := a) hb1))).mp hnotOr) (by decide)

private theorem op_main_read_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    {r : ReadEventSummary} (isW1 : Bool) (j : ℕ) (hj : j < 4)
    {tSIdx tSOff tSGT : SymTerm}
    (hbytes : r.bytes = 16)
    (hloop : r.loop = some { depth := 0, trips := t1117, tripsHold := t1120, site := 977, entry := t1107 })
    (hguard : r.guard = .app2 (.pbin .and) (.app2 (.pbin .and) t1107
      (.app1 .pnot (.app2 (.pbin .or) tSGT (if isW1 then t784 else t299)))) (if isW1 then t41 else t42))
    (haddr_eq : r.addr = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64))
      (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (if isW1 then t1189 else t1094) tSOff) (.const 2)))
    (hlift : r.lift = .elems { view := 0, indices := if isW1 then [t713, tSIdx, t1191, t1193, t1194]
      else [t96, tSIdx, t1096, t1098, t1099] } 4)
    (hSIdx : ∀ {env} {cid : Dim3} {t iter : ℕ}, EnvAgrees L cid t env →
      evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) → iter < 64 →
      evalIntRV rv env M₀ tSIdx = some (3 + (j : ℤ) + (iter : ℤ) * 4))
    (hSOff : ∀ {env} {cid : Dim3} {t iter : ℕ}, EnvAgrees L cid t env →
      evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) → iter < 64 →
      HasMod64RV rv env M₀ tSOff ((3 + (j : ℤ) + (iter : ℤ) * 4) * signedBits .w64 (paramInt L 48 .w64)))
    (hSGT : ∀ {env} {cid : Dim3} {t iter : ℕ} {m : ℤ}, EnvAgrees L cid t env →
      evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) → iter < 64 →
      evalIntRV rv env M₀ t1104 = some m → 0 ≤ m → m < 256 →
      evalIntRV rv env M₀ tSGT = some (if 3 + (j : ℤ) + (iter : ℤ) * 4 > m then 1 else 0)) :
    summary.ReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv r := by
  unfold StructuralSummary.ReadEventLandsRV; rw [hlift, hloop]
  intro cid t hg
  have he0 := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have htrips : LoopSummary.TripsCountedRV rv (some { depth := 0, trips := t1117, tripsHold := t1120, site := 977, entry := t1107 }) (threadEnv L cid t) M₀ := by
    intro h1155
    have ⟨h1153, hge3⟩ := holdsInRV_pbin_and_elim h1155
    obtain ⟨b, mb, _, _, _, _, _, _, hm0, hm16, _, ht1152, _, _, _, _, _, _, _, _⟩ :=
      elim_t1153 F hSafe hL hcuts he0 hg h1153
    have hlt3 := evalIntRV_pnot (evalIntRV_setp_u32 (c := .lt) ht1152 (evalIntRV_const _ _ _ 3))
    have hge3v := (holdsInRV_iff_evalIntRV hlt3).mp hge3
    have hm3 : 3 ≤ rv.cuts 953 (ctaKeyVal cid) t := by simp [Cmp.eval] at hge3v; omega
    have htr : evalIntRV rv (threadEnv L cid t) M₀ t1117 =
        some (((rv.cuts 953 (ctaKeyVal cid) t + 1) - (rv.cuts 953 (ctaKeyVal cid) t + 1) % 4 - 4) / 4 + 1) := by
      vl_eval_rv
    have hth : HoldsInRV rv (threadEnv L cid t) M₀ t1120 := by vl_eval_rv
    exact hth
  refine ⟨htrips, fun iter hit hgd layout hlay => ?_⟩
  obtain ⟨ntr, hntr, hiter_lt⟩ := hit
  set env := LoopSummary.envAt (some { depth := 0, trips := t1117, tripsHold := t1120, site := 977, entry := t1107 }) (threadEnv L cid t) iter
  have he : EnvAgrees L cid t env := envAgrees_envAt L cid t _ iter
  have hiter_ev : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := rfl
  rw [hguard] at hgd
  have ⟨hgd1, _⟩ := holdsInRV_pbin_and_elim hgd
  have ⟨h1155_e, hnotOr⟩ := holdsInRV_pbin_and_elim hgd1
  have ⟨h1153_e, hge3⟩ := holdsInRV_pbin_and_elim h1155_e
  obtain ⟨b, mb, hb, hmb, hns2, hnsle, hcxlt, hseq0, hm0, hm16, hm_ns, ht1152, ht2, ht5, ht14, ht84, ht16, ht17, _, ht38⟩ :=
    elim_t1153 F hSafe hL hcuts he hg h1153_e
  have hlt3 := evalIntRV_pnot (evalIntRV_setp_u32 (c := .lt) ht1152 (evalIntRV_const _ _ _ 3))
  have hge3v := (holdsInRV_iff_evalIntRV hlt3).mp hge3
  have hm3 : 3 ≤ rv.cuts 953 (ctaKeyVal cid) t := by simp [Cmp.eval] at hge3v; omega
  have ht1152_0 : evalIntRV rv (threadEnv L cid t) M₀ t1104 = some (rv.cuts 953 (ctaKeyVal cid) t) :=
    evalIntRV_cutValue (s := 953) (w := .w32) (evalIntRV_cta_id_nv he0) (evalIntRV_env_tid he0)
  have htr : evalIntRV rv (threadEnv L cid t) M₀ t1117 =
      some (((rv.cuts 953 (ctaKeyVal cid) t + 1) - (rv.cuts 953 (ctaKeyVal cid) t + 1) % 4 - 4) / 4 + 1) := by
    vl_eval_rv
  rw [htr, Option.some.injEq] at hntr; subst hntr
  have hiter4 : iter < 64 := by omega
  have hsgt := hSGT he hiter_ev hiter4 ht1152 hm0 hm16
  have hnot_sgt : ¬(3 + (j : ℤ) + (iter : ℤ) * 4 > rv.cuts 953 (ctaKeyVal cid) t) := by
    by_contra hgt
    have hsgt1 : evalIntRV rv env M₀ tSGT = some 1 := by simpa [hgt] using hsgt
    have h0 := evalIntRV_pnot_one (evalIntRV_pbin_or_left1 (b := if isW1 then t784 else t299) hsgt1)
    exact absurd ((holdsInRV_iff_evalIntRV h0).mp hnotOr) (by decide)
  have hnot_rc := not_right1_of_pnot_or hnotOr
  have ⟨hrow_lt, hcol3⟩ : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) ∧
      (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ) := by
    cases isW1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnot_rc
      have ht30 : evalIntRV rv env M₀ t30 = some (cid.y : ℤ) := by
        rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
      exact elim_o_guard_core_not1 F hSafe he hg b mb ht5 ht17 ht30 hcxlt hseq0
        (fun hr => eval_o_h_w0 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) hnot_rc
    · simp only [↓reduceIte] at hnot_rc
      have ht754 : evalIntRV rv env M₀ t685 = some (cid.y : ℤ) := by
        rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
      exact elim_o_guard_core_not1 F hSafe he hg b mb ht5 ht17 ht754 hcxlt hseq0
        (fun hr => eval_o_h_w1 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) hnot_rc
  have hs_lt : 3 + (j : ℤ) + (iter : ℤ) * 4 < (sz.numSplits b : ℤ) := by have := hm_ns hrow_lt; omega
  have ⟨hd0, hdH, hm0', hmS⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
  let s_f : Fin (sz.numSplits b) := ⟨(3 + (j : ℤ) + (iter : ℤ) * 4).toNat, by omega⟩
  let h_f : Fin sz.H := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)).toNat, by omega⟩
  let i_f : Fin (sz.seqlen_q b) := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ)).toNat, by omega⟩
  have hsf : (s_f : ℤ) = 3 + (j : ℤ) + (iter : ℤ) * 4 := by dsimp [s_f]; omega
  have hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) := by dsimp [h_f]; omega
  have hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) := by dsimp [i_f]; omega
  have hso := hSOff he hiter_ev hiter4; rw [← hsf] at hso
  have hsi := hSIdx he hiter_ev hiter4; rw [← hsf] at hsi
  cases isW1
  · simp only [Bool.false_eq_true, ↓reduceIte] at haddr_eq ⊢
    obtain ⟨hbase, hb0, hh0, hi0, hd0'⟩ := eval_op_base_w0 F hSafe he hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv env M₀ r.addr = _ := haddr_eq ▸ eval_op_addr_from_base F he b s_f h_f i_f hbase hso
    have hidx : ({ view := 0, indices := [t96, tSIdx, t1096, t1098, t1099] } : ViewElem).indicesAtRV rv env M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4] := by
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hb0, hsi, hh0, hi0, hd0']
    exact finish_oaccum_read_vl cfg F hlay rfl hbytes b s_f h_f i_f ⟨(cid.y : ℤ) * 16 + (t : ℤ) % 16, by ring⟩ (by omega) hcol3 haddr hidx
  · simp only [↓reduceIte] at haddr_eq ⊢
    obtain ⟨hbase, hb0, hh0, hi0, hd0'⟩ := eval_op_base_w1 F hSafe he hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv env M₀ r.addr = _ := haddr_eq ▸ eval_op_addr_from_base F he b s_f h_f i_f hbase hso
    have hidx : ({ view := 0, indices := [t713, tSIdx, t1191, t1193, t1194] } : ViewElem).indicesAtRV rv env M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4] := by
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hb0, hsi, hh0, hi0, hd0']
    exact finish_oaccum_read_vl cfg F hlay rfl hbytes b s_f h_f i_f ⟨(cid.y : ℤ) * 16 + (t : ℤ) % 16, by ring⟩ (by omega) hcol3 haddr hidx

private theorem op_rem_read_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    {r : ReadEventSummary} (isW1 : Bool)
    (hbytes : r.bytes = 16)
    (hloop : r.loop = some { depth := 0, trips := t1145, tripsHold := t1148, site := 1151, entry := t1138 })
    (hguard : r.guard = .app2 (.pbin .and) (.app2 (.pbin .and) t1138
      (.app2 (.pbin .and) t1141 (if isW1 then t785 else t300))) (if isW1 then t41 else t42))
    (haddr_eq : r.addr = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64))
      (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (if isW1 then t1189 else t1094) t1142) (.const 2)))
    (hlift : r.lift = .elems { view := 0, indices := if isW1 then [t713, t1150, t1191, t1193, t1194]
      else [t96, t1150, t1096, t1098, t1099] } 4) :
    summary.ReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv r := by
  unfold StructuralSummary.ReadEventLandsRV; rw [hlift, hloop]
  intro cid t hg
  have he0 := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have htrips : LoopSummary.TripsCountedRV rv (some { depth := 0, trips := t1145, tripsHold := t1148, site := 1151, entry := t1138 }) (threadEnv L cid t) M₀ := by
    intro h1186
    have ⟨h1153, hremnz⟩ := holdsInRV_pbin_and_elim h1186
    obtain ⟨b, mb, _, _, _, _, _, _, hm0, hm16, _, ht1152, _, _, _, _, _, _, _, _⟩ :=
      elim_t1153 F hSafe hL hcuts he0 hg h1153
    have hrem : (rv.cuts 953 (ctaKeyVal cid) t + 1) % 4 ≠ 0 := by
      have h1162 : evalIntRV rv (threadEnv L cid t) M₀ t1114 = some ((rv.cuts 953 (ctaKeyVal cid) t + 1) % 4) := by vl_eval_rv
      have hp := evalIntRV_pnot (evalIntRV_setp_s32 (c := .eq) h1162 (evalIntRV_const _ _ _ 0))
      have hv := (holdsInRV_iff_evalIntRV hp).mp hremnz
      simp only [toSigned_w32_of_lt (by omega : (rv.cuts 953 (ctaKeyVal cid) t + 1) % 4 < 2 ^ 31),
        toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] at hv
      by_contra h0; simp [h0] at hv
    have htr : evalIntRV rv (threadEnv L cid t) M₀ t1145 = some ((rv.cuts 953 (ctaKeyVal cid) t + 1) % 4) := by vl_eval_rv
    have hth : HoldsInRV rv (threadEnv L cid t) M₀ t1148 := by vl_eval_rv
    exact hth
  refine ⟨htrips, fun iter hit hgd layout hlay => ?_⟩
  obtain ⟨ntr, hntr, hiter_lt⟩ := hit
  set env := LoopSummary.envAt (some { depth := 0, trips := t1145, tripsHold := t1148, site := 1151, entry := t1138 }) (threadEnv L cid t) iter
  have he : EnvAgrees L cid t env := envAgrees_envAt L cid t _ iter
  have hiter_ev : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := rfl
  rw [hguard] at hgd
  have ⟨hgd1, _⟩ := holdsInRV_pbin_and_elim hgd
  have ⟨h1186_e, hgd2⟩ := holdsInRV_pbin_and_elim hgd1
  have ⟨h1189, hrc⟩ := holdsInRV_pbin_and_elim hgd2
  have ⟨h1153_e, hremnz⟩ := holdsInRV_pbin_and_elim h1186_e
  obtain ⟨b, mb, hb, hmb, hns2, hnsle, hcxlt, hseq0, hm0, hm16, hm_ns, ht1152, ht2, ht5, ht14, ht84, ht16, ht17, _, ht38⟩ :=
    elim_t1153 F hSafe hL hcuts he hg h1153_e
  have hrem : (rv.cuts 953 (ctaKeyVal cid) t + 1) % 4 ≠ 0 := by
    have h1162 : evalIntRV rv env M₀ t1114 = some ((rv.cuts 953 (ctaKeyVal cid) t + 1) % 4) := by vl_eval_rv
    have hp := evalIntRV_pnot (evalIntRV_setp_s32 (c := .eq) h1162 (evalIntRV_const _ _ _ 0))
    have hv := (holdsInRV_iff_evalIntRV hp).mp hremnz
    simp only [toSigned_w32_of_lt (by omega : (rv.cuts 953 (ctaKeyVal cid) t + 1) % 4 < 2 ^ 31),
      toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] at hv
    by_contra h0; simp [h0] at hv
  have ht1152_0 : evalIntRV rv (threadEnv L cid t) M₀ t1104 = some (rv.cuts 953 (ctaKeyVal cid) t) :=
    evalIntRV_cutValue (s := 953) (w := .w32) (evalIntRV_cta_id_nv he0) (evalIntRV_env_tid he0)
  have htr : evalIntRV rv (threadEnv L cid t) M₀ t1145 = some ((rv.cuts 953 (ctaKeyVal cid) t + 1) % 4) := by vl_eval_rv
  rw [htr, Option.some.injEq] at hntr; subst hntr
  have ⟨hrow_lt, hcol3⟩ : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) ∧
      (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ) := by
    cases isW1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrc
      have ht30 : evalIntRV rv env M₀ t30 = some (cid.y : ℤ) := by
        rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
      exact elim_o_guard_core F hSafe he hg b mb ht5 ht17 ht30 hcxlt hseq0
        (fun hr => eval_o_h_w0 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) hrc
    · simp only [↓reduceIte] at hrc
      have ht754 : evalIntRV rv env M₀ t685 = some (cid.y : ℤ) := by
        rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
      exact elim_o_guard_core F hSafe he hg b mb ht5 ht17 ht754 hcxlt hseq0
        (fun hr => eval_o_h_w1 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) hrc
  set sVal : ℤ := if rv.cuts 953 (ctaKeyVal cid) t < 3 then 3 + (iter : ℤ)
    else 3 + (iter : ℤ) + (1 + ((rv.cuts 953 (ctaKeyVal cid) t + 1) - (rv.cuts 953 (ctaKeyVal cid) t + 1) % 4 - 4) / 4) * 4
  have hs1188 : evalIntRV rv env M₀ t1140 = some sVal := by
    by_cases hm3 : rv.cuts 953 (ctaKeyVal cid) t < 3
    · simp only [sVal, hm3, ↓reduceIte]; vl_eval_rv
    · simp only [sVal, hm3, ↓reduceIte]; vl_eval_rv
  have hs1198 : evalIntRV rv env M₀ t1150 = some sVal := by
    by_cases hm3 : rv.cuts 953 (ctaKeyVal cid) t < 3
    · simp only [sVal, hm3, ↓reduceIte]; vl_eval_rv
    · simp only [sVal, hm3, ↓reduceIte]; vl_eval_rv
  have hs_le_m : sVal ≤ rv.cuts 953 (ctaKeyVal cid) t := by
    have hcvt := evalIntRV_cvt_u64_u32 hs1188 (by simp only [sVal]; split_ifs <;> omega) (by simp only [sVal]; split_ifs <;> omega)
    have hp := evalIntRV_pnot (evalIntRV_setp_s32 (c := .gt) hcvt ht1152)
    have hv := (holdsInRV_iff_evalIntRV hp).mp h1189
    simp only [toSigned_w32_of_lt (by simp only [sVal]; split_ifs <;> omega : sVal < 2 ^ 31),
      toSigned_w32_of_lt (by omega : rv.cuts 953 (ctaKeyVal cid) t < 2 ^ 31), Cmp.eval] at hv
    simp at hv; omega
  have hs_lt : sVal < (sz.numSplits b : ℤ) := by have := hm_ns hrow_lt; omega
  have hs0 : 0 ≤ sVal := by simp only [sVal]; split_ifs <;> omega
  have ⟨hd0, hdH, hm0', hmS⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
  let s_f : Fin (sz.numSplits b) := ⟨sVal.toNat, by omega⟩
  let h_f : Fin sz.H := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)).toNat, by omega⟩
  let i_f : Fin (sz.seqlen_q b) := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ)).toNat, by omega⟩
  have hsf : (s_f : ℤ) = sVal := by dsimp [s_f]; omega
  have hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) := by dsimp [h_f]; omega
  have hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) := by dsimp [i_f]; omega
  have hso : HasMod64RV rv env M₀ t1142 ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64)) := by
    have hm := evalIntRV_mulLo64_of_hasMod64 (bas := .s)
      (hasMod64RV_of_signed (evalIntRV_env_param (rv := rv) he M₀ F.hload_48))
      (hasMod64RV_of_eq hs1188)
    exact hasMod64RV_of_mod (evalIntRV_mod64_congr hm (by rw [hsf]; ring))
  rw [← hsf] at hs1198
  cases isW1
  · simp only [Bool.false_eq_true, ↓reduceIte] at haddr_eq ⊢
    obtain ⟨hbase, hb0, hh0, hi0, hd0'⟩ := eval_op_base_w0 F hSafe he hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv env M₀ r.addr = _ := haddr_eq ▸ eval_op_addr_from_base F he b s_f h_f i_f hbase hso
    have hidx : ({ view := 0, indices := [t96, t1150, t1096, t1098, t1099] } : ViewElem).indicesAtRV rv env M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4] := by
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hb0, hs1198, hh0, hi0, hd0']
    exact finish_oaccum_read_vl cfg F hlay rfl hbytes b s_f h_f i_f ⟨(cid.y : ℤ) * 16 + (t : ℤ) % 16, by ring⟩ (by omega) hcol3 haddr hidx
  · simp only [↓reduceIte] at haddr_eq ⊢
    obtain ⟨hbase, hb0, hh0, hi0, hd0'⟩ := eval_op_base_w1 F hSafe he hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv env M₀ r.addr = _ := haddr_eq ▸ eval_op_addr_from_base F he b s_f h_f i_f hbase hso
    have hidx : ({ view := 0, indices := [t713, t1150, t1191, t1193, t1194] } : ViewElem).indicesAtRV rv env M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4] := by
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hb0, hs1198, hh0, hi0, hd0']
    exact finish_oaccum_read_vl cfg F hlay rfl hbytes b s_f h_f i_f ⟨(cid.y : ℤ) * 16 + (t : ℤ) % 16, by ring⟩ (by omega) hcol3 haddr hidx

theorem read_events_land :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
      SafeVarlen L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ r ∈ summary.reads, summary.ReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv r := by
  intro L M₀ sz s_st i_in rv hSafe hL hM _ hpre hcuts r hr
  let F := launch_pre_facts hL hM hpre
  change r ∈ summary.reads at hr; dsimp only [summary] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · -- R[11]: LSE_partial warp 0 k=0
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t36 = some ((t : ℤ) / 16 + 16 * 0) := by
      rw [show (t : ℤ) / 16 + 16 * (0 : ℤ) = (t : ℤ) / 16 by omega]; exact (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 0 (by omega) t36 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1004) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1005, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1005 = some (s_f : ℤ) := by rw [hsf]; simpa using hS0
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[12]: LSE_partial warp 0 k=1
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1017 = some ((t : ℤ) / 16 + 16 * 1) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 1 (by omega) t1017 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1020) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1021, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1021 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[13]: LSE_partial warp 0 k=2
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1022 = some ((t : ℤ) / 16 + 16 * 2) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 2 (by omega) t1022 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1025) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1026, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1026 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[14]: LSE_partial warp 0 k=3
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1027 = some ((t : ℤ) / 16 + 16 * 3) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 3 (by omega) t1027 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1030) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1031, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1031 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[15]: LSE_partial warp 0 k=4
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1032 = some ((t : ℤ) / 16 + 16 * 4) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 4 (by omega) t1032 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1035) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1036, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1036 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[16]: LSE_partial warp 0 k=5
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1037 = some ((t : ℤ) / 16 + 16 * 5) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 5 (by omega) t1037 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1040) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1041, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1041 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[17]: LSE_partial warp 0 k=6
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1042 = some ((t : ℤ) / 16 + 16 * 6) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 6 (by omega) t1042 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1045) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1046, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1046 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[18]: LSE_partial warp 0 k=7
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1047 = some ((t : ℤ) / 16 + 16 * 7) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 7 (by omega) t1047 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1050) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1051, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1051 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[19]: LSE_partial warp 0 k=8
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1052 = some ((t : ℤ) / 16 + 16 * 8) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 8 (by omega) t1052 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1055) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1056, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1056 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[20]: LSE_partial warp 0 k=9
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1057 = some ((t : ℤ) / 16 + 16 * 9) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 9 (by omega) t1057 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1060) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1061, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1061 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[21]: LSE_partial warp 0 k=10
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1062 = some ((t : ℤ) / 16 + 16 * 10) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 10 (by omega) t1062 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1065) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1066, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1066 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[22]: LSE_partial warp 0 k=11
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1067 = some ((t : ℤ) / 16 + 16 * 11) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 11 (by omega) t1067 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1070) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1071, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1071 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[23]: LSE_partial warp 0 k=12
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1072 = some ((t : ℤ) / 16 + 16 * 12) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 12 (by omega) t1072 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1075) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1076, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1076 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[24]: LSE_partial warp 0 k=13
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1077 = some ((t : ℤ) / 16 + 16 * 13) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 13 (by omega) t1077 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1080) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1081, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1081 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[25]: LSE_partial warp 0 k=14
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1082 = some ((t : ℤ) / 16 + 16 * 14) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 14 (by omega) t1082 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1085) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1086, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1086 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[26]: LSE_partial warp 0 k=15
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1087 = some ((t : ℤ) / 16 + 16 * 15) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 15 (by omega) t1087 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1090) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t96, t1091, t1013, t1016] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1091 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[12]: O_partial warp 0, s=0
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨h1, _⟩ := holdsInRV_pbin_and_elim hgd; have ⟨h24, h299⟩ := holdsInRV_pbin_and_elim h1
    obtain ⟨b, mb, hb, hmb, hns2, _, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, ht84, ht16, ht17, _, ht38, _⟩ :=
      evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
        (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
    have ht30 : evalIntRV rv (threadEnv L cid t) M₀ t30 = some (cid.y : ℤ) := by
      rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
    have ⟨hrow_lt, hcol3⟩ := elim_o_guard_core F hSafe he hg b mb ht5 ht17 ht30 hcxlt hseq0
      (fun hr => eval_o_h_w0 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) h299
    have ⟨hd0, hdH, hm0, hmS⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
    let s_f : Fin (sz.numSplits b) := ⟨0, by omega⟩
    let h_f : Fin sz.H := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    let i_f : Fin (sz.seqlen_q b) := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    have hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) := by dsimp [h_f]; omega
    have hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) := by dsimp [i_f]; omega
    obtain ⟨hbase, hb0, hh0, hi0, hd0'⟩ := eval_op_base_w0 F hSafe he hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have hshl := evalIntRV_shl64_of_hasMod64 (bas := .b) (k := 2) (hasMod64RV_of_mod hbase) (evalIntRV_const _ _ _ 2) (by decide)
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ _ =
        some ((paramInt L 8 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64) +
          cuStartOf L M₀ b * signedBits .w64 (paramInt L 40 .w64) +
          (i_f : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 56 .w64) +
          ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4)) * 4) % 2 ^ 64) :=
      evalIntRV_mod64_congr (evalIntRV_add64_of_hasMod64 (bas := .s)
        (hasMod64RV_of_eq (evalIntRV_env_param (rv := rv) he M₀ F.hload_8)) (hasMod64RV_of_mod hshl)) (by dsimp [s_f]; ring)
    have hidx : ({ view := 0, indices := [t96, .const 0, t1096, t1098, t1099] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4] := by
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hb0, evalIntRV_const, hh0, hi0, hd0', s_f]
    exact finish_oaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f ⟨(cid.y : ℤ) * 16 + (t : ℤ) % 16, by ring⟩ (by omega) hcol3 haddr hidx
  · -- R[13]: O_partial warp 0, s=1
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨h1, _⟩ := holdsInRV_pbin_and_elim hgd; have ⟨h24, h299⟩ := holdsInRV_pbin_and_elim h1
    obtain ⟨b, mb, hb, hmb, hns2, _, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, ht84, ht16, ht17, _, ht38, _⟩ :=
      evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
        (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
    have ht30 : evalIntRV rv (threadEnv L cid t) M₀ t30 = some (cid.y : ℤ) := by
      rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
    have ⟨hrow_lt, hcol3⟩ := elim_o_guard_core F hSafe he hg b mb ht5 ht17 ht30 hcxlt hseq0
      (fun hr => eval_o_h_w0 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) h299
    have ⟨hd0, hdH, hm0, hmS⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
    let s_f : Fin (sz.numSplits b) := ⟨1, by omega⟩
    let h_f : Fin sz.H := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    let i_f : Fin (sz.seqlen_q b) := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    have hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) := by dsimp [h_f]; omega
    have hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) := by dsimp [i_f]; omega
    obtain ⟨hbase, hb0, hh0, hi0, hd0'⟩ := eval_op_base_w0 F hSafe he hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have hso : HasMod64RV rv (threadEnv L cid t) M₀ (.var (.param 48 .w64)) ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64)) := by
      simpa [s_f] using hasMod64RV_of_signed (evalIntRV_env_param (rv := rv) he M₀ F.hload_48)
    have haddr := eval_op_addr_from_base F he b s_f h_f i_f hbase hso
    have hidx : ({ view := 0, indices := [t96, .const 1, t1096, t1098, t1099] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4] := by
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hb0, evalIntRV_const, hh0, hi0, hd0', s_f]
    exact finish_oaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f ⟨(cid.y : ℤ) * 16 + (t : ℤ) % 16, by ring⟩ (by omega) hcol3 haddr hidx
  · -- R[14]: O_partial warp 0, s=2
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨h1, _⟩ := holdsInRV_pbin_and_elim hgd; have ⟨h24, hnotOr⟩ := holdsInRV_pbin_and_elim h1
    obtain ⟨b, mb, hb, hmb, hns2, hnsle, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, ht84, ht16, ht17, ht23, ht38, _⟩ :=
      evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
        (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
    have ht23' : evalIntRV rv (threadEnv L cid t) M₀ t23 = some (sz.numSplits b : ℤ) := ht23
    have hlt3 := evalIntRV_setp_s32 (c := .lt) ht23' (evalIntRV_const _ _ _ 3)
    have hns3 : 3 ≤ (sz.numSplits b : ℤ) := by
      by_contra hlt
      have h1' : evalIntRV rv (threadEnv L cid t) M₀ t1101 = some 1 := by
        simpa [t1101, toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31),
          toSigned_w32_of_lt (by norm_num : (3 : ℤ) < 2 ^ 31), Cmp.eval, show (sz.numSplits b : ℤ) < 3 by omega] using hlt3
      exact absurd ((holdsInRV_iff_evalIntRV (evalIntRV_pnot_one (evalIntRV_pbin_or_left1 (b := t299) h1'))).mp hnotOr) (by decide)
    have h1149_0 : evalIntRV rv (threadEnv L cid t) M₀ t1101 = some 0 := by
      simpa [t1101, toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31),
        toSigned_w32_of_lt (by norm_num : (3 : ℤ) < 2 ^ 31), Cmp.eval, show ¬((sz.numSplits b : ℤ) < 3) by omega] using hlt3
    have ht30 : evalIntRV rv (threadEnv L cid t) M₀ t30 = some (cid.y : ℤ) := by
      rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
    have ⟨hrow_lt, hcol3⟩ := elim_o_guard_core_not1 F hSafe he hg b mb ht5 ht17 ht30 hcxlt hseq0
      (fun hr => eval_o_h_w0 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) (not_right1_of_pnot_or hnotOr)
    have ⟨hd0, hdH, hm0, hmS⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
    let s_f : Fin (sz.numSplits b) := ⟨2, by omega⟩
    let h_f : Fin sz.H := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    let i_f : Fin (sz.seqlen_q b) := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    have hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) := by dsimp [h_f]; omega
    have hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) := by dsimp [i_f]; omega
    obtain ⟨hbase, hb0, hh0, hi0, hd0'⟩ := eval_op_base_w0 F hSafe he hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have hso : HasMod64RV rv (threadEnv L cid t) M₀ t1102 ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64)) := by
      have hsh := evalIntRV_shl64_of_hasMod64 (bas := .b) (k := 1)
        (hasMod64RV_of_signed (evalIntRV_env_param (rv := rv) he M₀ F.hload_48)) (evalIntRV_const _ _ _ 1) (by decide)
      exact hasMod64RV_of_mod (evalIntRV_mod64_congr hsh (by dsimp [s_f]; ring))
    have haddr := eval_op_addr_from_base F he b s_f h_f i_f hbase hso
    have hidx : ({ view := 0, indices := [t96, .const 2, t1096, t1098, t1099] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4] := by
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hb0, evalIntRV_const, hh0, hi0, hd0', s_f]
    exact finish_oaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f ⟨(cid.y : ℤ) * 16 + (t : ℤ) % 16, by ring⟩ (by omega) hcol3 haddr hidx
  · -- R[15..18]: O_partial warp 0 main loop j=0,1,2,3
    exact op_main_read_lands F hSafe hL hcuts false 0 (by decide) rfl rfl rfl rfl rfl
      (fun he hi hlt => by vl_eval_rv)
      (fun {env} {_} {_} {iter} he hi hlt => by
        have h : evalIntRV rv env M₀ t1111 = some (((3 + (0 : ℤ) + (iter : ℤ) * 4) * signedBits .w64 (paramInt L 48 .w64)) % 2 ^ 64) := by vl_eval_rv
        exact hasMod64RV_of_mod h)
      (fun {env} {_} {_} {iter} {m} he hi hlt hm hm0 hm16 => by split_ifs <;> vl_eval_rv)
  · exact op_main_read_lands F hSafe hL hcuts false 1 (by decide) rfl rfl rfl rfl rfl
      (fun he hi hlt => by vl_eval_rv)
      (fun {env} {_} {_} {iter} he hi hlt => by
        have h : evalIntRV rv env M₀ t1125 = some (((3 + (1 : ℤ) + (iter : ℤ) * 4) * signedBits .w64 (paramInt L 48 .w64)) % 2 ^ 64) := by vl_eval_rv
        exact hasMod64RV_of_mod h)
      (fun {env} {_} {_} {iter} {m} he hi hlt hm hm0 hm16 => by split_ifs <;> vl_eval_rv)
  · exact op_main_read_lands F hSafe hL hcuts false 2 (by decide) rfl rfl rfl rfl rfl
      (fun he hi hlt => by vl_eval_rv)
      (fun {env} {_} {_} {iter} he hi hlt => by
        have h : evalIntRV rv env M₀ t1130 = some (((3 + (2 : ℤ) + (iter : ℤ) * 4) * signedBits .w64 (paramInt L 48 .w64)) % 2 ^ 64) := by vl_eval_rv
        exact hasMod64RV_of_mod h)
      (fun {env} {_} {_} {iter} {m} he hi hlt hm hm0 hm16 => by split_ifs <;> vl_eval_rv)
  · exact op_main_read_lands F hSafe hL hcuts false 3 (by decide) rfl rfl rfl rfl rfl
      (fun he hi hlt => by vl_eval_rv)
      (fun {env} {_} {_} {iter} he hi hlt => by
        have h : evalIntRV rv env M₀ t1135 = some (((3 + (3 : ℤ) + (iter : ℤ) * 4) * signedBits .w64 (paramInt L 48 .w64)) % 2 ^ 64) := by vl_eval_rv
        exact hasMod64RV_of_mod h)
      (fun {env} {_} {_} {iter} {m} he hi hlt hm hm0 hm16 => by split_ifs <;> vl_eval_rv)
  · -- R[19]: O_partial warp 0 rem loop
    exact op_rem_read_lands F hSafe hL hcuts false rfl rfl rfl rfl rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · -- R[41]: LSE_partial warps 1..7 k=0
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t36 = some ((t : ℤ) / 16 + 16 * 0) := by
      rw [show (t : ℤ) / 16 + 16 * (0 : ℤ) = (t : ℤ) / 16 by omega]; exact (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 0 (by omega) t36 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1160) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1005, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1005 = some (s_f : ℤ) := by rw [hsf]; simpa using hS0
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[42]: LSE_partial warps 1..7 k=1
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1017 = some ((t : ℤ) / 16 + 16 * 1) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 1 (by omega) t1017 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1172) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1021, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1021 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[43]: LSE_partial warps 1..7 k=2
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1022 = some ((t : ℤ) / 16 + 16 * 2) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 2 (by omega) t1022 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1173) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1026, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1026 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[44]: LSE_partial warps 1..7 k=3
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1027 = some ((t : ℤ) / 16 + 16 * 3) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 3 (by omega) t1027 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1174) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1031, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1031 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[45]: LSE_partial warps 1..7 k=4
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1032 = some ((t : ℤ) / 16 + 16 * 4) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 4 (by omega) t1032 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1175) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1036, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1036 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[46]: LSE_partial warps 1..7 k=5
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1037 = some ((t : ℤ) / 16 + 16 * 5) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 5 (by omega) t1037 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1176) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1041, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1041 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[47]: LSE_partial warps 1..7 k=6
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1042 = some ((t : ℤ) / 16 + 16 * 6) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 6 (by omega) t1042 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1177) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1046, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1046 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[48]: LSE_partial warps 1..7 k=7
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1047 = some ((t : ℤ) / 16 + 16 * 7) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 7 (by omega) t1047 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1178) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1051, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1051 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[49]: LSE_partial warps 1..7 k=8
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1052 = some ((t : ℤ) / 16 + 16 * 8) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 8 (by omega) t1052 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1179) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1056, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1056 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[50]: LSE_partial warps 1..7 k=9
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1057 = some ((t : ℤ) / 16 + 16 * 9) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 9 (by omega) t1057 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1180) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1061, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1061 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[51]: LSE_partial warps 1..7 k=10
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1062 = some ((t : ℤ) / 16 + 16 * 10) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 10 (by omega) t1062 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1181) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1066, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1066 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[52]: LSE_partial warps 1..7 k=11
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1067 = some ((t : ℤ) / 16 + 16 * 11) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 11 (by omega) t1067 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1182) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1071, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1071 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[53]: LSE_partial warps 1..7 k=12
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1072 = some ((t : ℤ) / 16 + 16 * 12) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 12 (by omega) t1072 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1183) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1076, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1076 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[54]: LSE_partial warps 1..7 k=13
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1077 = some ((t : ℤ) / 16 + 16 * 13) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 13 (by omega) t1077 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1184) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1081, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1081 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[55]: LSE_partial warps 1..7 k=14
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1082 = some ((t : ℤ) / 16 + 16 * 14) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 14 (by omega) t1082 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1185) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1086, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1086 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[56]: LSE_partial warps 1..7 k=15
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨hG, _⟩ := holdsInRV_pbin_and_elim hgd
    have htS : evalIntRV rv (threadEnv L cid t) M₀ t1087 = some ((t : ℤ) / 16 + 16 * 15) := by
      have ht36 := (evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt).2.2
      vl_eval_rv
    obtain ⟨b, mb, s_f, h_f, i_f, hb, hmb, hsf, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_read_guard_k F hSafe hL hcuts hg 15 (by omega) t1087 htS hG
    obtain ⟨hRb, h0, hS0, h2, h3⟩ := eval_lse_read_shared_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (t1186) =
        some ((paramInt L 72 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) + (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64) :=
      eval_lse_addr_from_base F he b s_f h_f i_f hRb (by rw [hsf]; exact htS)
    have hidx : ({ view := 1, indices := [t713, t1091, t1168, t1171] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ t1091 = some (s_f : ℤ) := by rw [hsf]; vl_eval_rv
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
    exact finish_lseaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f haddr hidx
  · -- R[27]: O_partial warps 1..7, s=0
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨h1, _⟩ := holdsInRV_pbin_and_elim hgd; have ⟨h24, h852⟩ := holdsInRV_pbin_and_elim h1
    obtain ⟨b, mb, hb, hmb, hns2, _, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, ht84, ht16, ht17, _, ht38, _⟩ :=
      evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
        (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
    have ht754 : evalIntRV rv (threadEnv L cid t) M₀ t685 = some (cid.y : ℤ) := by
      rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
    have ⟨hrow_lt, hcol3⟩ := elim_o_guard_core F hSafe he hg b mb ht5 ht17 ht754 hcxlt hseq0
      (fun hr => eval_o_h_w1 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) h852
    have ⟨hd0, hdH, hm0, hmS⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
    let s_f : Fin (sz.numSplits b) := ⟨0, by omega⟩
    let h_f : Fin sz.H := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    let i_f : Fin (sz.seqlen_q b) := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    have hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) := by dsimp [h_f]; omega
    have hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) := by dsimp [i_f]; omega
    obtain ⟨hbase, hb0, hh0, hi0, hd0'⟩ := eval_op_base_w1 F hSafe he hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have hshl := evalIntRV_shl64_of_hasMod64 (bas := .b) (k := 2) (hasMod64RV_of_mod hbase) (evalIntRV_const _ _ _ 2) (by decide)
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ _ =
        some ((paramInt L 8 .w64 + ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64) +
          cuStartOf L M₀ b * signedBits .w64 (paramInt L 40 .w64) +
          (i_f : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
          (h_f : ℤ) * signedBits .w64 (paramInt L 56 .w64) +
          ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4)) * 4) % 2 ^ 64) :=
      evalIntRV_mod64_congr (evalIntRV_add64_of_hasMod64 (bas := .s)
        (hasMod64RV_of_eq (evalIntRV_env_param (rv := rv) he M₀ F.hload_8)) (hasMod64RV_of_mod hshl)) (by dsimp [s_f]; ring)
    have hidx : ({ view := 0, indices := [t713, .const 0, t1191, t1193, t1194] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4] := by
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hb0, evalIntRV_const, hh0, hi0, hd0', s_f]
    exact finish_oaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f ⟨(cid.y : ℤ) * 16 + (t : ℤ) % 16, by ring⟩ (by omega) hcol3 haddr hidx
  · -- R[28]: O_partial warps 1..7, s=1
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨h1, _⟩ := holdsInRV_pbin_and_elim hgd; have ⟨h24, h852⟩ := holdsInRV_pbin_and_elim h1
    obtain ⟨b, mb, hb, hmb, hns2, _, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, ht84, ht16, ht17, _, ht38, _⟩ :=
      evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
        (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
    have ht754 : evalIntRV rv (threadEnv L cid t) M₀ t685 = some (cid.y : ℤ) := by
      rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
    have ⟨hrow_lt, hcol3⟩ := elim_o_guard_core F hSafe he hg b mb ht5 ht17 ht754 hcxlt hseq0
      (fun hr => eval_o_h_w1 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) h852
    have ⟨hd0, hdH, hm0, hmS⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
    let s_f : Fin (sz.numSplits b) := ⟨1, by omega⟩
    let h_f : Fin sz.H := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    let i_f : Fin (sz.seqlen_q b) := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    have hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) := by dsimp [h_f]; omega
    have hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) := by dsimp [i_f]; omega
    obtain ⟨hbase, hb0, hh0, hi0, hd0'⟩ := eval_op_base_w1 F hSafe he hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have hso : HasMod64RV rv (threadEnv L cid t) M₀ (.var (.param 48 .w64)) ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64)) := by
      simpa [s_f] using hasMod64RV_of_signed (evalIntRV_env_param (rv := rv) he M₀ F.hload_48)
    have haddr := eval_op_addr_from_base F he b s_f h_f i_f hbase hso
    have hidx : ({ view := 0, indices := [t713, .const 1, t1191, t1193, t1194] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4] := by
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hb0, evalIntRV_const, hh0, hi0, hd0', s_f]
    exact finish_oaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f ⟨(cid.y : ℤ) * 16 + (t : ℤ) % 16, by ring⟩ (by omega) hcol3 haddr hidx
  · -- R[29]: O_partial warps 1..7, s=2
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ⟨h1, _⟩ := holdsInRV_pbin_and_elim hgd; have ⟨h24, hnotOr⟩ := holdsInRV_pbin_and_elim h1
    obtain ⟨b, mb, hb, hmb, hns2, hnsle, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, ht84, ht16, ht17, ht23, ht38, _⟩ :=
      evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
        (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
    have ht23' : evalIntRV rv (threadEnv L cid t) M₀ t23 = some (sz.numSplits b : ℤ) := ht23
    have hlt3 := evalIntRV_setp_s32 (c := .lt) ht23' (evalIntRV_const _ _ _ 3)
    have hns3 : 3 ≤ (sz.numSplits b : ℤ) := by
      by_contra hlt
      have h1' : evalIntRV rv (threadEnv L cid t) M₀ t1101 = some 1 := by
        simpa [t1101, toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31),
          toSigned_w32_of_lt (by norm_num : (3 : ℤ) < 2 ^ 31), Cmp.eval, show (sz.numSplits b : ℤ) < 3 by omega] using hlt3
      exact absurd ((holdsInRV_iff_evalIntRV (evalIntRV_pnot_one (evalIntRV_pbin_or_left1 (b := t784) h1'))).mp hnotOr) (by decide)
    have h1149_0 : evalIntRV rv (threadEnv L cid t) M₀ t1101 = some 0 := by
      simpa [t1101, toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31),
        toSigned_w32_of_lt (by norm_num : (3 : ℤ) < 2 ^ 31), Cmp.eval, show ¬((sz.numSplits b : ℤ) < 3) by omega] using hlt3
    have ht754 : evalIntRV rv (threadEnv L cid t) M₀ t685 = some (cid.y : ℤ) := by
      rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
    have ⟨hrow_lt, hcol3⟩ := elim_o_guard_core_not1 F hSafe he hg b mb ht5 ht17 ht754 hcxlt hseq0
      (fun hr => eval_o_h_w1 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) (not_right1_of_pnot_or hnotOr)
    have ⟨hd0, hdH, hm0, hmS⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
    let s_f : Fin (sz.numSplits b) := ⟨2, by omega⟩
    let h_f : Fin sz.H := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    let i_f : Fin (sz.seqlen_q b) := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    have hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) := by dsimp [h_f]; omega
    have hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) := by dsimp [i_f]; omega
    obtain ⟨hbase, hb0, hh0, hi0, hd0'⟩ := eval_op_base_w1 F hSafe he hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
    have hso : HasMod64RV rv (threadEnv L cid t) M₀ t1102 ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64)) := by
      have hsh := evalIntRV_shl64_of_hasMod64 (bas := .b) (k := 1)
        (hasMod64RV_of_signed (evalIntRV_env_param (rv := rv) he M₀ F.hload_48)) (evalIntRV_const _ _ _ 1) (by decide)
      exact hasMod64RV_of_mod (evalIntRV_mod64_congr hsh (by dsimp [s_f]; ring))
    have haddr := eval_op_addr_from_base F he b s_f h_f i_f hbase hso
    have hidx : ({ view := 0, indices := [t713, .const 2, t1191, t1193, t1194] } : ViewElem).indicesAtRV rv (threadEnv L cid t) M₀ =
        some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4] := by
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, hb0, evalIntRV_const, hh0, hi0, hd0', s_f]
    exact finish_oaccum_read_vl cfg F hlay rfl rfl b s_f h_f i_f ⟨(cid.y : ℤ) * 16 + (t : ℤ) % 16, by ring⟩ (by omega) hcol3 haddr hidx
  · exact op_main_read_lands F hSafe hL hcuts true 0 (by decide) rfl rfl rfl rfl rfl
      (fun he hi hlt => by vl_eval_rv)
      (fun {env} {_} {_} {iter} he hi hlt => by
        have h : evalIntRV rv env M₀ t1111 = some (((3 + (0 : ℤ) + (iter : ℤ) * 4) * signedBits .w64 (paramInt L 48 .w64)) % 2 ^ 64) := by vl_eval_rv
        exact hasMod64RV_of_mod h)
      (fun {env} {_} {_} {iter} {m} he hi hlt hm hm0 hm16 => by split_ifs <;> vl_eval_rv)
  · exact op_main_read_lands F hSafe hL hcuts true 1 (by decide) rfl rfl rfl rfl rfl
      (fun he hi hlt => by vl_eval_rv)
      (fun {env} {_} {_} {iter} he hi hlt => by
        have h : evalIntRV rv env M₀ t1125 = some (((3 + (1 : ℤ) + (iter : ℤ) * 4) * signedBits .w64 (paramInt L 48 .w64)) % 2 ^ 64) := by vl_eval_rv
        exact hasMod64RV_of_mod h)
      (fun {env} {_} {_} {iter} {m} he hi hlt hm hm0 hm16 => by split_ifs <;> vl_eval_rv)
  · exact op_main_read_lands F hSafe hL hcuts true 2 (by decide) rfl rfl rfl rfl rfl
      (fun he hi hlt => by vl_eval_rv)
      (fun {env} {_} {_} {iter} he hi hlt => by
        have h : evalIntRV rv env M₀ t1130 = some (((3 + (2 : ℤ) + (iter : ℤ) * 4) * signedBits .w64 (paramInt L 48 .w64)) % 2 ^ 64) := by vl_eval_rv
        exact hasMod64RV_of_mod h)
      (fun {env} {_} {_} {iter} {m} he hi hlt hm hm0 hm16 => by split_ifs <;> vl_eval_rv)
  · exact op_main_read_lands F hSafe hL hcuts true 3 (by decide) rfl rfl rfl rfl rfl
      (fun he hi hlt => by vl_eval_rv)
      (fun {env} {_} {_} {iter} he hi hlt => by
        have h : evalIntRV rv env M₀ t1135 = some (((3 + (3 : ℤ) + (iter : ℤ) * 4) * signedBits .w64 (paramInt L 48 .w64)) % 2 ^ 64) := by vl_eval_rv
        exact hasMod64RV_of_mod h)
      (fun {env} {_} {_} {iter} {m} he hi hlt hm hm0 hm16 => by split_ifs <;> vl_eval_rv)
  · exact op_rem_read_lands F hSafe hL hcuts true rfl rfl rfl rfl rfl

/-! ### Cut lines (`cuts_hold_under_safe`) -/


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«2bf9be86c6».Structural
