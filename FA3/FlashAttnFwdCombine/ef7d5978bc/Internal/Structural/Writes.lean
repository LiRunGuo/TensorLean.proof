import FA3.FlashAttnFwdCombine.ef7d5978bc.Internal.Structural.Core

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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi5ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«ef7d5978bc».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem elim_lse_write_guard {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 32 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (hg : InGrid L 256 cid t)
    {tY : SymTerm} {wG : SymTerm}
    (htY : evalIntRV rv (threadEnv L cid t) M₀ tY = some (cid.y : ℤ))
    (hgd : HoldsInRV rv (threadEnv L cid t) M₀
      (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) t24
        (.app1 .pnot (.app2 (.setp .ne ⟨.s, .w32⟩) tY (.const 0)))) t40) wG)) :
    ∃ (b : Fin sz.B) (mb : ℕ) (h_f : Fin sz.H) (i_f : Fin (sz.seqlen_q b)),
      ctaBidb L rv cid = (b : ℤ) ∧ ctaMBlock L rv cid = (mb : ℤ) ∧ cid.y = 0 ∧ (t : ℤ) % 16 = 0 ∧
      (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) ∧
      (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) ∧
      (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t2 = some (b : ℤ) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t5 = some (mb : ℤ) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t14 = some (cuStartOf L M₀ b) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t84 = some (cuStartOf L M₀ b) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t16 = some (sz.seqlen_q b : ℤ) ∧
      evalIntRV rv (threadEnv L cid t) M₀ t38 = some (sz.seqlen_q b : ℤ) := by
  have he := envAgrees_threadEnv L cid t
  have ⟨h1, _⟩ := holdsInRV_pbin_and_elim hgd
  have ⟨h11, h40⟩ := holdsInRV_pbin_and_elim h1
  have ⟨h24, hny⟩ := holdsInRV_pbin_and_elim h11
  obtain ⟨b, mb, hb, hmb, hns2, hnsle, hcxlt, hseq0, hcx31, hcy31, hcz31, ht2, ht5, ht14, ht84, ht16, ht17, ht23, ht38, _⟩ :=
    evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
  have hcy0 : cid.y = 0 := by
    have h := evalIntRV_setp_s32 (c := .ne) htY (evalIntRV_const _ _ _ 0)
    have hp := evalIntRV_pnot h
    rw [holdsInRV_iff_evalIntRV hp] at hny
    simp only [toSigned_w32_of_lt hcy31, toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] at hny
    simp at hny; exact hny
  have ht_lt : t < 256 := hg.2.2.2
  have ⟨ht32, ht33, ht36⟩ := evalIntRV_vl_tid_div_mod16 (rv := rv) (M := M₀) he ht_lt
  have hbm_lt := (hSafe.2.1.1 b).2
  have ht34 := evalIntRV_setp_s32 (c := .ne) ht33 (evalIntRV_const _ _ _ 0)
  have ht35 := evalIntRV_shl32_exact (bas := .b) (k := 4) ht5 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  have ht37 := evalIntRV_add32_exact (bas := .s) ht35 ht36 (by omega) (by omega)
  have hH_eq := F.hH_eq; have hmax_lt := F.hmax_idx_lt b
  have ht39 := evalIntRV_mulLo32_exact (bas := .s) (evalIntRV_env_param (rv := rv) he M₀ F.hload_88) ht38
    (by rw [hH_eq]; positivity) (by rw [hH_eq]; omega)
  have hge := evalIntRV_setp_s32 (c := .ge) ht37 ht39
  have hor := evalIntRV_pbin_or ht34 hge
  have hp40 := evalIntRV_pnot hor
  have h40v := (holdsInRV_iff_evalIntRV hp40).mp h40
  have hrow_lt31 : (mb : ℤ) * 2 ^ 4 + (t : ℤ) / 16 < 2 ^ 31 := by omega
  have hmx_lt31 : paramInt L 88 .w32 * (sz.seqlen_q b : ℤ) < 2 ^ 31 := by rw [hH_eq]; exact hmax_lt
  simp only [toSigned_w32_of_lt (by omega : (t : ℤ) % 16 < 2 ^ 31),
    toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31),
    toSigned_w32_of_lt hrow_lt31, toSigned_w32_of_lt hmx_lt31, Cmp.eval] at h40v
  have htmod : (t : ℤ) % 16 = 0 := by
    by_contra hne; simp [hne] at h40v
  have hrow_lt : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by
    rw [hH_eq] at h40v; simp [htmod] at h40v; omega
  have ⟨hd0, hdH, hm0, hmS⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
  refine ⟨b, mb, ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)).toNat, by omega⟩,
    ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ)).toNat, by omega⟩,
    hb, hmb, hcy0, htmod, hrow_lt, by dsimp; omega, by dsimp; omega, ht2, ht5, ht14, ht84, ht16, ht38⟩


private theorem eval_o_base_w0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 32 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hg : InGrid L 256 cid t)
    (b : Fin sz.B) (mb : ℕ) (h_f : Fin sz.H) (i_f : Fin (sz.seqlen_q b))
    (hb : ctaBidb L rv cid = (b : ℤ)) (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hrow_lt : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (hcol3 : (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ))
    (hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ))
    (hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ))
    (ht2 : evalIntRV rv (threadEnv L cid t) M₀ t2 = some (b : ℤ))
    (ht5 : evalIntRV rv (threadEnv L cid t) M₀ t5 = some (mb : ℤ))
    (ht14 : evalIntRV rv (threadEnv L cid t) M₀ t14 = some (cuStartOf L M₀ b))
    (ht84 : evalIntRV rv (threadEnv L cid t) M₀ t84 = some (cuStartOf L M₀ b))
    (ht16 : evalIntRV rv (threadEnv L cid t) M₀ t16 = some (sz.seqlen_q b : ℤ))
    (ht38 : evalIntRV rv (threadEnv L cid t) M₀ t38 = some (sz.seqlen_q b : ℤ)) :
    evalIntRV rv (threadEnv L cid t) M₀ (t310) =
      some ((paramInt L 120 .w64 + (cuStartOf L M₀ b * signedBits .w64 (paramInt L 128 .w64) +
        (i_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
        (h_f : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
        ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4)) * 2) % 2 ^ 64) := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have hseq0 : 0 < (sz.seqlen_q b : ℤ) := by have := i_f.2; omega
  vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb

private theorem eval_o_base_w1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 16 64 32 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hg : InGrid L 256 cid t)
    (b : Fin sz.B) (mb : ℕ) (h_f : Fin sz.H) (i_f : Fin (sz.seqlen_q b))
    (hb : ctaBidb L rv cid = (b : ℤ)) (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hrow_lt : (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ))
    (hcol3 : (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ))
    (hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ))
    (hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ))
    (ht2 : evalIntRV rv (threadEnv L cid t) M₀ t2 = some (b : ℤ))
    (ht5 : evalIntRV rv (threadEnv L cid t) M₀ t5 = some (mb : ℤ))
    (ht14 : evalIntRV rv (threadEnv L cid t) M₀ t14 = some (cuStartOf L M₀ b))
    (ht84 : evalIntRV rv (threadEnv L cid t) M₀ t84 = some (cuStartOf L M₀ b))
    (ht16 : evalIntRV rv (threadEnv L cid t) M₀ t16 = some (sz.seqlen_q b : ℤ))
    (ht38 : evalIntRV rv (threadEnv L cid t) M₀ t38 = some (sz.seqlen_q b : ℤ)) :
    evalIntRV rv (threadEnv L cid t) M₀ (t676) =
      some ((paramInt L 120 .w64 + (cuStartOf L M₀ b * signedBits .w64 (paramInt L 128 .w64) +
        (i_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
        (h_f : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
        ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4)) * 2) % 2 ^ 64) := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have hseq0 : 0 < (sz.seqlen_q b : ℤ) := by have := i_f.2; omega
  vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb

private theorem o_write_lands_k {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits}
    {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 32 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    {w : WriteEventSummary} (isW1 : Bool) (k : ℕ) (hk : k < 2)
    {tD : SymTerm}
    (hloop : w.loop = none) (hbytes : w.bytes = 4) (hspan : w.span = 2)
    (hguard : w.guard = if isW1 then t669 else t301)
    (haddr_eq : w.addr = if k = 0 then (if isW1 then t676 else t310)
      else .app2 (.ibin .add ⟨.b, .w64⟩) (if isW1 then t676 else t310) (.const 4))
    (helem : w.elem = { view := 0, indices := [t314, t348, t355, tD] })
    (htD : ∀ (cid : Dim3) (t : ℕ), InGrid L 256 cid t →
      (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ tD = some ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + (k : ℤ) * 2)) :
    summary.WriteEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv w := by
  intro cid t hg; refine ⟨by rw [hloop]; trivial, fun iter hit hgd layout hlay => ?_⟩
  rw [hloop] at hit hgd; have hiter0 : iter = 0 := hit; subst hiter0
  simp only [LoopSummary.envAt, hguard] at hgd
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have ⟨b, mb, hrow_lt, hcol3, hb, hmb, hseq0, ht2, ht5, ht14, ht84, ht16, ht38⟩ :
      ∃ (b : Fin sz.B) (mb : ℕ),
        (mb : ℤ) * 16 + (t : ℤ) / 16 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) ∧
        (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ) ∧
        ctaBidb L rv cid = (b : ℤ) ∧ ctaMBlock L rv cid = (mb : ℤ) ∧ 0 < (sz.seqlen_q b : ℤ) ∧
        evalIntRV rv (threadEnv L cid t) M₀ t2 = some (b : ℤ) ∧
        evalIntRV rv (threadEnv L cid t) M₀ t5 = some (mb : ℤ) ∧
        evalIntRV rv (threadEnv L cid t) M₀ t14 = some (cuStartOf L M₀ b) ∧
        evalIntRV rv (threadEnv L cid t) M₀ t84 = some (cuStartOf L M₀ b) ∧
        evalIntRV rv (threadEnv L cid t) M₀ t16 = some (sz.seqlen_q b : ℤ) ∧
        evalIntRV rv (threadEnv L cid t) M₀ t38 = some (sz.seqlen_q b : ℤ) := by
    cases isW1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hgd
      have ⟨h1, _⟩ := holdsInRV_pbin_and_elim hgd; have ⟨h24, h299⟩ := holdsInRV_pbin_and_elim h1
      obtain ⟨b, mb, hb, hmb, _, _, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, ht84, ht16, ht17, _, ht38, _⟩ :=
        evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
          (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
      have ht30 : evalIntRV rv (threadEnv L cid t) M₀ t30 = some (cid.y : ℤ) := by
        rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
      have ⟨hr, hc⟩ := elim_o_guard_core F hSafe he hg b mb ht5 ht17 ht30 hcxlt hseq0
        (fun hr => eval_o_h_w0 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) h299
      exact ⟨b, mb, hr, hc, hb, hmb, hseq0, ht2, ht5, ht14, ht84, ht16, ht38⟩
    · simp only [↓reduceIte] at hgd
      have ⟨h1, _⟩ := holdsInRV_pbin_and_elim hgd; have ⟨h24, h852⟩ := holdsInRV_pbin_and_elim h1
      obtain ⟨b, mb, hb, hmb, _, _, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, ht84, ht16, ht17, _, ht38, _⟩ :=
        evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
          (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
      have ht754 : evalIntRV rv (threadEnv L cid t) M₀ t568 = some (cid.y : ℤ) := by
        rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
      have ⟨hr, hc⟩ := elim_o_guard_core F hSafe he hg b mb ht5 ht17 ht754 hcxlt hseq0
        (fun hr => eval_o_h_w1 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) h852
      exact ⟨b, mb, hr, hc, hb, hmb, hseq0, ht2, ht5, ht14, ht84, ht16, ht38⟩
  have ⟨hd0, hdH, hm0, hmS⟩ := div_lt_of_mul_lt (by omega) (by omega) hrow_lt
  let h_f : Fin sz.H := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ)).toNat, by omega⟩
  let i_f : Fin (sz.seqlen_q b) := ⟨(((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ)).toNat, by omega⟩
  let col : ℤ := (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + (k : ℤ) * 2
  have hh : (h_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) / (sz.seqlen_q b : ℤ) := by dsimp [h_f]; omega
  have hi : (i_f : ℤ) = ((mb : ℤ) * 16 + (t : ℤ) / 16) % (sz.seqlen_q b : ℤ) := by dsimp [i_f]; omega
  have ⟨h0, h1, h2⟩ := eval_o_idx_bih F hSafe hg b mb h_f i_f hb hmb hrow_lt hh hi ht2 ht5 ht14 ht84 ht16 ht38
  have hbase : evalIntRV rv (threadEnv L cid t) M₀ (if isW1 then t676 else t310) =
      some ((paramInt L 120 .w64 + (cuStartOf L M₀ b * signedBits .w64 (paramInt L 128 .w64) +
        (i_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
        (h_f : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
        ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4)) * 2) % 2 ^ 64) := by
    cases isW1
    · exact eval_o_base_w0 F hSafe hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
    · exact eval_o_base_w1 F hSafe hg b mb h_f i_f hb hmb hrow_lt hcol3 hh hi ht2 ht5 ht14 ht84 ht16 ht38
  have haddr : evalIntRV rv (threadEnv L cid t) M₀ w.addr =
      some ((paramInt L 120 .w64 + (cuStartOf L M₀ b * signedBits .w64 (paramInt L 128 .w64) +
        (i_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
        (h_f : ℤ) * signedBits .w64 (paramInt L 136 .w64) + col) * 2) % 2 ^ 64) := by
    rw [haddr_eq]
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte]; rw [hbase, Option.some.injEq]; dsimp [col]; ring_nf
    · simp only [hk0, ↓reduceIte]
      have hk1 : k = 1 := by omega
      have hadd := evalIntRV_add64_of_hasMod64 (bas := .b) (hasMod64RV_of_mod hbase)
        (hasMod64RV_of_eq (evalIntRV_const rv (threadEnv L cid t) M₀ 4))
      exact evalIntRV_mod64_congr hadd (by dsimp [col]; rw [hk1]; ring)
  have h3 : evalIntRV rv (threadEnv L cid t) M₀ tD = some col := htD cid t hg hcol3
  have hidx : w.elem.indicesAtRV rv (threadEnv L cid t) M₀ = some [(b : ℤ), (i_f : ℤ), (h_f : ℤ), col] := by
    rw [helem]; simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2, h3]
  rw [hloop]; dsimp only [LoopSummary.envAt]
  exact finish_o_write_f16_vl cfg rfl F hlay (by rw [helem]) hbytes hspan b i_f h_f
    ⟨(cid.y : ℤ) * 32 + ((t : ℤ) % 16) * 2 + (k : ℤ), by dsimp [col]; omega⟩
    (by dsimp [col]; omega) (by dsimp [col]; omega) haddr hidx

theorem writes_land :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
      (rv : RunVal 𝕜),
      SafeVarlen L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ w ∈ summary.writes, summary.WriteEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv w := by
  intro L M₀ sz s_st i_in rv hSafe hL hM _ hpre hcuts w hw
  let F := launch_pre_facts hL hM hpre
  change w ∈ summary.writes at hw; dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  have hDv_lt := F.hDv_lt
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · -- writes[0]: LSE warp 0
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ht30 : evalIntRV rv (threadEnv L cid t) M₀ t30 = some (cid.y : ℤ) := by
      rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
    obtain ⟨b, mb, h_f, i_f, hb, hmb, hcy0, htmod, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_write_guard F hSafe hL hcuts hg ht30 hgd
    have hseq0 : 0 < (sz.seqlen_q b : ℤ) := by have := i_f.2; omega
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 152 Width.w64)) t89) =
        some ((paramInt L 152 .w64 + (cuStartOf L M₀ b + (i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64) := by
      vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
    have hidx : ({ view := 1, indices := [t96, SymTerm.app3 Fn3.selp t90 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) (SymTerm.app3 Fn3.selp t105 t106 t67)) t116, t127] } : ViewElem).indicesAtRV
        rv (threadEnv L cid t) M₀ = some [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h0 : evalIntRV rv (threadEnv L cid t) M₀ (t96) = some (b : ℤ) := by
        vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ (SymTerm.app3 Fn3.selp t90 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) (SymTerm.app3 Fn3.selp t105 t106 t67)) t116) = some (h_f : ℤ) := by
        vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
      have h2 : evalIntRV rv (threadEnv L cid t) M₀ (t127) = some (i_f : ℤ) := by
        vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2]
    exact finish_lse_write_vl cfg F hlay rfl rfl rfl b h_f i_f haddr hidx
  · exact o_write_lands_k F hSafe hL hcuts false 0 (by decide) rfl rfl rfl rfl rfl rfl fun cid t hg hcol3 => by
      have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2; rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
  · exact o_write_lands_k F hSafe hL hcuts false 1 (by decide) rfl rfl rfl rfl rfl rfl fun cid t hg hcol3 => by
      have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2; rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
  · -- writes[3]: LSE warps 1..7
    intro cid t hg; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
    have ht754 : evalIntRV rv (threadEnv L cid t) M₀ t568 = some (cid.y : ℤ) := by
      rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
    obtain ⟨b, mb, h_f, i_f, hb, hmb, hcy0, htmod, hrow_lt, hh, hi, ht2, ht5, ht14, ht84, ht16, ht38⟩ :=
      elim_lse_write_guard F hSafe hL hcuts hg ht754 hgd
    have hseq0 : 0 < (sz.seqlen_q b : ℤ) := by have := i_f.2; omega
    have haddr : evalIntRV rv (threadEnv L cid t) M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 152 Width.w64)) t594) =
        some ((paramInt L 152 .w64 + (cuStartOf L M₀ b + (i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64) := by
      vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
    have hidx : ({ view := 1, indices := [t596, SymTerm.app3 Fn3.selp t90 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) (SymTerm.app3 Fn3.selp t604 t605 t67)) t615, SymTerm.app3 Fn3.selp t90 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) (SymTerm.app3 Fn3.selp t604 t616 t86)) t623] } : ViewElem).indicesAtRV
        rv (threadEnv L cid t) M₀ = some [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
      have h0 : evalIntRV rv (threadEnv L cid t) M₀ (t596) = some (b : ℤ) := by
        vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ (SymTerm.app3 Fn3.selp t90 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) (SymTerm.app3 Fn3.selp t604 t605 t67)) t615) = some (h_f : ℤ) := by
        vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
      have h2 : evalIntRV rv (threadEnv L cid t) M₀ (SymTerm.app3 Fn3.selp t90 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) (SymTerm.app3 Fn3.selp t604 t616 t86)) t623) = some (i_f : ℤ) := by
        vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
      simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, h0, h1, h2]
    exact finish_lse_write_vl cfg F hlay rfl rfl rfl b h_f i_f haddr hidx
  · exact o_write_lands_k F hSafe hL hcuts true 0 (by decide) rfl rfl rfl rfl rfl rfl fun cid t hg hcol3 => by
      have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2; rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
  · exact o_write_lands_k F hSafe hL hcuts true 1 (by decide) rfl rfl rfl rfl rfl rfl fun cid t hg hcol3 => by
      have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2; rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv

private theorem noPadding_writes :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
      SafeVarlen L M₀ sz rv → summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter →
      HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s_st i_in rv hSafe hL hM hsp hpre hcuts layout hlay o ho cid t iter hg hit hgd idx hidx
  have hland := writes_land L M₀ sz s_st i_in rv hSafe hL hM hsp hpre hcuts w hw cid t hg
  obtain ⟨_, hbody⟩ := hland
  obtain ⟨view, hvo, _, _, idx', hidx', _, _, hsp0, _, hcases⟩ := hbody iter hit hgd layout hlay
  rw [ho, Option.some.injEq] at hvo; subst hvo
  rw [hidx, Option.some.injEq] at hidx'; subst hidx'
  rcases hcases with hin | ⟨hbuf, _⟩
  · exact ⟨0, hsp0, (hin 0 hsp0).1⟩
  · exfalso
    dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec] at hlay
    injection hlay with hlay; subst hlay
    change w ∈ summary.writes at hw; dsimp only [summary] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at ho
        injection ho with ho; subst ho
        exact Bool.noConfusion hbuf

theorem output_places :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
      SafeVarlen L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv → summary.WritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv →
      CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ → summary.PreservesUnwrittenRV L M₀ M₁ rv →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
        ∀ idx : view.shape.Index,
          eval binding params L M₁ (view.var[idx] + f_layout[idx]) =
            eval binding params L M₀ (view.var[idx] + f_layout[idx]) :=
  summary.outputPlacesRV_of_noPadding (memSpec (𝕜 := 𝕜)) noPadding_writes

private theorem o_write_aligned2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    (F : PreFactsVL 16 64 32 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (isW1 : Bool) (k : ℕ) (hk : k < 2) {tD : SymTerm} {cid : Dim3} {t : ℕ} {idx : List ℤ}
    (hg : InGrid L 256 cid t)
    (hgd : HoldsInRV rv (threadEnv L cid t) M₀ (if isW1 then t669 else t301))
    (hidx : ({ view := 0, indices := [t314, t348, t355, tD] } : ViewElem).indicesAtRV
      rv (threadEnv L cid t) M₀ = some idx)
    (htD : (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ tD = some ((cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + (k : ℤ) * 2)) :
    idx ≠ [] ∧ ((2 : ℕ) : ℤ) ∣ idx.getLastD 0 := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have hcol3 : (cid.y : ℤ) * 64 + ((t : ℤ) % 16) * 4 + 3 < (sz.Dv : ℤ) := by
    cases isW1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hgd
      have ⟨h1, _⟩ := holdsInRV_pbin_and_elim hgd; have ⟨h24, h299⟩ := holdsInRV_pbin_and_elim h1
      obtain ⟨b, mb, hb, hmb, _, _, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, _, ht16, ht17, _, ht38, _⟩ :=
        evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
          (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
      have ht30 : evalIntRV rv (threadEnv L cid t) M₀ t30 = some (cid.y : ℤ) := by
        rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
      exact (elim_o_guard_core F hSafe he hg b mb ht5 ht17 ht30 hcxlt hseq0
        (fun hr => eval_o_h_w0 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) h299).2
    · simp only [↓reduceIte] at hgd
      have ⟨h1, _⟩ := holdsInRV_pbin_and_elim hgd; have ⟨h24, h852⟩ := holdsInRV_pbin_and_elim h1
      obtain ⟨b, mb, hb, hmb, _, _, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, _, ht16, ht17, _, ht38, _⟩ :=
        evalIntRV_vl_t24_elim vlCF F (Or.inl rfl) (by decide) hL.2.2.1 hL.2.2.2.1
          (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
      have ht754 : evalIntRV rv (threadEnv L cid t) M₀ t568 = some (cid.y : ℤ) := by
        rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv
      exact (elim_o_guard_core F hSafe he hg b mb ht5 ht17 ht754 hcxlt hseq0
        (fun hr => eval_o_h_w1 F hSafe he hg b mb hb hmb hseq0 hr ht2 ht5 ht14 ht16 ht38) h852).2
  have h3 := htD hcol3
  simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop] at hidx
  cases h0e : evalIntRV rv (threadEnv L cid t) M₀ (t314) with
  | none => simp [h0e] at hidx
  | some v0 =>
    cases h1e : evalIntRV rv (threadEnv L cid t) M₀ (t348) with
    | none => simp [h0e, h1e] at hidx
    | some v1 =>
      cases h2e : evalIntRV rv (threadEnv L cid t) M₀ (t355) with
      | none => simp [h0e, h1e, h2e] at hidx
      | some v2 =>
        simp [h0e, h1e, h2e, h3] at hidx
        subst hidx
        exact ⟨List.cons_ne_nil _ _, ⟨(cid.y : ℤ) * 32 + ((t : ℤ) % 16) * 2 + (k : ℤ), by simp [List.getLastD]; omega⟩⟩

theorem one_writer :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
      SafeVarlen L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv → summary.WritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv →
      ∀ w₁ ∈ summary.writes, summary.OneWriterWithRV (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in rv w₁ := by
  refine summary.oneWriterRV_of_aligned_noPadding (memSpec (𝕜 := 𝕜)) (fun _ => ⟨_, rfl⟩) noPadding_writes ?_
  intro w₁ hw₁ w₂ hw₂ hv
  change w₁ ∈ summary.writes at hw₁; change w₂ ∈ summary.writes at hw₂
  dsimp only [summary] at hw₁ hw₂; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
  rcases hw₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hw₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all only [reduceCtorEq, Nat.one_ne_zero, Nat.zero_ne_one]
  all_goals
    try (refine ⟨trivial, trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ idx _ _ _ hidx => ⟨?_, one_dvd _⟩⟩;
         cases hidx_eq : idx with
         | nil => subst hidx_eq; simp [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, Option.bind_eq_some_iff] at hidx
         | cons _ _ => exact List.cons_ne_nil _ _)
    try (refine ⟨trivial, trivial, fun L M₀ sz s_st i_in rv hSafe hL hM _ hpre hcuts cid t iter idx hg _ hgd hidx => ?_⟩;
         let F := launch_pre_facts hL hM hpre; have hDv_lt := F.hDv_lt;
         have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2;
         first
         | exact o_write_aligned2 F hSafe hL hcuts false 0 (by decide) (tD := t359) hg hgd hidx (fun hcol3 => by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv)
         | exact o_write_aligned2 F hSafe hL hcuts false 1 (by decide) (tD := t507) hg hgd hidx (fun hcol3 => by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv)
         | exact o_write_aligned2 F hSafe hL hcuts true 0 (by decide) (tD := t359) hg hgd hidx (fun hcol3 => by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv)
         | exact o_write_aligned2 F hSafe hL hcuts true 1 (by decide) (tD := t507) hg hgd hidx (fun hcol3 => by rcases F.halgo_01 with halgo | halgo <;> vl_eval_rv))

end StructuralProofs
end FA_3.FlashAttnFwdCombine.«ef7d5978bc».Structural
