import FA3.FlashAttnFwdCombine.sm90_52cb2de993.Internal.Structural.Core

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

private theorem eval_swiz8_addr0 {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : ℕ}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalIntRV rv env M₀ t1046 = some ((swiz8ChunkAddr t 0 : ℕ) : ℤ) := by
  have ⟨_, hmod0, hdiv0⟩ := evalIntRV_vl_tid_div_mod32 (rv := rv) (M := M₀) he ht
  have hmod : evalIntRV rv env M₀ t34 = some ((t % 32 : ℕ) : ℤ) := by
    rw [show (t : ℤ) % 32 = ((t % 32 : ℕ) : ℤ) by omega] at hmod0; exact hmod0
  have hdiv : evalIntRV rv env M₀ t37 = some ((t / 32 : ℕ) : ℤ) := by
    rw [show (t : ℤ) / 32 = ((t / 32 : ℕ) : ℤ) by omega] at hdiv0; exact hdiv0
  have hlt32 : t % 32 < 32 := Nat.mod_lt _ (by decide)
  have hdiv32 : t / 32 < 8 := by omega
  have hshl3 : evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w32⟩) t34 (.const 3)) = some (((t % 32 * 8 : ℕ) : ℤ)) := by
    have h := evalIntRV_shl32_exact (bas := .b) (k := 3) hmod (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; push_cast; ring
  have hand1 : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) t34 (.const 3)) (.const 248)) =
      some (((t % 32 * 8 : ℕ) : ℤ)) := by
    have h := evalIntRV_and32 (bas := .b) hshl3 (evalIntRV_const _ _ _ 248) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; norm_cast
    have hd : ∀ n : Fin 256, ((n.val % 32) * 8) &&& 248 = (n.val % 32) * 8 := by decide
    rw [Int.toNat_natCast]; exact hd ⟨t, ht⟩
  have hand2 : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t37 (.const 7)) = some (((t / 32 : ℕ) : ℤ)) := by
    have h := evalIntRV_and32 (bas := .b) hdiv (evalIntRV_const _ _ _ 7) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; norm_cast
    have hd : ∀ n : Fin 256, (n.val / 32) &&& 7 = n.val / 32 := by decide
    rw [Int.toNat_natCast]; exact hd ⟨t, ht⟩
  have hor : evalIntRV rv env M₀ t1044 = some ((((t % 32 * 8) ||| (t / 32) : ℕ) : ℤ)) := by
    have h := evalIntRV_or32 (bas := .b) hand1 hand2 (by omega) (by omega) (by omega) (by omega)
    unfold t1044; rw [h, Option.some.injEq]; norm_cast
  have hshr2 : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w32⟩) t34 (.const 2)) = some ((((t % 32) / 4 : ℕ) : ℤ)) := by
    have h := evalIntRV_shr_u32 (k := 2) hmod (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have hand3 : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) t34 (.const 2)) (.const 7)) =
      some ((((t % 32) / 4 : ℕ) : ℤ)) := by
    have h := evalIntRV_and32 (bas := .b) hshr2 (evalIntRV_const _ _ _ 7) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; norm_cast
    have hd : ∀ n : Fin 256, ((n.val % 32) / 4) &&& 7 = (n.val % 32) / 4 := by decide
    rw [Int.toNat_natCast]; exact hd ⟨t, ht⟩
  have hor_lt : ((t % 32 * 8) ||| (t / 32)) < 256 := by
    have hd : ∀ n : Fin 256, ((n.val % 32 * 8) ||| (n.val / 32)) < 256 := by decide
    exact hd ⟨t, ht⟩
  have hxor : evalIntRV rv env M₀ t1045 = some ((swiz8 t : ℤ)) := by
    have h := evalIntRV_xor32 (bas := .b) hor hand3 (by omega) (by omega) (by omega) (by omega)
    unfold t1045; rw [h, Option.some.injEq]; norm_cast
    have hd : ∀ n : Fin 256, (((n.val % 32 * 8) ||| (n.val / 32)) ^^^ ((n.val % 32) / 4)) = swiz8 n.val := by decide
    rw [Int.toNat_natCast, Int.toNat_natCast]; exact hd ⟨t, ht⟩
  have hsw_lt : swiz8 t < 256 := by
    have hd : ∀ n : Fin 256, swiz8 n.val < 256 := by decide
    exact hd ⟨t, ht⟩
  have hshl2 := evalIntRV_shl32_exact (bas := .b) (k := 2) hxor (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  unfold t1046; rw [hshl2, Option.some.injEq]; dsimp only [swiz8ChunkAddr]; norm_num

private theorem eval_cut_337_holds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 8 128 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (hg : InGrid L 256 cid t)
    (hruns : HoldsInRV rv (threadEnv L cid t) M₀ t969) :
    (∃ z, evalIntRV rv (threadEnv L cid t) M₀ t1001 = some z ∧ 0 ≤ z ∧ z < 2 ^ 32) ∧
    HoldsInRV rv (threadEnv L cid t) M₀ (.app2 (.pbin .or) t1011 (.app2 (.pbin .and) t1013
      (.app2 (.pbin .and) (.app2 (.zcmp .lt) t1015 t1016) (.app2 (.zcmp .le) t1016 t1017)))) ∧
    HoldsInRV rv (threadEnv L cid t) M₀ (.app2 (.pbin .or) t5300 (.app2 (.pbin .and) t1013
      (.app2 (.pbin .and) (.app2 (.zcmp .lt) t1015 t5301) (.app2 (.zcmp .le) t5301 t1017)))) := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have ⟨h24, hne1⟩ := holdsInRV_pbin_and_elim hruns
  obtain ⟨b, mb, hb, hmb, _, _, hcxlt, hseq0, _, _, _, ht2, ht5, ht14, ht84, ht16, ht17, ht23, ht38, _⟩ :=
    evalIntRV_vl_t24_elim vlCF F (Or.inr rfl) (by decide) hL.2.2.1 hL.2.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
  have hseq_lt := F.hseq_lt b
  have hseq2 : 2 ≤ sz.seqlen_q b := by
    have ht38' : evalIntRV rv (threadEnv L cid t) M₀ t39 = some (sz.seqlen_q b : ℤ) := ht38
    have hp := evalIntRV_pnot (evalIntRV_setp_s32 (c := .eq) ht38' (evalIntRV_const _ _ _ 1))
    have hv := (holdsInRV_iff_evalIntRV hp).mp hne1
    simp only [toSigned_w32_of_lt hseq_lt, toSigned_w32_of_lt (by norm_num : (1 : ℤ) < 2 ^ 31), Cmp.eval] at hv
    simp at hv; omega
  have ⟨v, hv_ev, hv1, hv31, hpow_lo, hpow_hi⟩ :=
    evalIntRV_ceilLog2Term (x := t39) (n := sz.seqlen_q b) ht38 hseq2 (by omega)
  have ht1412 : evalIntRV rv (threadEnv L cid t) M₀ t1001 = some (v : ℤ) := hv_ev
  have ht1421 : evalIntRV rv (threadEnv L cid t) M₀ t1010 = some (sz.seqlen_q b : ℤ) := by
    vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
  have ht771 : evalIntRV rv (threadEnv L cid t) M₀ t450 = some (sz.seqlen_q b : ℤ) := by
    vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
  have hpow_lo_z : (2 : ℤ) ^ ((v : ℤ) - 1).toNat < (sz.seqlen_q b : ℤ) := by
    rw [show ((v : ℤ) - 1).toNat = v - 1 by omega]; exact_mod_cast hpow_lo
  have hpow_hi_z : (sz.seqlen_q b : ℤ) ≤ (2 : ℤ) ^ (((v : ℤ) - 1) + 1).toNat := by
    rw [show (((v : ℤ) - 1) + 1).toNat = v by omega]; exact_mod_cast hpow_hi
  have hv_max : max ((v : ℤ) - 1) 0 = (v : ℤ) - 1 := max_eq_left (by omega)
  have hseq_max : max (sz.seqlen_q b : ℤ) 0 = (sz.seqlen_q b : ℤ) := max_eq_left (by omega)
  have ht1423 : evalIntRV rv (threadEnv L cid t) M₀ t1012 = some (v : ℤ) := by vl_eval_rv
  have ht1424 : evalIntRV rv (threadEnv L cid t) M₀ t1013 = some 1 := by vl_eval_rv
  have ht1425 : evalIntRV rv (threadEnv L cid t) M₀ t1014 = some ((v : ℤ) - 1) := by
    have h := evalIntRV_zbin_max_int (evalIntRV_zbin_sub ht1423 (evalIntRV_const _ _ _ 1)) (evalIntRV_const _ _ _ 0)
    rw [hv_max] at h; exact h
  have ht1426 : evalIntRV rv (threadEnv L cid t) M₀ t1015 = some ((2 : ℤ) ^ ((v : ℤ) - 1).toNat) :=
    evalIntRV_zbin_pow_nat (evalIntRV_const _ _ _ 2) ht1425 (by norm_num) (by omega)
  have ht1428 : evalIntRV rv (threadEnv L cid t) M₀ t1017 = some ((2 : ℤ) ^ (((v : ℤ) - 1) + 1).toNat) :=
    evalIntRV_zbin_pow_nat (evalIntRV_const _ _ _ 2)
      (evalIntRV_zbin_add_nat ht1425 (evalIntRV_const _ _ _ 1) (by omega) (by norm_num)) (by norm_num) (by omega)
  have ht1427 : evalIntRV rv (threadEnv L cid t) M₀ t1016 = some (sz.seqlen_q b : ℤ) := by
    have h := evalIntRV_zbin_max_int ht1421 (evalIntRV_const _ _ _ 0); rw [hseq_max] at h; exact h
  have ht1599 : evalIntRV rv (threadEnv L cid t) M₀ t5301 = some (sz.seqlen_q b : ℤ) := by
    have h := evalIntRV_zbin_max_int ht771 (evalIntRV_const _ _ _ 0); rw [hseq_max] at h; exact h
  have hlt1 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .lt) t1015 t1016) = some 1 :=
    evalIntRV_zcmp_true (c := .lt) ht1426 ht1427 (by simpa [Cmp.eval] using hpow_lo_z)
  have hle1 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .le) t1016 t1017) = some 1 :=
    evalIntRV_zcmp_true (c := .le) ht1427 ht1428 (by simpa [Cmp.eval] using hpow_hi_z)
  have hlt2 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .lt) t1015 t5301) = some 1 :=
    evalIntRV_zcmp_true (c := .lt) ht1426 ht1599 (by simpa [Cmp.eval] using hpow_lo_z)
  have hle2 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .le) t5301 t1017) = some 1 :=
    evalIntRV_zcmp_true (c := .le) ht1599 ht1428 (by simpa [Cmp.eval] using hpow_hi_z)
  refine ⟨⟨(v : ℤ), ht1412, by omega, by omega⟩, ?_, ?_⟩
  · exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_or_right (evalIntRV_pbin_and_ones ht1424 (evalIntRV_pbin_and_ones hlt1 hle1)))).mpr rfl
  · exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_or_right (evalIntRV_pbin_and_ones ht1424 (evalIntRV_pbin_and_ones hlt2 hle2)))).mpr rfl

private theorem eval_mvi_501_w0_holds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 8 128 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (hg : InGrid L 256 cid t)
    (h24 : HoldsInRV rv (threadEnv L cid t) M₀ t24) :
    (∃ z, evalIntRV rv (threadEnv L cid t) M₀ t5214 = some z ∧ 0 ≤ z ∧ z < 2 ^ 32) ∧
    HoldsInRV rv (threadEnv L cid t) M₀ t5223 := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  obtain ⟨b, mb, hb, hmb, hns2, hnsle, hcxlt, hseq0, hcx31, _, _, ht2, ht5, ht14, ht84, ht16, ht17, ht23, ht38, ht24⟩ :=
    evalIntRV_vl_t24_elim vlCF F (Or.inr rfl) (by decide) hL.2.2.1 hL.2.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
  have hev : ((sz.H : ℤ) * (sz.seqlen_q b : ℤ)) % 8 = 0 := by
    have := hSafe.2.2.1 b; rw [mul_comm] at this; exact_mod_cast this
  have hrow_lt : (mb : ℤ) * 8 + ((t / 32 : ℕ) : ℤ) < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by omega
  have hbm_lt := (hSafe.2.1.1 b).2; have hmax_lt := F.hmax_idx_lt b
  have ht35 : evalIntRV rv (threadEnv L cid t) M₀ t36 = some ((mb : ℤ) * 8) := by vl_eval_rv
  have ht33 : evalIntRV rv (threadEnv L cid t) M₀ t34 = some ((t % 32 : ℕ) : ℤ) := by
    have h := (evalIntRV_vl_tid_div_mod32 (rv := rv) (M := M₀) he ht_lt).2.1
    rw [show (t : ℤ) % 32 = ((t % 32 : ℕ) : ℤ) by omega] at h; exact h
  have hLSE : ∀ s : ℕ, (s : ℤ) < (sz.numSplits b : ℤ) →
      let row := (mb : ℤ) * 8 + ((t / 32 : ℕ) : ℤ)
      let p := paramInt L 72 .w64 +
        ((s : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
         (row / (sz.seqlen_q b : ℤ)) * signedBits .w64 (paramInt L 104 .w64) +
         (row % (sz.seqlen_q b : ℤ)) + cuStartOf L M₀ b) * 4
      0 ≤ p ∧ p < 2 ^ 64 ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x) := by
    intro s hs
    let s_f : Fin (sz.numSplits b) := ⟨s, by omega⟩
    set row : ℤ := (mb : ℤ) * 8 + ((t / 32 : ℕ) : ℤ)
    obtain ⟨_, hdiv_lt, _, hrem_lt⟩ := div_lt_of_mul_lt hseq0 (by omega) hrow_lt
    let h_f : Fin sz.H := ⟨(row / (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    let i_f : Fin (sz.seqlen_q b) := ⟨(row % (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    have hh : (h_f : ℤ) = row / (sz.seqlen_q b : ℤ) := by dsimp [h_f]; omega
    have hi : (i_f : ℤ) = row % (sz.seqlen_q b : ℤ) := by dsimp [i_f]; omega
    simpa [hh, hi, s_f] using eval_lseaccum_load_bounds_vl cfg F hSafe.2.2.2.1 b s_f h_f i_f
  have ctx : VlSlse8Ctx rv (threadEnv L cid t) M₀ L cid t b mb t24 t36 t17 t23 t85 t34 t1046 F :=
    { he := he, hb := hb, hmb := hmb, hact := ht24, hrb := ht35, hmx := ht17, hns := ht23,
      hcu := ht84, hmod32 := ht33, haddr0 := eval_swiz8_addr0 he ht_lt, ht_lt := ht_lt,
      hrow_lt := hrow_lt, hmx_lt := hmax_lt, hns_lt := by omega, hseq_pos := hseq0,
      hmaxS_le := by norm_num, hLSE := hLSE }
  have ⟨r, hr, hr0, hr32, hrm1, hr16, hrns⟩ :
      ∃ r, evalIntRV rv (threadEnv L cid t) M₀ t5214 = some r ∧
        0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < (256 : ℕ) ∧
        toSigned .w32 r < (sz.numSplits b : ℤ) := by
    vl_slse8_eval_mvi ctx
  refine ⟨⟨r, hr, hr0, hr32⟩, ?_⟩
  have ht1530 := evalIntRV_signed32_selp hr
  have hc1 := evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ (-1)) ht1530 (by simp [Cmp.eval, hrm1])
  have hc2 := evalIntRV_zcmp_true (c := .lt) ht1530 (evalIntRV_const _ _ _ 256) (by simp [Cmp.eval]; exact_mod_cast hr16)
  have ht1537 : evalIntRV rv (threadEnv L cid t) M₀ t5222 = some (sz.numSplits b : ℤ) := by
    have h54 : evalIntRV rv (threadEnv L cid t) M₀ t55 = some (b : ℤ) := by
      vl_eval_rv_cta F hSafe cid he hg b mb hb hmb
    have hs := evalIntRV_signed32_selp (evalIntRV_vl_ns F he b h54)
    rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
  have hc3 := evalIntRV_pbin_or_right (a := t5220) (evalIntRV_zcmp_true (c := .lt) ht1530 ht1537 (by simp [Cmp.eval, hrns]))
  exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones (evalIntRV_pbin_and_ones hc1 hc2) hc3)).mpr rfl

private theorem eval_mvi_501_w1_holds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 8 128 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (hg : InGrid L 256 cid t)
    (h24 : HoldsInRV rv (threadEnv L cid t) M₀ t24) :
    (∃ z, evalIntRV rv (threadEnv L cid t) M₀ t5893 = some z ∧ 0 ≤ z ∧ z < 2 ^ 32) ∧
    HoldsInRV rv (threadEnv L cid t) M₀ t5901 := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  obtain ⟨b, mb, hb, hmb, hns2, hnsle, hcxlt, hseq0, hcx31, _, _, ht2, ht5, ht14, ht84, ht16, ht17, ht23, ht38, ht24⟩ :=
    evalIntRV_vl_t24_elim vlCF F (Or.inr rfl) (by decide) hL.2.2.1 hL.2.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
  have hev : ((sz.H : ℤ) * (sz.seqlen_q b : ℤ)) % 8 = 0 := by
    have := hSafe.2.2.1 b; rw [mul_comm] at this; exact_mod_cast this
  have hrow_lt : (mb : ℤ) * 8 + ((t / 32 : ℕ) : ℤ) < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by omega
  have hbm_lt := (hSafe.2.1.1 b).2; have hmax_lt := F.hmax_idx_lt b
  have ht35 : evalIntRV rv (threadEnv L cid t) M₀ t36 = some ((mb : ℤ) * 8) := by vl_eval_rv
  have ht33 : evalIntRV rv (threadEnv L cid t) M₀ t34 = some ((t % 32 : ℕ) : ℤ) := by
    have h := (evalIntRV_vl_tid_div_mod32 (rv := rv) (M := M₀) he ht_lt).2.1
    rw [show (t : ℤ) % 32 = ((t % 32 : ℕ) : ℤ) by omega] at h; exact h
  have hLSE : ∀ s : ℕ, (s : ℤ) < (sz.numSplits b : ℤ) →
      let row := (mb : ℤ) * 8 + ((t / 32 : ℕ) : ℤ)
      let p := paramInt L 72 .w64 +
        ((s : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
         (row / (sz.seqlen_q b : ℤ)) * signedBits .w64 (paramInt L 104 .w64) +
         (row % (sz.seqlen_q b : ℤ)) + cuStartOf L M₀ b) * 4
      0 ≤ p ∧ p < 2 ^ 64 ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x) := by
    intro s hs
    let s_f : Fin (sz.numSplits b) := ⟨s, by omega⟩
    set row : ℤ := (mb : ℤ) * 8 + ((t / 32 : ℕ) : ℤ)
    obtain ⟨_, hdiv_lt, _, hrem_lt⟩ := div_lt_of_mul_lt hseq0 (by omega) hrow_lt
    let h_f : Fin sz.H := ⟨(row / (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    let i_f : Fin (sz.seqlen_q b) := ⟨(row % (sz.seqlen_q b : ℤ)).toNat, by omega⟩
    have hh : (h_f : ℤ) = row / (sz.seqlen_q b : ℤ) := by dsimp [h_f]; omega
    have hi : (i_f : ℤ) = row % (sz.seqlen_q b : ℤ) := by dsimp [i_f]; omega
    simpa [hh, hi, s_f] using eval_lseaccum_load_bounds_vl cfg F hSafe.2.2.2.1 b s_f h_f i_f
  have ctx : VlSlse8Ctx rv (threadEnv L cid t) M₀ L cid t b mb t24 t36 t17 t23 t85 t34 t1046 F :=
    { he := he, hb := hb, hmb := hmb, hact := ht24, hrb := ht35, hmx := ht17, hns := ht23,
      hcu := ht84, hmod32 := ht33, haddr0 := eval_swiz8_addr0 he ht_lt, ht_lt := ht_lt,
      hrow_lt := hrow_lt, hmx_lt := hmax_lt, hns_lt := by omega, hseq_pos := hseq0,
      hmaxS_le := by norm_num, hLSE := hLSE }
  have ⟨r, hr, hr0, hr32, hrm1, hr16, hrns⟩ :
      ∃ r, evalIntRV rv (threadEnv L cid t) M₀ t5893 = some r ∧
        0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < (256 : ℕ) ∧
        toSigned .w32 r < (sz.numSplits b : ℤ) := by
    vl_slse8_eval_mvi ctx
  refine ⟨⟨r, hr, hr0, hr32⟩, ?_⟩
  have ht1607 := evalIntRV_signed32_selp hr
  have hc1 := evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ (-1)) ht1607 (by simp [Cmp.eval, hrm1])
  have hc2 := evalIntRV_zcmp_true (c := .lt) ht1607 (evalIntRV_const _ _ _ 256) (by simp [Cmp.eval]; exact_mod_cast hr16)
  have ht1613 : evalIntRV rv (threadEnv L cid t) M₀ t5900 = some (sz.numSplits b : ℤ) := by
    have h762 : evalIntRV rv (threadEnv L cid t) M₀ t441 = some (b : ℤ) := by
      vl_eval_rv_cta F hSafe cid he hg b mb hb hmb
    have hs := evalIntRV_signed32_selp (evalIntRV_vl_ns F he b h762)
    rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
  have hc3 := evalIntRV_pbin_or_right (a := t5898) (evalIntRV_zcmp_true (c := .lt) ht1607 ht1613 (by simp [Cmp.eval, hrns]))
  exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones (evalIntRV_pbin_and_ones hc1 hc2) hc3)).mpr rfl


private theorem eval_bcast_579_holds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 8 128 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (hg : InGrid L 256 cid t)
    (isW1 : Bool)
    (hearl : ∀ cl'' ∈ summary.cutLines, cl''.site < 807 →
      summary.CutLineBodyHoldsRV L M₀ rv cl'' ∧ summary.CutValMatchesCutRV L M₀ rv cl'')
    (hruns : HoldsInRV rv (threadEnv L cid t) M₀ (if isW1 then t5303 else t1039)) :
    let rawT := if isW1 then t5903 else t5289
    let holdT := if isW1 then
      .app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) t5906
        (.app2 (.pbin .or) t5905 (.app2 (.zcmp .le) t5908 t5900))) t5909) t5912
      else
      .app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) t5293
        (.app2 (.pbin .or) t5292 (.app2 (.zcmp .le) t5295 t5222))) t5296) t5299
    (∃ z, evalIntRV rv (threadEnv L cid t) M₀ rawT = some z ∧ 0 ≤ z ∧ z < 2 ^ 32) ∧
    HoldsInRV rv (threadEnv L cid t) M₀ holdT := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have h24 : HoldsInRV rv (threadEnv L cid t) M₀ t24 := by
    cases isW1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hruns <;> exact (holdsInRV_pbin_and_elim hruns).1
  have hwarp : if isW1 then 32 ≤ t else t < 32 := by
    cases isW1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hruns ⊢
    · have h42 := (holdsInRV_pbin_and_elim hruns).2
      have h := evalIntRV_pnot (evalIntRV_setp_u32 (c := .gt) (evalIntRV_env_tid (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 31))
      have hv := (holdsInRV_iff_evalIntRV h).mp h42; simp [Cmp.eval] at hv; omega
    · have h41 := (holdsInRV_pbin_and_elim hruns).2
      have h := evalIntRV_setp_u32 (c := .gt) (evalIntRV_env_tid (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 31)
      have hv := (holdsInRV_iff_evalIntRV h).mp h41; simp [Cmp.eval] at hv; omega
  obtain ⟨b, mb, hb, hmb, hns2, hnsle, hcxlt, hseq0, hcx31, _, _, ht2, ht5, ht14, ht84, ht16, ht17, ht23, ht38, ht24⟩ :=
    evalIntRV_vl_t24_elim vlCF F (Or.inr rfl) (by decide) hL.2.2.1 hL.2.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hmax_lt := F.hmax_idx_lt b
  have hspecB := hSafe.2.2.2.2.1; have hspecH := hSafe.2.2.2.2.2.1; have hspecS := hSafe.2.2.2.2.2.2 b
  have hev : ((sz.H : ℤ) * (sz.seqlen_q b : ℤ)) % 8 = 0 := by
    have := hSafe.2.2.1 b; rw [mul_comm] at this; exact_mod_cast this
  have hrow_lt : (mb : ℤ) * 8 + (t : ℤ) / 32 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by omega
  have hsrc_lt : (t / 32) * 32 < 256 := by omega
  have hg_src : InGrid L summary.ntid cid ((t / 32) * 32) := ⟨hg.1, hg.2.1, hg.2.2.1, hsrc_lt⟩
  have he_src := envAgrees_threadEnv L cid ((t / 32) * 32)
  have h24_src := evalIntRV_vl_t24_intro vlCF F (Or.inr rfl) (by decide) hL.2.2.1
    (fun b' => (hSafe.2.1.1 b').2) hcuts he_src hg_src b mb hb hmb hns2 hcxlt
  have hcta := evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he
  have hcta_src := evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he_src
  have ⟨_, _, ht36⟩ := evalIntRV_vl_tid_div_mod32 (rv := rv) (M := M₀) he ht_lt
  have ⟨ht1567, ht1573⟩ := evalIntRV_vl_bcast_src8 (sOff := 8192) (k := 13) ht36 (by omega) (by omega)
    (by decide) (by decide) (by decide)
  have hsrc_val : (t : ℤ) / 32 * 32 = (((t / 32) * 32 : ℕ) : ℤ) := by omega
  have ht1573' : evalIntRV rv (threadEnv L cid t) M₀ t5275 = some (((t / 32) * 32 : ℕ) : ℤ) := by
    rw [hsrc_val] at ht1573; exact ht1573
  have ht1583 : evalIntRV rv (threadEnv L cid t) M₀ t5285 = some (rv.cuts 776 (ctaKeyVal cid) ((t / 32) * 32)) :=
    evalIntRV_cutValue (s := 776) (w := .w32) hcta ht1573'
  have h1576 : evalIntRV rv (threadEnv L cid t) M₀ t5278 = some 1 := by
    have ht24' : evalIntRV rv (threadEnv L cid t) M₀ t24 = some 1 := ht24
    vl_eval_rv
  have h1578 : evalIntRV rv (threadEnv L cid t) M₀ t5280 = some 1 := by vl_eval_rv
  have h1580 : evalIntRV rv (threadEnv L cid t) M₀ t5282 = some 1 := by
    have ht1567' : evalIntRV rv (threadEnv L cid t) M₀ t5270 = some ((t : ℤ) / 32 * 4 + 8192) := ht1567
    vl_eval_rv
  cases isW1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hwarp ⊢
    have hsrc_w0 : (t / 32) * 32 < 32 := by omega
    have h1577 : evalIntRV rv (threadEnv L cid t) M₀ t5279 = some 0 := by vl_eval_rv
    have h1581 : evalIntRV rv (threadEnv L cid t) M₀ t5283 = some 1 := by vl_eval_rv
    have hraw : evalIntRV rv (threadEnv L cid t) M₀ t5289 = some (rv.cuts 776 (ctaKeyVal cid) ((t / 32) * 32)) :=
      evalIntRV_vl_bcast_warp0_hit ht24 h1581 ht1583
    have h548_runs : HoldsInRV rv (threadEnv L cid ((t / 32) * 32)) M₀ (.app2 (.pbin .and) t5225 t43) := by
      have ht_src : (t / 32) * 32 < 256 := hsrc_lt
      have ht_mod : ((t / 32) * 32 : ℤ) % 32 = 0 := by omega
      have h24s : evalIntRV rv (threadEnv L cid ((t / 32) * 32)) M₀ t24 = some 1 := h24_src
      vl_eval_rv
    have ⟨h548_eq, ⟨hr0, hr32⟩, h548_holds⟩ := vl_earlier_cut_val (cl := summary.cutLines[27]'(by decide))
      (cl' := summary.cutLines[23]'(by decide)) hearl (List.getElem_mem _) (by decide) rfl rfl rfl
      hg_src h548_runs hcta_src (evalIntRV_env_tid he_src)
    have hh548 := h548_holds _ (List.mem_singleton_self _)
    have ⟨h548_lo_hi, h548_ns_or⟩ := holdsInRV_pbin_and_elim hh548
    have ⟨h548_lo, h548_hi⟩ := holdsInRV_pbin_and_elim h548_lo_hi
    have ht1559 := evalIntRV_signed32_selp h548_eq
    have hm_lo : -1 ≤ toSigned .w32 (rv.cuts 776 (ctaKeyVal cid) ((t / 32) * 32)) := by
      have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) ht1559)).mp h548_lo
      simp [Cmp.eval] at h; omega
    have hm_hi : toSigned .w32 (rv.cuts 776 (ctaKeyVal cid) ((t / 32) * 32)) < 256 := by
      have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) ht1559 (evalIntRV_const _ _ _ 256))).mp h548_hi
      simp [Cmp.eval] at h; omega
    have hm_ns : toSigned .w32 (rv.cuts 776 (ctaKeyVal cid) ((t / 32) * 32)) < (sz.numSplits b : ℤ) := by
      have h1535_0 : evalIntRV rv (threadEnv L cid ((t / 32) * 32)) M₀ t5220 = some 0 := by
        have ht_src : (t / 32) * 32 < 256 := hsrc_lt
        have hrow_s : (mb : ℤ) * 8 + (((t / 32) * 32 : ℕ) : ℤ) / 32 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by omega
        vl_eval_split_mem_cta L M₀ F hSafe cid he_src hg_src b mb hb hmb
      have hns_s : evalIntRV rv (threadEnv L cid ((t / 32) * 32)) M₀ t5222 = some (sz.numSplits b : ℤ) := by
        have h54s : evalIntRV rv (threadEnv L cid ((t / 32) * 32)) M₀ t55 = some (b : ℤ) := by
          vl_eval_rv_cta F hSafe cid he_src hg_src b mb hb hmb
        have hns := evalIntRV_vl_ns F he_src b h54s
        have hs := evalIntRV_signed32_selp hns
        rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
      have hlt := holdsInRV_pbin_or_right_of_zero h548_ns_or h1535_0
      have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) ht1559 hns_s)).mp hlt
      simp [Cmp.eval] at h; omega
    refine ⟨⟨_, hraw, hr0, hr32⟩, ?_⟩
    set mv := toSigned .w32 (rv.cuts 776 (ctaKeyVal cid) ((t / 32) * 32))
    have ht1588 : evalIntRV rv (threadEnv L cid t) M₀ t5290 = some mv := evalIntRV_signed32_selp hraw
    have h54 : evalIntRV rv (threadEnv L cid t) M₀ t55 = some (b : ℤ) := by
      vl_eval_rv_cta F hSafe cid he hg b mb hb hmb
    have ht1537 : evalIntRV rv (threadEnv L cid t) M₀ t5222 = some (sz.numSplits b : ℤ) := by
      have hs := evalIntRV_signed32_selp (evalIntRV_vl_ns F he b h54)
      rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
    have h1591 : evalIntRV rv (threadEnv L cid t) M₀ t5293 = some 1 :=
      evalIntRV_pbin_and_ones
        (evalIntRV_pbin_and_ones (evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ (-1)) ht1588 (by simp [Cmp.eval, hm_lo]))
          (evalIntRV_zcmp_true (c := .lt) ht1588 (evalIntRV_const _ _ _ 256) (by simp [Cmp.eval, hm_hi])))
        (evalIntRV_pbin_or_right (evalIntRV_zcmp_true (c := .lt) ht1588 ht1537 (by simp [Cmp.eval, hm_ns])))
    have h1592 : evalIntRV rv (threadEnv L cid t) M₀ t5294 = some (mv + 1) :=
      evalIntRV_zbin_add ht1588 (evalIntRV_const _ _ _ 1)
    have h1593 : evalIntRV rv (threadEnv L cid t) M₀ t5295 = some ((mv + 1) % 4) :=
      evalIntRV_zbin_emod h1592 (evalIntRV_const _ _ _ 4)
    have hrem_le : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.pbin .or) t5292 (.app2 (.zcmp .le) t5295 t5222)) = some 1 :=
      evalIntRV_pbin_or_right (evalIntRV_zcmp_true (c := .le) h1593 ht1537 (by simp [Cmp.eval]; omega))
    have h1594 : evalIntRV rv (threadEnv L cid t) M₀ t5296 = some 1 := by
      have hdiv := evalIntRV_zbin_ediv h1592 (evalIntRV_const _ _ _ 4)
      have hsum := evalIntRV_zbin_add (evalIntRV_zbin_mul (evalIntRV_const _ _ _ 4) hdiv) h1593
      exact evalIntRV_pbin_or_right (evalIntRV_zcmp_true (c := .le) hsum ht1537 (by simp [Cmp.eval]; omega))
    have h1596 : evalIntRV rv (threadEnv L cid t) M₀ t5298 = some (sz.seqlen_q b : ℤ) :=
      evalIntRV_vl_specElem_seqlen_q_rv F b h54 hspecS
    have h1597 : evalIntRV rv (threadEnv L cid t) M₀ t5299 = some 1 := by
      have h63 : evalIntRV rv (threadEnv L cid t) M₀ t64 = some (sz.seqlen_q b : ℤ) := by
        vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
      have h51 : evalIntRV rv (threadEnv L cid t) M₀ t52 = some ((mb : ℤ) * 8 + (t : ℤ) / 32) := by
        vl_eval_rv_cta F hSafe cid he hg b mb hb hmb
      have h1246 : evalIntRV rv (threadEnv L cid t) M₀ t836 = some (sz.H : ℤ) := evalIntRV_specElem_0 hspecH
      have heq := evalIntRV_zcmp_true (c := .eq) h63 h1596 (by simp [Cmp.eval])
      have hlt := evalIntRV_zcmp_true (c := .lt) h51 (evalIntRV_zbin_mul h1596 h1246) (by simp [Cmp.eval]; nlinarith)
      exact evalIntRV_pbin_or_right (evalIntRV_pbin_and_ones heq (evalIntRV_pbin_or_right hlt))
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones (evalIntRV_pbin_and_ones (evalIntRV_pbin_and_ones h1591 hrem_le) h1594) h1597)).mpr rfl
  · simp only [↓reduceIte] at hwarp ⊢
    have hsrc_w1 : 31 < (t / 32) * 32 := by omega
    have h1577 : evalIntRV rv (threadEnv L cid t) M₀ t5279 = some 1 := by vl_eval_rv
    have h1584 : evalIntRV rv (threadEnv L cid t) M₀ t5286 = some 1 := by vl_eval_rv
    have hraw : evalIntRV rv (threadEnv L cid t) M₀ t5903 = some (rv.cuts 776 (ctaKeyVal cid) ((t / 32) * 32)) :=
      evalIntRV_vl_bcast_warps_hit ht24 h1584 ht1583
    have h548_runs : HoldsInRV rv (threadEnv L cid ((t / 32) * 32)) M₀ (.app2 (.pbin .and) t5225 t42) := by
      have ht_src : (t / 32) * 32 < 256 := hsrc_lt
      have ht_mod : ((t / 32) * 32 : ℤ) % 32 = 0 := by omega
      have h24s : evalIntRV rv (threadEnv L cid ((t / 32) * 32)) M₀ t24 = some 1 := h24_src
      vl_eval_rv
    have ⟨h548_eq, ⟨hr0, hr32⟩, h548_holds⟩ := vl_earlier_cut_val (cl := summary.cutLines[41]'(by decide))
      (cl' := summary.cutLines[37]'(by decide)) hearl (List.getElem_mem _) (by decide) rfl rfl rfl
      hg_src h548_runs hcta_src (evalIntRV_env_tid he_src)
    have hh548 := h548_holds _ (List.mem_singleton_self _)
    have ⟨h548_lo_hi, h548_ns_or⟩ := holdsInRV_pbin_and_elim hh548
    have ⟨h548_lo, h548_hi⟩ := holdsInRV_pbin_and_elim h548_lo_hi
    have ht1559 := evalIntRV_signed32_selp h548_eq
    have hm_lo : -1 ≤ toSigned .w32 (rv.cuts 776 (ctaKeyVal cid) ((t / 32) * 32)) := by
      have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) ht1559)).mp h548_lo
      simp [Cmp.eval] at h; omega
    have hm_hi : toSigned .w32 (rv.cuts 776 (ctaKeyVal cid) ((t / 32) * 32)) < 256 := by
      have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) ht1559 (evalIntRV_const _ _ _ 256))).mp h548_hi
      simp [Cmp.eval] at h; omega
    have hm_ns : toSigned .w32 (rv.cuts 776 (ctaKeyVal cid) ((t / 32) * 32)) < (sz.numSplits b : ℤ) := by
      have h1611_0 : evalIntRV rv (threadEnv L cid ((t / 32) * 32)) M₀ t5898 = some 0 := by
        have ht_src : (t / 32) * 32 < 256 := hsrc_lt
        have hrow_s : (mb : ℤ) * 8 + (((t / 32) * 32 : ℕ) : ℤ) / 32 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by omega
        vl_eval_split_mem_cta L M₀ F hSafe cid he_src hg_src b mb hb hmb
      have hns_s : evalIntRV rv (threadEnv L cid ((t / 32) * 32)) M₀ t5900 = some (sz.numSplits b : ℤ) := by
        have h762s : evalIntRV rv (threadEnv L cid ((t / 32) * 32)) M₀ t441 = some (b : ℤ) := by
          vl_eval_rv_cta F hSafe cid he_src hg_src b mb hb hmb
        have hs := evalIntRV_signed32_selp (evalIntRV_vl_ns F he_src b h762s)
        rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
      have hlt := holdsInRV_pbin_or_right_of_zero h548_ns_or h1611_0
      have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) ht1559 hns_s)).mp hlt
      simp [Cmp.eval] at h; omega
    refine ⟨⟨_, hraw, hr0, hr32⟩, ?_⟩
    set mv := toSigned .w32 (rv.cuts 776 (ctaKeyVal cid) ((t / 32) * 32))
    have ht1617 : evalIntRV rv (threadEnv L cid t) M₀ t5904 = some mv := evalIntRV_signed32_selp hraw
    have h762 : evalIntRV rv (threadEnv L cid t) M₀ t441 = some (b : ℤ) := by
      vl_eval_rv_cta F hSafe cid he hg b mb hb hmb
    have ht1613 : evalIntRV rv (threadEnv L cid t) M₀ t5900 = some (sz.numSplits b : ℤ) := by
      have hs := evalIntRV_signed32_selp (evalIntRV_vl_ns F he b h762)
      rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
    have h1619 : evalIntRV rv (threadEnv L cid t) M₀ t5906 = some 1 :=
      evalIntRV_pbin_and_ones
        (evalIntRV_pbin_and_ones (evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ (-1)) ht1617 (by simp [Cmp.eval, hm_lo]))
          (evalIntRV_zcmp_true (c := .lt) ht1617 (evalIntRV_const _ _ _ 256) (by simp [Cmp.eval, hm_hi])))
        (evalIntRV_pbin_or_right (evalIntRV_zcmp_true (c := .lt) ht1617 ht1613 (by simp [Cmp.eval, hm_ns])))
    have h1620 : evalIntRV rv (threadEnv L cid t) M₀ t5907 = some (mv + 1) :=
      evalIntRV_zbin_add ht1617 (evalIntRV_const _ _ _ 1)
    have h1621 : evalIntRV rv (threadEnv L cid t) M₀ t5908 = some ((mv + 1) % 4) :=
      evalIntRV_zbin_emod h1620 (evalIntRV_const _ _ _ 4)
    have hrem_le : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.pbin .or) t5905 (.app2 (.zcmp .le) t5908 t5900)) = some 1 :=
      evalIntRV_pbin_or_right (evalIntRV_zcmp_true (c := .le) h1621 ht1613 (by simp [Cmp.eval]; omega))
    have h1622 : evalIntRV rv (threadEnv L cid t) M₀ t5909 = some 1 := by
      have hdiv := evalIntRV_zbin_ediv h1620 (evalIntRV_const _ _ _ 4)
      have hsum := evalIntRV_zbin_add (evalIntRV_zbin_mul (evalIntRV_const _ _ _ 4) hdiv) h1621
      exact evalIntRV_pbin_or_right (evalIntRV_zcmp_true (c := .le) hsum ht1613 (by simp [Cmp.eval]; omega))
    have h1624 : evalIntRV rv (threadEnv L cid t) M₀ t5911 = some (sz.seqlen_q b : ℤ) :=
      evalIntRV_vl_specElem_seqlen_q_rv F b h762 hspecS
    have h1625 : evalIntRV rv (threadEnv L cid t) M₀ t5912 = some 1 := by
      have h771 : evalIntRV rv (threadEnv L cid t) M₀ t450 = some (sz.seqlen_q b : ℤ) := by
        vl_eval_split_mem_cta L M₀ F hSafe cid he hg b mb hb hmb
      have h761 : evalIntRV rv (threadEnv L cid t) M₀ t440 = some ((mb : ℤ) * 8 + (t : ℤ) / 32) := by
        vl_eval_rv_cta F hSafe cid he hg b mb hb hmb
      have h1246 : evalIntRV rv (threadEnv L cid t) M₀ t836 = some (sz.H : ℤ) := evalIntRV_specElem_0 hspecH
      have heq := evalIntRV_zcmp_true (c := .eq) h771 h1624 (by simp [Cmp.eval])
      have hlt := evalIntRV_zcmp_true (c := .lt) h761 (evalIntRV_zbin_mul h1624 h1246) (by simp [Cmp.eval]; nlinarith)
      exact evalIntRV_pbin_or_right (evalIntRV_pbin_and_ones heq (evalIntRV_pbin_or_right hlt))
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones (evalIntRV_pbin_and_ones (evalIntRV_pbin_and_ones h1619 hrem_le) h1622) h1625)).mpr rfl

private theorem eval_wmax_548_holds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {cid : Dim3} {t : ℕ}
    (F : PreFactsVL 8 128 256 L M₀ sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits)
    (hSafe : SafeVarlen L M₀ sz rv) (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (hg : InGrid L 256 cid t)
    (isW1 : Bool)
    (hearl : ∀ cl'' ∈ summary.cutLines, cl''.site < 776 →
      summary.CutLineBodyHoldsRV L M₀ rv cl'' ∧ summary.CutValMatchesCutRV L M₀ rv cl'')
    (hruns : HoldsInRV rv (threadEnv L cid t) M₀ (.app2 (.pbin .and) t5225 (if isW1 then t42 else t43))) :
    (∃ z, evalIntRV rv (threadEnv L cid t) M₀ t5261 = some z ∧ 0 ≤ z ∧ z < 2 ^ 32) ∧
    HoldsInRV rv (threadEnv L cid t) M₀ (.app2 (.pbin .and) t5263
      (.app2 (.pbin .or) (if isW1 then t5898 else t5220) (.app2 (.zcmp .lt) t5262 (if isW1 then t5900 else t5222)))) := by
  have he := envAgrees_threadEnv L cid t; have ht_lt : t < 256 := hg.2.2.2
  have ⟨h1540, hwarp_h⟩ := holdsInRV_pbin_and_elim hruns
  have ⟨h24, _⟩ := holdsInRV_pbin_and_elim h1540
  obtain ⟨b, mb, hb, hmb, hns2, hnsle, hcxlt, hseq0, hcx31, _, _, ht2, ht5, _, _, _, _, _, _, _⟩ :=
    evalIntRV_vl_t24_elim vlCF F (Or.inr rfl) (by decide) hL.2.2.1 hL.2.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
  have hev : ((sz.H : ℤ) * (sz.seqlen_q b : ℤ)) % 8 = 0 := by
    have := hSafe.2.2.1 b; rw [mul_comm] at this; exact_mod_cast this
  have hwarp : if isW1 then 32 ≤ t else t < 32 := by
    cases isW1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwarp_h ⊢
    · have h := evalIntRV_pnot (evalIntRV_setp_u32 (c := .gt) (evalIntRV_env_tid (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 31))
      have hv := (holdsInRV_iff_evalIntRV h).mp hwarp_h; simp [Cmp.eval] at hv; omega
    · have h := evalIntRV_setp_u32 (c := .gt) (evalIntRV_env_tid (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 31)
      have hv := (holdsInRV_iff_evalIntRV h).mp hwarp_h; simp [Cmp.eval] at hv; omega
  have hcta := evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he
  have hlane : ∀ t' : ℕ, t' < 256 → t' / 32 = t / 32 →
      -1 ≤ toSigned .w32 (rv.cuts 680 (ctaKeyVal cid) t') ∧
      toSigned .w32 (rv.cuts 680 (ctaKeyVal cid) t') < 256 ∧
      (True → toSigned .w32 (rv.cuts 680 (ctaKeyVal cid) t') < (sz.numSplits b : ℤ)) := by
    intro t' ht' hreq
    have hg' : InGrid L summary.ntid cid t' := ⟨hg.1, hg.2.1, hg.2.2.1, ht'⟩
    have he' := envAgrees_threadEnv L cid t'
    have h24' := evalIntRV_vl_t24_intro vlCF F (Or.inr rfl) (by decide) hL.2.2.1
      (fun b' => (hSafe.2.1.1 b').2) hcuts he' hg' b mb hb hmb hns2 hcxlt
    have hcta' := evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he'
    have htid' := evalIntRV_env_tid (rv := rv) (M₀ := M₀) he'
    have hrow' : (mb : ℤ) * 8 + (t' : ℤ) / 32 < (sz.H : ℤ) * (sz.seqlen_q b : ℤ) := by omega
    cases isW1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hwarp
      have h501_runs : HoldsInRV rv (threadEnv L cid t') M₀ t1039 := by
        have ht_w0 : t' < 32 := by omega
        have h24s : evalIntRV rv (threadEnv L cid t') M₀ t24 = some 1 := h24'
        vl_eval_rv
      have ⟨heq, _, hhs⟩ := vl_earlier_cut_val (cl := summary.cutLines[23]'(by decide))
        (cl' := summary.cutLines[22]'(by decide)) hearl (List.getElem_mem _) (by decide) rfl rfl rfl
        hg' h501_runs hcta' htid'
      have hh := hhs _ (List.mem_singleton_self _)
      have ⟨hlo_hi, hns_or⟩ := holdsInRV_pbin_and_elim hh
      have ⟨hlo, hhi⟩ := holdsInRV_pbin_and_elim hlo_hi
      have ht1530 := evalIntRV_signed32_selp heq
      have hrm1 : -1 ≤ toSigned .w32 (rv.cuts 680 (ctaKeyVal cid) t') := by
        have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) ht1530)).mp hlo
        simp [Cmp.eval] at h; omega
      have hr16 : toSigned .w32 (rv.cuts 680 (ctaKeyVal cid) t') < 256 := by
        have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) ht1530 (evalIntRV_const _ _ _ 256))).mp hhi
        simp [Cmp.eval] at h; omega
      have h1535_0 : evalIntRV rv (threadEnv L cid t') M₀ t5220 = some 0 := by
        vl_eval_split_mem_cta L M₀ F hSafe cid he' hg' b mb hb hmb
      have hns_s : evalIntRV rv (threadEnv L cid t') M₀ t5222 = some (sz.numSplits b : ℤ) := by
        have h54s : evalIntRV rv (threadEnv L cid t') M₀ t55 = some (b : ℤ) := by
          vl_eval_rv_cta F hSafe cid he' hg' b mb hb hmb
        have hs := evalIntRV_signed32_selp (evalIntRV_vl_ns F he' b h54s)
        rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
      have hlt := holdsInRV_pbin_or_right_of_zero hns_or h1535_0
      have hrns : toSigned .w32 (rv.cuts 680 (ctaKeyVal cid) t') < (sz.numSplits b : ℤ) := by
        have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) ht1530 hns_s)).mp hlt
        simp [Cmp.eval] at h; omega
      exact ⟨hrm1, hr16, fun _ => hrns⟩
    · simp only [↓reduceIte] at hwarp
      have h501_runs : HoldsInRV rv (threadEnv L cid t') M₀ t5303 := by
        have ht_w1 : 31 < t' := by omega
        have h24s : evalIntRV rv (threadEnv L cid t') M₀ t24 = some 1 := h24'
        vl_eval_rv
      have ⟨heq, _, hhs⟩ := vl_earlier_cut_val (cl := summary.cutLines[37]'(by decide))
        (cl' := summary.cutLines[36]'(by decide)) hearl (List.getElem_mem _) (by decide) rfl rfl rfl
        hg' h501_runs hcta' htid'
      have hh := hhs _ (List.mem_singleton_self _)
      have ⟨hlo_hi, hns_or⟩ := holdsInRV_pbin_and_elim hh
      have ⟨hlo, hhi⟩ := holdsInRV_pbin_and_elim hlo_hi
      have ht1607 := evalIntRV_signed32_selp heq
      have hrm1 : -1 ≤ toSigned .w32 (rv.cuts 680 (ctaKeyVal cid) t') := by
        have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) ht1607)).mp hlo
        simp [Cmp.eval] at h; omega
      have hr16 : toSigned .w32 (rv.cuts 680 (ctaKeyVal cid) t') < 256 := by
        have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) ht1607 (evalIntRV_const _ _ _ 256))).mp hhi
        simp [Cmp.eval] at h; omega
      have h1611_0 : evalIntRV rv (threadEnv L cid t') M₀ t5898 = some 0 := by
        vl_eval_split_mem_cta L M₀ F hSafe cid he' hg' b mb hb hmb
      have hns_s : evalIntRV rv (threadEnv L cid t') M₀ t5900 = some (sz.numSplits b : ℤ) := by
        have h762s : evalIntRV rv (threadEnv L cid t') M₀ t441 = some (b : ℤ) := by
          vl_eval_rv_cta F hSafe cid he' hg' b mb hb hmb
        have hs := evalIntRV_signed32_selp (evalIntRV_vl_ns F he' b h762s)
        rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
      have hlt := holdsInRV_pbin_or_right_of_zero hns_or h1611_0
      have hrns : toSigned .w32 (rv.cuts 680 (ctaKeyVal cid) t') < (sz.numSplits b : ℤ) := by
        have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) ht1607 hns_s)).mp hlt
        simp [Cmp.eval] at h; omega
      exact ⟨hrm1, hr16, fun _ => hrns⟩
  obtain ⟨r, hr, hr0, hr32, hrm1, hr16, hrns⟩ :=
    vl_warp_max32_eval (sMvi := 680) (ctaTerm := t1) (maxS := 256) (ns := (sz.numSplits b : ℤ)) (P := True)
      (by norm_num) he ht_lt hcta hlane
  have ht1558 : evalIntRV rv (threadEnv L cid t) M₀ t5261 = some r := hr
  refine ⟨⟨r, ht1558, hr0, hr32⟩, ?_⟩
  have ht1559 := evalIntRV_signed32_selp ht1558
  have h1560 : evalIntRV rv (threadEnv L cid t) M₀ t5263 = some 1 :=
    evalIntRV_pbin_and_ones (evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ (-1)) ht1559 (by simp [Cmp.eval, hrm1]))
      (evalIntRV_zcmp_true (c := .lt) ht1559 (evalIntRV_const _ _ _ 256) (by simp [Cmp.eval, hr16]))
  cases isW1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have ht1537 : evalIntRV rv (threadEnv L cid t) M₀ t5222 = some (sz.numSplits b : ℤ) := by
      have h54 : evalIntRV rv (threadEnv L cid t) M₀ t55 = some (b : ℤ) := by
        vl_eval_rv_cta F hSafe cid he hg b mb hb hmb
      have hs := evalIntRV_signed32_selp (evalIntRV_vl_ns F he b h54)
      rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones h1560
      (evalIntRV_pbin_or_right (evalIntRV_zcmp_true (c := .lt) ht1559 ht1537 (by simp [Cmp.eval, hrns trivial]))))).mpr rfl
  · simp only [↓reduceIte]
    have ht1613 : evalIntRV rv (threadEnv L cid t) M₀ t5900 = some (sz.numSplits b : ℤ) := by
      have h762 : evalIntRV rv (threadEnv L cid t) M₀ t441 = some (b : ℤ) := by
        vl_eval_rv_cta F hSafe cid he hg b mb hb hmb
      have hs := evalIntRV_signed32_selp (evalIntRV_vl_ns F he b h762)
      rw [toSigned_w32_of_lt (by omega : (sz.numSplits b : ℤ) < 2 ^ 31)] at hs; exact hs
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones h1560
      (evalIntRV_pbin_or_right (evalIntRV_zcmp_true (c := .lt) ht1559 ht1613 (by simp [Cmp.eval, hrns trivial]))))).mpr rfl

theorem cuts_hold_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : FlashAttnFwdCombine_State 𝕜 sz.B sz.H sz.Dv sz.seqlen_q)
      (i_in : FlashAttnFwdCombine_In 𝕜 sz.B sz.H sz.Dv sz.seqlen_q sz.numSplits) (rv : RunVal 𝕜),
      SafeVarlen L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro L M₀ sz s_st i_in rv hSafe hL hM _ hpre hcuts cl hcl
  let F := launch_pre_facts hL hM hpre
  change cl ∈ summary.cutLines at hcl; dsimp only [summary] at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  have hspecH := hSafe.2.2.2.2.2.1; have hH_lt := F.hH_lt
  have hcut153 : ∀ cid t, InGrid L summary.ntid cid t →
      (∃ z, evalIntRV rv (threadEnv L cid t) M₀ t92 = some z ∧ 0 ≤ z ∧ z < 2 ^ 32) ∧
      HoldsInRV rv (threadEnv L cid t) M₀ t964 := fun cid t hg => by
    have he := envAgrees_threadEnv L cid t
    have h91 : evalIntRV rv (threadEnv L cid t) M₀ t92 = some (ctaBidb L rv cid) := evalIntRV_vl_t91 F he
    have ⟨h0, h31⟩ : 0 ≤ ctaBidb L rv cid ∧ ctaBidb L rv cid < 2 ^ 31 := by
      rcases F.halgo_01 with h0 | h1
      · simp only [ctaBidb, h0, ↓reduceIte]
        have := hL.2.2.2.2.1; have := hg.2.2.1; omega
      · simp only [ctaBidb, h1, one_ne_zero, ↓reduceIte]
        have ⟨h141_0, h141_31, _, _⟩ := vl_cut141_143_bounds vlCF hcuts hg
        exact ⟨h141_0, h141_31⟩
    have hs := evalIntRV_signed32_of_lt h91 h0 h31
    exact ⟨⟨ctaBidb L rv cid, h91, h0, by omega⟩,
      (holdsInRV_iff_evalIntRV (evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ 0) hs (by simp [Cmp.eval, h0]))).mpr rfl⟩
  have hcut190 : ∀ cid t, InGrid L summary.ntid cid t →
      (∃ z, evalIntRV rv (threadEnv L cid t) M₀ t965 = some z ∧ 0 ≤ z ∧ z < 2 ^ 32) ∧
      HoldsInRV rv (threadEnv L cid t) M₀ t966 := fun cid t hg => by
    have he := envAgrees_threadEnv L cid t
    have h1376 : evalIntRV rv (threadEnv L cid t) M₀ t965 = some (ctaMBlock L rv cid) := evalIntRV_vl_t1376 F he
    have ⟨h0, h31⟩ : 0 ≤ ctaMBlock L rv cid ∧ ctaMBlock L rv cid < 2 ^ 31 := by
      rcases F.halgo_01 with h0 | h1
      · simp only [ctaMBlock, h0, ↓reduceIte]
        have := hL.2.2.1; have := hg.1; omega
      · simp only [ctaMBlock, h1, one_ne_zero, ↓reduceIte]
        have ⟨_, _, h143_0, h143_31⟩ := vl_cut141_143_bounds vlCF hcuts hg
        exact ⟨h143_0, h143_31⟩
    have hs := evalIntRV_signed32_of_lt h1376 h0 h31
    exact ⟨⟨ctaMBlock L rv cid, h1376, h0, by omega⟩,
      (holdsInRV_iff_evalIntRV (evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ 0) hs (by simp [Cmp.eval, h0]))).mpr rfl⟩
  have hcut203 : ∀ cid t, InGrid L summary.ntid cid t → HoldsInRV rv (threadEnv L cid t) M₀ t24 →
      (∃ z, evalIntRV rv (threadEnv L cid t) M₀ t16 = some z ∧ 0 ≤ z ∧ z < 2 ^ 32) ∧
      HoldsInRV rv (threadEnv L cid t) M₀ t968 := fun cid t hg h24 => by
    have he := envAgrees_threadEnv L cid t
    obtain ⟨b, mb, _, _, _, _, _, hseq0, _, _, _, _, _, _, _, ht16, _, _, _, _⟩ :=
      evalIntRV_vl_t24_elim vlCF F (Or.inr rfl) (by decide) hL.2.2.1 hL.2.2.2.1
        (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
    have ht16' : evalIntRV rv (threadEnv L cid t) M₀ t16 = some (sz.seqlen_q b : ℤ) := ht16
    have hseq_lt := F.hseq_lt b; have hmax_lt := F.hmax_idx_lt b
    exact ⟨⟨sz.seqlen_q b, ht16', by omega, by omega⟩, by
      have h1246 : evalIntRV rv (threadEnv L cid t) M₀ t836 = some (sz.H : ℤ) := evalIntRV_specElem_0 hspecH
      have h1378 := evalIntRV_signed32_selp ht16'
      rw [toSigned_w32_of_lt hseq_lt] at h1378
      exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones
        (evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ 1) h1378 (by simp [Cmp.eval]; omega))
        (evalIntRV_zcmp_true (c := .lt) (evalIntRV_zbin_mul h1378 h1246) (evalIntRV_const _ _ _ 2147483648) (by simp [Cmp.eval]; nlinarith)))).mpr rfl⟩
  have hcut562 : ∀ cid t, InGrid L summary.ntid cid t → HoldsInRV rv (threadEnv L cid t) M₀ t24 →
      (∃ z, evalIntRV rv (threadEnv L cid t) M₀ t39 = some z ∧ 0 ≤ z ∧ z < 2 ^ 32) ∧
      HoldsInRV rv (threadEnv L cid t) M₀ t5267 := fun cid t hg h24 => by
    have he := envAgrees_threadEnv L cid t
    obtain ⟨b, mb, _, _, _, _, _, hseq0, _, _, _, _, _, _, _, _, _, _, ht38, _⟩ :=
      evalIntRV_vl_t24_elim vlCF F (Or.inr rfl) (by decide) hL.2.2.1 hL.2.2.2.1
        (fun b' => (hSafe.2.1.1 b').2) hcuts he hg h24
    have ht38' : evalIntRV rv (threadEnv L cid t) M₀ t39 = some (sz.seqlen_q b : ℤ) := ht38
    have hseq_lt := F.hseq_lt b; have hmax_lt := F.hmax_idx_lt b
    exact ⟨⟨sz.seqlen_q b, ht38', by omega, by omega⟩, by
      have h1246 : evalIntRV rv (threadEnv L cid t) M₀ t836 = some (sz.H : ℤ) := evalIntRV_specElem_0 hspecH
      have h1563 := evalIntRV_signed32_selp ht38'
      rw [toSigned_w32_of_lt hseq_lt] at h1563
      exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones
        (evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ 1) h1563 (by simp [Cmp.eval]; omega))
        (evalIntRV_zcmp_true (c := .lt) (evalIntRV_zbin_mul h1563 h1246) (evalIntRV_const _ _ _ 2147483648) (by simp [Cmp.eval]; nlinarith)))).mpr rfl⟩
  rcases hcl with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- CL[0..8]: loop-54 cutLines (`Var.iter 0` unassigned under `threadEnv`, vacuous for both algo 0 & 1)
  · exact vl_cut_vacuous_iter0_std rfl
  · exact vl_cut_vacuous_iter0_std rfl
  · exact vl_cut_vacuous_iter0_94 rfl
  · exact vl_cut_vacuous_iter0_std rfl
  · exact vl_cut_vacuous_iter0_std rfl
  · exact vl_cut_vacuous_iter0_std rfl
  · exact vl_cut_vacuous_iter0_std rfl
  · exact vl_cut_vacuous_iter0_std rfl
  · exact vl_cut_vacuous_iter0_std rfl
  -- CL[9..13]: algo-1 post-loop-54 ballot & bidb/m_block cuts
  · exact vl_algo1_cut130 F hSafe.1 rfl rfl rfl rfl rfl rfl
  · exact vl_algo1_cut133 rfl rfl rfl rfl rfl rfl
  · exact vl_algo1_cut140 F hSafe.1 rfl
      (List.getElem_mem (l := summary.cutLines) (n := 10) (by decide)) (by decide) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl
  · exact vl_algo1_cut141 F hSafe.1 rfl
      (List.getElem_mem (l := summary.cutLines) (n := 10) (by decide)) (by decide) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl
  · exact vl_algo1_cut143 F hSafe.1 rfl hL.2.2.1
      (List.getElem_mem (l := summary.cutLines) (n := 9) (by decide)) (by decide) rfl rfl rfl rfl
      (List.getElem_mem (l := summary.cutLines) (n := 10) (by decide)) (by decide) rfl rfl rfl rfl
      (List.getElem_mem (l := summary.cutLines) (n := 11) (by decide)) (by decide) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl
  -- CL[14..27]: warp 0
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg _ => hcut153 cid t hg
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg _ => hcut190 cid t hg
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg h24 => hcut203 cid t hg h24
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg hr => let ⟨h1, h2, _⟩ := eval_cut_337_holds F hSafe hL hcuts hg hr; ⟨h1, h2⟩
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg hr => eval_mvi_501_w0_holds F hSafe hL hcuts hg (holdsInRV_pbin_and_elim hr).1
  · exact vl_cut_single rfl rfl rfl rfl fun hearl cid t hg hr => eval_wmax_548_holds F hSafe hL hcuts hg false hearl hr
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg hr => hcut562 cid t hg (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hr).1).1
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_single rfl rfl rfl rfl fun hearl cid t hg hr => eval_bcast_579_holds F hSafe hL hcuts hg false hearl hr
  -- CL[28..41]: warps 1..7
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg _ => hcut153 cid t hg
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg _ => hcut190 cid t hg
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg h24 => hcut203 cid t hg h24
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg hr => let ⟨h1, _, h3⟩ := eval_cut_337_holds F hSafe hL hcuts hg hr; ⟨h1, h3⟩
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg hr => eval_mvi_501_w1_holds F hSafe hL hcuts hg (holdsInRV_pbin_and_elim hr).1
  · exact vl_cut_single rfl rfl rfl rfl fun hearl cid t hg hr => eval_wmax_548_holds F hSafe hL hcuts hg true hearl hr
  · exact vl_cut_single rfl rfl rfl rfl fun _ cid t hg hr => hcut562 cid t hg (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hr).1).1
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_trivial_no_holds (by decide) rfl
  · exact vl_cut_single rfl rfl rfl rfl fun hearl cid t hg hr => eval_bcast_579_holds F hSafe hL hcuts hg true hearl hr

/-! ### Output coverage (`elements_written_of_multi_split`) -/


end StructuralProofs
end FA_3.FlashAttnFwdCombine.«52cb2de993».Structural
