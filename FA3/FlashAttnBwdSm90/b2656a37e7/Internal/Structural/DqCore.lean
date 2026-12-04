import FA3.FlashAttnBwdSm90.b2656a37e7.Internal.Structural.Ctx

/-! LPT scheduler cuts and accumulator view lemmas for `FA-3/FlashAttnBwdSm90` (`b2656a37e7`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay PtxSem.Symbolic.Reconstruct.StructuralTactic
open FA_3.FlashAttnBwdSm90.Common
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb0ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb0EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb0EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.b2656a37e7.Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

structure LptSched (L : Launch 𝕜) (sz : Sizes) (cuts : CutVal) (cid : Dim3) : Type where
  sec : ℤ
  rem : ℤ
  d   : ℤ
  nb  : ℤ
  bh  : ℤ
  b   : ℤ
  h   : ℤ
  hG_pos   : 0 < sz.G
  hNN_pos  : 0 < sz.NN
  hcx_lt31 : (cid.x : ℤ) < 2 ^ 31
  hcy0     : cid.y = 0
  hcz0     : cid.z = 0
  hHB_lt31 : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) < 2 ^ 31
  hsec_eq  : sec = (cid.x : ℤ) / paramInt L 1304 .w32
  hrem_eq  : rem = (cid.x : ℤ) % paramInt L 1304 .w32
  hd_eq    : d = if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
  hnb_eq   : nb = rem / d
  hbh_eq   : bh = sec * paramInt L 1292 .w32 + rem % d
  hb_eq    : b = bh / ((sz.Hk * sz.G : ℕ) : ℤ)
  hh_eq    : h = bh % ((sz.Hk * sz.G : ℕ) : ℤ)
  hsec_rng : 0 ≤ sec ∧ sec ≤ paramInt L 1328 .w32
  hrem_rng : 0 ≤ rem ∧ rem < paramInt L 1304 .w32
  hd_rng   : 1 ≤ d ∧ d ≤ paramInt L 1292 .w32
  hnb_rng  : 0 ≤ nb ∧ nb < sz.NN
  hbh_rng  : 0 ≤ bh ∧ bh < ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)
  hb_rng   : 0 ≤ b ∧ b < sz.B
  hh_rng   : 0 ≤ h ∧ h < ((sz.Hk * sz.G : ℕ) : ℤ)
  hcase_lt : sec < paramInt L 1328 .w32 → rem < (sz.NN : ℤ) * paramInt L 1292 .w32
  hcase_ge : ¬ sec < paramInt L 1328 .w32 →
    sec = paramInt L 1328 .w32 ∧
    0 < (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 ∧
    d = (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 ∧
    rem < (sz.NN : ℤ) * d
  hcut_b   : cuts 193 (cid.x : ℤ) 0 = b
  hcut_nb  : cuts 138 (cid.x : ℤ) 0 = nb
  hcut_h   : cuts 1604 (cid.x : ℤ) 0 = h

def extract_lpt_sched {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat}
    (C : BwdCtx L M₀ sz)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid : InGrid L summary.ntid cid t)
    (hcuts : summary.CutValSatisfies L M₀ cuts) :
    LptSched L sz cuts cid := by
  have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos
  have hcx_lt : cid.x < sz.NN * (sz.Hk * sz.G) * sz.B := by have := hgrid.1; rw [C.hgx] at this; exact this
  have hcy0 : cid.y = 0 := by have := hgrid.2.1; rw [C.hgy] at this; omega
  have hcz0 : cid.z = 0 := by have := hgrid.2.2.1; rw [C.hgz] at this; omega
  have hcx_lt31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
  have hG_pos : 0 < sz.G := by
    by_contra h0; have : sz.G = 0 := by omega
    simp [this] at hcx_lt
  have hNN_pos : 0 < sz.NN := by
    by_contra h0; have : sz.NN = 0 := by omega
    simp [this] at hcx_lt
  have hH_pos : 0 < ((sz.Hk * sz.G : ℕ) : ℤ) := by
    have : 0 < sz.Hk * sz.G := Nat.mul_pos hHk_pos hG_pos; exact_mod_cast this
  have hNNHB_lt31 : (sz.NN : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) < 2 ^ 31 := by
    have := hL.2.2.1; rw [C.hgx] at this
    exact_mod_cast this
  have hHB_lt31 : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) < 2 ^ 31 := by
    have h1 : 1 * (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) ≤ (sz.NN : ℤ) * (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) :=
      mul_le_mul_of_nonneg_right (by omega) (by nlinarith)
    linarith
  have hcx_ltZ : (cid.x : ℤ) < (sz.NN : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by
    exact_mod_cast hcx_lt
  have hlb := lpt_scheduler_bounds (B := (sz.B : ℤ)) (H := ((sz.Hk * sz.G : ℕ) : ℤ)) (NN := (sz.NN : ℤ))
    (L2m := paramInt L 1292 .w32) (L2M := paramInt L 1304 .w32) (q := paramInt L 1328 .w32)
    (L2r := paramInt L 1316 .w32) (x := (cid.x : ℤ))
    (by omega) hH_pos (by omega) C.hp1292_pos C.hp1304_eq C.hp1328_eq C.hp1316_eq
    (Int.natCast_nonneg _) hcx_ltZ
  dsimp only at hlb
  rcases hlb with ⟨hsec_nn, hsec_le, hrem_nn, hrem_lt, hd_lo, hd_hi, hnb_nn, hnb_lt,
    hbh_nn, hbh_lt, hb_nn, hb_lt, hh_nn, hh_lt, hcase_lt, hcase_ge⟩
  set sec : ℤ := (cid.x : ℤ) / paramInt L 1304 .w32
  set rem : ℤ := (cid.x : ℤ) % paramInt L 1304 .w32
  set d   : ℤ := if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
  set nb  : ℤ := rem / d
  set bh  : ℤ := sec * paramInt L 1292 .w32 + rem % d
  set b   : ℤ := bh / ((sz.Hk * sz.G : ℕ) : ℤ)
  set h   : ℤ := bh % ((sz.Hk * sz.G : ℕ) : ℤ)
  set env := cutThreadEnv cuts L cid t
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv]
  have hcy_ev : evalInt env M₀ (.var (.sreg .ctaidY)) = some 0 := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, hcy0]
  have hcz_ev : evalInt env M₀ (.var (.sreg .ctaidZ)) = some 0 := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, hcz0]
  have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
  have hp1268 : evalInt env M₀ (.var (.param 1268 .w32)) = some (sz.NN : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1268, C.hp1268_eq]
  have hp1280 : evalInt env M₀ (.var (.param 1280 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1280, C.hp1280_eq]
  have hp1292 : evalInt env M₀ (.var (.param 1292 .w32)) = some (paramInt L 1292 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1292]
  have hp1304 : evalInt env M₀ (.var (.param 1304 .w32)) = some (paramInt L 1304 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1304]
  have hp1316 : evalInt env M₀ (.var (.param 1316 .w32)) = some (paramInt L 1316 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1316]
  have hp1328 : evalInt env M₀ (.var (.param 1328 .w32)) = some (paramInt L 1328 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1328]
  have hq_nn : 0 ≤ paramInt L 1328 .w32 := by rw [C.hp1328_eq]; exact Int.ediv_nonneg (by nlinarith) (by omega)
  have hq_lt31 : paramInt L 1328 .w32 < 2 ^ 31 := by
    rw [C.hp1328_eq]
    have : (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) / paramInt L 1292 .w32 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) :=
      Int.ediv_le_self (paramInt L 1292 .w32) (by nlinarith)
    omega
  have hp1316_nn : 0 ≤ paramInt L 1316 .w32 := by
    rw [C.hp1316_eq]; split_ifs
    · omega
    · exact Int.emod_nonneg _ (by omega)
  have hp1316_lt31 : paramInt L 1316 .w32 < 2 ^ 31 := by
    rw [C.hp1316_eq]; split_ifs
    · omega
    · have := Int.emod_lt_of_pos (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) (by omega : 0 < paramInt L 1292 .w32)
      have := C.hp1292_lt31; omega
  have hL2m_pos := C.hp1292_pos; have hL2m_lt31 := C.hp1292_lt31
  have hL2M_pos : 0 < paramInt L 1304 .w32 := by rw [C.hp1304_eq]; nlinarith
  have hL2M_lt31 := C.hp1304_lt31
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  have hNN_lt31 : (sz.NN : ℤ) < 2 ^ 31 := by have := C.hseqk_le; have := C.hNN_eq; omega
  have ht380 : evalInt env M₀ t380 = some (paramInt L 1304 .w32) := by structural_eval_dag
  have ht381 : evalInt env M₀ t381 = some sec := by structural_eval_dag
  have ht385 : evalInt env M₀ t385 = some rem := by structural_eval_dag
  have ht391 : evalInt env M₀ t391 = some (sz.NN : ℤ) := by structural_eval_dag
  have ht392 : evalInt env M₀ t392 = some (paramInt L 1292 .w32) := by structural_eval_dag
  have ht393 : evalInt env M₀ t393 = some d := by
    have hq_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1328 .w32))) =
        some (paramInt L 1328 .w32) := by structural_eval_dag
    have hr_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1316 .w32))) =
        some (paramInt L 1316 .w32) := by structural_eval_dag
    have hcmp := evalInt_zcmp (c := .lt) ht381 hq_ev
    simp only [Cmp.eval, decide_eq_true_eq] at hcmp
    dsimp only [t393, d]
    split_ifs with hlt
    · rw [if_pos hlt] at hcmp; exact evalInt_selp_true hcmp ht392
    · rw [if_neg hlt] at hcmp; exact evalInt_selp_false hcmp hr_ev
  have ht394 : evalInt env M₀ t394 = some nb := by structural_eval_dag
  have ht405 : evalInt env M₀ t405 = some bh := by structural_eval_dag
  have ht410 : evalInt env M₀ t410 = some (sz.B : ℤ) := by structural_eval_dag
  have ht411 : evalInt env M₀ t411 = some ((sz.Hk * sz.G : ℕ) : ℤ) := by structural_eval_dag
  have ht412 : evalInt env M₀ t412 = some b := by structural_eval_dag
  have ht416 : evalInt env M₀ t416 = some h := by structural_eval_dag
  have ht0 : evalInt env M₀ t0 = some (cid.x : ℤ) := by structural_eval_dag
  have ht1 : evalInt env M₀ t1 = some (cid.x : ℤ) := by structural_eval_dag
  have ht2 : evalInt env M₀ t2 = some (cuts 193 (cid.x : ℤ) 0) :=
    evalInt_cutValue ht1 (evalInt_const env M₀ 0)
  have ht6 : evalInt env M₀ t6 = some (cuts 138 (cid.x : ℤ) 0) :=
    evalInt_cutValue ht1 (evalInt_const env M₀ 0)
  have ht28 : evalInt env M₀ t28 = some (cuts 1604 (cid.x : ℤ) 0) :=
    evalInt_cutValue ht1 (evalInt_const env M₀ 0)
  have extract_cut : ∀ {ct tSigned tRhs : SymTerm} {cv rhs : ℤ},
      evalInt env M₀ ct = some cv →
      evalInt env M₀ tRhs = some rhs →
      tSigned = SymTerm.app3 Fn3.selp
        (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) ct)
        (SymTerm.app2 (Fn2.zbin ZBin.sub ZTy.int) ct (SymTerm.const 4294967296)) ct →
      0 ≤ rhs → rhs < 2 ^ 31 →
      HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin PBin.and)
        (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) ct)
        (SymTerm.app2 (Fn2.zcmp Cmp.lt) ct (SymTerm.const 4294967296))) →
      HoldsIn env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) tSigned tRhs) →
      cv = rhs := by
    intro ct tSigned tRhs cv rhs hct hrhs htS hr0 hr31 hrng heq
    have hrng' := holdsIn_pbin_and_elim hrng
    have hc0 := evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hct
    simp only [Cmp.eval, decide_eq_true_eq] at hc0
    have h0 : 0 ≤ cv := (holdsIn_ite_iff hc0).mp hrng'.1
    have hc32 := evalInt_zcmp (c := .lt) hct (evalInt_const env M₀ 4294967296)
    simp only [Cmp.eval, decide_eq_true_eq] at hc32
    have hlt32 : cv < 4294967296 := (holdsIn_ite_iff hc32).mp hrng'.2
    subst htS
    have hs_ev : evalInt env M₀ (SymTerm.app3 Fn3.selp
        (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) ct)
        (SymTerm.app2 (Fn2.zbin ZBin.sub ZTy.int) ct (SymTerm.const 4294967296)) ct) =
        some (if 2147483648 ≤ cv then cv - 4294967296 else cv) := by
      have hc := evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) hct
      simp only [Cmp.eval, decide_eq_true_eq] at hc
      split_ifs with hge
      · rw [if_pos hge] at hc
        exact evalInt_selp_true hc (by simpa using evalInt_zbin_sub hct (evalInt_const env M₀ 4294967296))
      · rw [if_neg hge] at hc
        exact evalInt_selp_false hc hct
    have heq' : (if 2147483648 ≤ cv then cv - 4294967296 else cv) = rhs :=
      (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .eq) hs_ev hrhs)).mp heq
    split_ifs at heq' <;> omega
  have hcf0 : HoldsIn env M₀ (summary.cutFacts[0]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t hgrid
  have hcf1 : HoldsIn env M₀ (summary.cutFacts[1]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t hgrid
  have hcf3 : HoldsIn env M₀ (summary.cutFacts[3]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t hgrid
  have hcf4 : HoldsIn env M₀ (summary.cutFacts[4]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t hgrid
  have hcf7 : HoldsIn env M₀ (summary.cutFacts[7]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t hgrid
  have hcf8 : HoldsIn env M₀ (summary.cutFacts[8]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t hgrid
  dsimp only [summary, List.getElem_cons_succ, List.getElem_cons_zero] at hcf0 hcf1 hcf3 hcf4 hcf7 hcf8
  have hcut_b : cuts 193 (cid.x : ℤ) 0 = b :=
    extract_cut ht2 ht412 rfl hb_nn (by omega) hcf0 (holdsIn_pbin_and_elim hcf1).2
  have hcut_nb : cuts 138 (cid.x : ℤ) 0 = nb :=
    extract_cut ht6 ht394 rfl hnb_nn (by omega) hcf3 (holdsIn_pbin_and_elim hcf4).2
  have hcut_h : cuts 1604 (cid.x : ℤ) 0 = h :=
    extract_cut ht28 ht416 rfl hh_nn (by omega) hcf7 (holdsIn_pbin_and_elim hcf8).2
  exact {
    sec, rem, d, nb, bh, b, h
    hG_pos, hNN_pos, hcx_lt31, hcy0, hcz0, hHB_lt31
    hsec_eq := rfl, hrem_eq := rfl, hd_eq := rfl, hnb_eq := rfl, hbh_eq := rfl, hb_eq := rfl, hh_eq := rfl
    hsec_rng := ⟨hsec_nn, hsec_le⟩, hrem_rng := ⟨hrem_nn, hrem_lt⟩, hd_rng := ⟨hd_lo, hd_hi⟩
    hnb_rng := ⟨hnb_nn, hnb_lt⟩, hbh_rng := ⟨hbh_nn, hbh_lt⟩
    hb_rng := ⟨hb_nn, hb_lt⟩, hh_rng := ⟨hh_nn, hh_lt⟩
    hcase_lt, hcase_ge, hcut_b, hcut_nb, hcut_h
  }

structure LptCore {cuts : CutVal} {cid : Dim3} (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (C : BwdCtx L M₀ sz)
    (env : Var → Option (Val 𝕜)) (S : LptSched L sz cuts cid) : Type where
  mMin    : ℤ
  hmMin_eq : mMin = max 0 ((S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64)
  hmMin_rng : 0 ≤ mMin ∧ mMin < 2 ^ 16
  ht0     : evalInt env M₀ t0 = some (cid.x : ℤ)
  ht1     : evalInt env M₀ t1 = some (cid.x : ℤ)
  ht2     : evalInt env M₀ t2 = some S.b
  ht3     : evalInt env M₀ t3 = some 1
  ht5     : evalInt env M₀ t5 = some (sz.NM : ℤ)
  ht6     : evalInt env M₀ t6 = some S.nb
  ht9     : evalInt env M₀ t9 = some S.nb
  ht12    : evalInt env M₀ t12 = some mMin
  ht28    : evalInt env M₀ t28 = some S.h
  ht35    : evalInt env M₀ t35 = some S.b
  ht36    : evalInt env M₀ t36 = some S.h
  ht42    : evalInt env M₀ t42 = some mMin
  ht43    : evalInt env M₀ t43 = some mMin
  ht170   : evalInt env M₀ t170 = some S.h
  ht172   : evalInt env M₀ t172 = some (S.h / (sz.G : ℤ))
  ht177   : evalInt env M₀ t177 = some (S.h / (sz.G : ℤ))
  ht179   : evalInt env M₀ t179 = some S.nb
  ht14_imp : HoldsIn env M₀ t14 → mMin < (sz.NM : ℤ)
  ht164_imp : HoldsIn env M₀ t164 → mMin < (sz.NM : ℤ)

def eval_lpt_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat}
    (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid)
    (loop : Option LoopSummary) (iter : Nat) (boxElems : Option Nat) (boxElem : Nat) :
    LptCore L M₀ sz C (cutIterBoxEnv cuts L cid t loop iter boxElems boxElem) S := by
  set env := cutIterBoxEnv cuts L cid t loop iter boxElems boxElem
  have hvar_eq : ∀ v : Var, (∀ d, v ≠ .iter d) → v ≠ .boxElem →
      env v = cutThreadEnv cuts L cid t v := by
    intro v hni hnb
    simp only [env, cutIterBoxEnv, cutIterEnv]
    cases boxElems with
    | none =>
      cases loop with
      | none => rfl
      | some l => simp [boxEnvAt, LoopSummary.envAt, beq_iff_eq, hni l.depth]
    | some _ =>
      cases loop with
      | none => simp [boxEnvAt, LoopSummary.envAt, beq_iff_eq, hnb]
      | some l => simp [boxEnvAt, LoopSummary.envAt, beq_iff_eq, hni l.depth, hnb]
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.sreg .ctaidX) (fun _ h => nomatch h) (fun h => nomatch h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv]
  have hcy_ev : evalInt env M₀ (.var (.sreg .ctaidY)) = some 0 := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.sreg .ctaidY) (fun _ h => nomatch h) (fun h => nomatch h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv, S.hcy0]
  have hcz_ev : evalInt env M₀ (.var (.sreg .ctaidZ)) = some 0 := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.sreg .ctaidZ) (fun _ h => nomatch h) (fun h => nomatch h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv, S.hcz0]
  have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.param 0 .w32) (fun _ h => nomatch h) (fun h => nomatch h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
  have hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.param 16 .w32) (fun _ h => nomatch h) (fun h => nomatch h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_16, C.hp16_eq]
  have hp972 : evalInt env M₀ (.var (.param 972 .w32)) = some 0 := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.param 972 .w32) (fun _ h => nomatch h) (fun h => nomatch h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_972, C.hp972_eq]
  have hp1168 : evalInt env M₀ (.var (.param 1168 .w32)) = some (sz.G : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.param 1168 .w32) (fun _ h => nomatch h) (fun h => nomatch h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1168, C.hp1168_eq]
  have hcut_ev : ∀ s w (a b : SymTerm) va vb,
      evalInt env M₀ a = some va → evalInt env M₀ b = some vb →
      evalInt env M₀ (.app2 (.cutValue s w) a b) = some (cuts s va vb) := by
    intro s w a b va vb ha hb
    rw [evalInt, SymTerm.evalVal]
    simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Fn2.evalVal,
      hvar_eq (.cutAt s va vb) (fun _ h => nomatch h) (fun h => nomatch h), cutThreadEnv, withCutVal]
  have hcx_lt31 := S.hcx_lt31
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hsk_pos := C.hseqk_pos; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hG_pos := S.hG_pos; have hG_lt31 := C.hG_lt31
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  have hb_rng := S.hb_rng; have hnb_rng := S.hnb_rng; have hh_rng := S.hh_rng
  have ht0 : evalInt env M₀ t0 = some (cid.x : ℤ) := by structural_eval_dag
  have ht1 : evalInt env M₀ t1 = some (cid.x : ℤ) := by structural_eval_dag
  have ht2 : evalInt env M₀ t2 = some S.b := by
    rw [← S.hcut_b]; exact hcut_ev 193 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
  have ht6 : evalInt env M₀ t6 = some S.nb := by
    rw [← S.hcut_nb]; exact hcut_ev 138 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
  have ht28 : evalInt env M₀ t28 = some S.h := by
    rw [← S.hcut_h]; exact hcut_ev 1604 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
  have ht3 : evalInt env M₀ t3 = some 1 := by
    have ht2m : EvalMod 32 env M₀ t2 S.b := EvalMod.of_evalInt ht2 hb_rng.1 (by omega)
    have hlt := evalInt_setp_s_range (c := .lt) (w := .w32) ht2m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega))
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
    simp only [Cmp.eval, show ¬ (S.b < 0) by omega, decide_false, ite_false] at hlt
    rw [t3, evalInt, SymTerm.evalVal, evalVal_of_evalInt hlt]; rfl
  have ht5 : evalInt env M₀ t5 = some (sz.NM : ℤ) := by
    have : evalInt env M₀ t5 = some ((paramInt L 0 .w32 + 64 - 1) / 64) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht9 : evalInt env M₀ t9 = some S.nb := evalInt_s32_signed_of_nonneg ht6 hnb_rng.1 (by omega)
  have ht170 : evalInt env M₀ t170 = some S.h := evalInt_s32_signed_of_nonneg ht28 hh_rng.1 (by omega)
  set mMin : ℤ := max 0 ((S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64)
  have hmMin_rng : 0 ≤ mMin ∧ mMin < 2 ^ 16 := by
    dsimp only [mMin]; omega
  have ht12 : evalInt env M₀ t12 = some mMin := by
    have : evalInt env M₀ t12 = some (max 0 ((S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - 0) / 64)) := by
      structural_eval_dag
    rw [this]; congr 1; dsimp only [mMin]; omega
  have ht42 : evalInt env M₀ t42 = some mMin := by
    have ht7 : evalInt env M₀ t7 = some 0 := by
      rw [t7, evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht6]
      simp [Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ S.nb) by omega]
    have hsel_eq : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.u, width := Width.w64 }) t7 (SymTerm.const 1)) = some 0 := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht7, evalVal_of_evalInt (evalInt_const env M₀ 1)]
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Cmp.eval, Width.bits]
    have hsel : evalInt env M₀ (SymTerm.app3 Fn3.selp
        (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.u, width := Width.w64 }) t7 (SymTerm.const 1)) t8 t6) = some S.nb :=
      evalInt_selp_false hsel_eq ht6
    have ht4 : evalInt env M₀ t4 = some (paramInt L 0 .w32) := by structural_eval_dag
    have ht10 : evalInt env M₀ t10 = some (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by structural_eval_dag
    have ht41 : evalInt env M₀ t41 = some (S.nb * 128 + paramInt L 0 .w32) := by
      rw [t41]; exact evalInt_zbin_add (evalInt_zbin_mul hsel (evalInt_const env M₀ 128)) ht4
    have hsub1 := evalInt_zbin_sub ht41 ht10
    have hsub2 := evalInt_zbin_sub hsub1 (evalInt_const env M₀ 0)
    have hdiv := evalInt_zbin_ediv hsub2 (evalInt_const env M₀ 64)
    have hmx := evalInt_zbin_max (evalInt_const env M₀ 0) hdiv
    rw [t42, hmx]; congr 1; dsimp only [mMin]; omega
  have ht35 : evalInt env M₀ t35 = some S.b := by structural_eval_dag
  have ht36 : evalInt env M₀ t36 = some S.h := by structural_eval_dag
  have ht43 : evalInt env M₀ t43 = some mMin := by structural_eval_dag
  have ht172 : evalInt env M₀ t172 = some (S.h / (sz.G : ℤ)) := by structural_eval_dag
  have ht177 : evalInt env M₀ t177 = some (S.h / (sz.G : ℤ)) := by
    have ht168 : evalInt env M₀ t168 = some 0 := by
      rw [t168, evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht28]
      simp [Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ S.h) by omega]
    have hsel_eq : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.u, width := Width.w64 }) t168 (SymTerm.const 1)) = some 0 := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht168, evalVal_of_evalInt (evalInt_const env M₀ 1)]
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Cmp.eval, Width.bits]
    have hsel : evalInt env M₀ (SymTerm.app3 Fn3.selp
        (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.u, width := Width.w64 }) t168 (SymTerm.const 1)) t169 t28) = some S.h :=
      evalInt_selp_false hsel_eq ht28
    have ht171 : evalInt env M₀ t171 = some (sz.G : ℤ) := by structural_eval_dag
    have hdiv : evalInt env M₀ (SymTerm.app2 (Fn2.zbin ZBin.ediv ZTy.int)
        (SymTerm.app3 Fn3.selp (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.u, width := Width.w64 }) t168 (SymTerm.const 1)) t169 t28)
        t171) = some (S.h / (sz.G : ℤ)) := evalInt_zbin_ediv hsel ht171
    have hq_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
    have hq_lt31 : S.h / (sz.G : ℤ) < 2 ^ 31 := by
      have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self (sz.G : ℤ) hh_rng.1
      omega
    have hmod32 : S.h / (sz.G : ℤ) % 4294967296 = S.h / (sz.G : ℤ) := Int.emod_eq_of_lt hq_nn (by omega)
    have hlt31 : ¬ ((2147483648 : ℤ) ≤ S.h / (sz.G : ℤ)) := by omega
    have hmod64 : S.h / (sz.G : ℤ) % 18446744073709551616 = S.h / (sz.G : ℤ) := Int.emod_eq_of_lt hq_nn (by omega)
    rw [t177, evalInt, SymTerm.evalVal, evalVal_of_evalInt hdiv]
    simp [Fn1.evalVal, Fn1.isData, Fn1.eval, toSigned, Width.bits, hmod32, hmod64, hlt31]
  have ht179 : evalInt env M₀ t179 = some S.nb := by structural_eval_dag
  have ht13_ev : evalInt env M₀ t13 = some (if (sz.NM : ℤ) ≤ mMin then 1 else 0) := by
    have ht5m : EvalMod 32 env M₀ t5 (sz.NM : ℤ) := EvalMod.of_evalInt ht5 (by omega) (by omega)
    have ht12m : EvalMod 32 env M₀ t12 mMin := EvalMod.of_evalInt ht12 hmMin_rng.1 (by omega)
    simpa [t13, Cmp.eval] using evalInt_setp_s_range (c := .le) (w := .w32) ht5m ht12m
      (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
      (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
  have ht14_imp : HoldsIn env M₀ t14 → mMin < (sz.NM : ℤ) := by
    intro h14
    have hnot := (holdsIn_pbin_and_elim h14).2
    have hv := evalInt_pnot_ite ht13_ev
    rw [holdsIn_ite_iff hv] at hnot; omega
  have ht164_imp : HoldsIn env M₀ t164 → mMin < (sz.NM : ℤ) := by
    intro h164
    have hnot := (holdsIn_pbin_and_elim h164).2
    have hsel : evalInt env M₀ (SymTerm.app3 Fn3.selp t13 (SymTerm.const 1) (SymTerm.const 0)) =
        some (if (sz.NM : ℤ) ≤ mMin then 1 else 0) := by
      split_ifs with hle
      · rw [if_pos hle] at ht13_ev; exact evalInt_selp_true ht13_ev (evalInt_const env M₀ 1)
      · rw [if_neg hle] at ht13_ev; exact evalInt_selp_false ht13_ev (evalInt_const env M₀ 0)
    have hv := evalInt_pnot_ite hsel
    rw [holdsIn_ite_iff hv] at hnot; omega
  exact {
    mMin, hmMin_eq := rfl, hmMin_rng
    ht0, ht1, ht2, ht3, ht5, ht6, ht9, ht12, ht28, ht35, ht36, ht42, ht43, ht170, ht172, ht177, ht179
    ht14_imp, ht164_imp
  }

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts cl hcl
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have hshape : ∀ cl' ∈ summary.cutLines,
      (cl'.width = .w32 ∧ cl'.call = t381 ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t383] ∧ cl'.rawHolds = [t384]) ∨
      (cl'.width = .w32 ∧ cl'.call = t385 ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t386] ∧ cl'.rawHolds = [t387]) ∨
      (cl'.width = .w32 ∧ cl'.call = t6   ∧ cl'.runs = t388 ∧ cl'.rawVals = [t389] ∧ cl'.rawHolds = [t395]) ∨
      (cl'.width = .w32 ∧ cl'.call = t396 ∧ cl'.runs = t388 ∧ cl'.rawVals = [t397] ∧ cl'.rawHolds = [t398]) ∨
      (cl'.width = .w32 ∧ cl'.call = t6   ∧ cl'.runs = t399 ∧ cl'.rawVals = [t400] ∧ cl'.rawHolds = [t402]) ∨
      (cl'.width = .w32 ∧ cl'.call = t396 ∧ cl'.runs = t399 ∧ cl'.rawVals = [t403] ∧ cl'.rawHolds = [t404]) ∨
      (cl'.width = .w32 ∧ cl'.call = t405 ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t406] ∧ cl'.rawHolds = [t407]) ∨
      (cl'.width = .w32 ∧ cl'.call = t2   ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t408] ∧ cl'.rawHolds = [t413]) ∨
      (cl'.width = .w32 ∧ cl'.call = t28  ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t414] ∧ cl'.rawHolds = [t417]) ∨
      (cl'.width = .w32 ∧ cl'.call = t5   ∧ cl'.runs = t3   ∧ cl'.rawVals = [t420] ∧ cl'.rawHolds = [t422]) ∨
      (cl'.width = .w32 ∧ cl'.call = t12  ∧ cl'.runs = t3   ∧ cl'.rawVals = [t426] ∧ cl'.rawHolds = [t427]) ∨
      (cl'.width = .w32 ∧ cl'.call = t172 ∧ cl'.runs = t164 ∧ cl'.rawVals = [t428] ∧ cl'.rawHolds = [t430]) := by
    dsimp only [summary]
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      eq_self_iff_true, true_and, and_true, true_or, or_true, and_self, implies_true]
  rcases cl with ⟨site, width, call, runs, rawVals, rawHolds⟩
  have hsh := hshape _ hcl
  dsimp only at hsh
  intro cid t hgrid hruns
  set env := cutThreadEnv cuts L cid t
  have S := extract_lpt_sched C hL hgrid hcuts
  have E := eval_lpt_core (t := t) C S none 0 none 0
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv]
  have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
  have hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_16, C.hp16_eq]
  have hp972 : evalInt env M₀ (.var (.param 972 .w32)) = some 0 := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_972, C.hp972_eq]
  have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
  have hp1168 : evalInt env M₀ (.var (.param 1168 .w32)) = some (sz.G : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1168, C.hp1168_eq]
  have hp1172 : evalInt env M₀ (.var (.param 1172 .w32)) = some (paramInt L 1172 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1172]
  have hp1176 : evalInt env M₀ (.var (.param 1176 .w32)) = some (paramInt L 1176 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1176]
  have hp1268 : evalInt env M₀ (.var (.param 1268 .w32)) = some (sz.NN : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1268, C.hp1268_eq]
  have hp1280 : evalInt env M₀ (.var (.param 1280 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1280, C.hp1280_eq]
  have hp1284 : evalInt env M₀ (.var (.param 1284 .w32)) = some (paramInt L 1284 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1284]
  have hp1288 : evalInt env M₀ (.var (.param 1288 .w32)) = some (paramInt L 1288 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1288]
  have hp1292 : evalInt env M₀ (.var (.param 1292 .w32)) = some (paramInt L 1292 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1292]
  have hp1296 : evalInt env M₀ (.var (.param 1296 .w32)) = some (paramInt L 1296 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1296]
  have hp1300 : evalInt env M₀ (.var (.param 1300 .w32)) = some (paramInt L 1300 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1300]
  have hp1304 : evalInt env M₀ (.var (.param 1304 .w32)) = some (paramInt L 1304 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1304]
  have hp1308 : evalInt env M₀ (.var (.param 1308 .w32)) = some (paramInt L 1308 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1308]
  have hp1312 : evalInt env M₀ (.var (.param 1312 .w32)) = some (paramInt L 1312 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1312]
  have hp1316 : evalInt env M₀ (.var (.param 1316 .w32)) = some (paramInt L 1316 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1316]
  have hp1320 : evalInt env M₀ (.var (.param 1320 .w32)) = some (paramInt L 1320 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1320]
  have hp1324 : evalInt env M₀ (.var (.param 1324 .w32)) = some (paramInt L 1324 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1324]
  have hp1328 : evalInt env M₀ (.var (.param 1328 .w32)) = some (paramInt L 1328 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1328]
  have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos; have hG_pos := S.hG_pos; have hNN_pos := S.hNN_pos
  have hH_pos : 0 < ((sz.Hk * sz.G : ℕ) : ℤ) := by
    have : 0 < sz.Hk * sz.G := Nat.mul_pos hHk_pos hG_pos; exact_mod_cast this
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31; have hG_lt31 := C.hG_lt31; have hHB_lt31 := S.hHB_lt31
  have hL2m_pos := C.hp1292_pos; have hL2m_lt31 := C.hp1292_lt31
  have hL2M_pos : 0 < paramInt L 1304 .w32 := by rw [C.hp1304_eq]; nlinarith
  have hL2M_lt31 := C.hp1304_lt31
  have hq_nn : 0 ≤ paramInt L 1328 .w32 := by rw [C.hp1328_eq]; exact Int.ediv_nonneg (by nlinarith) (by omega)
  have hq_lt31 : paramInt L 1328 .w32 < 2 ^ 31 := by
    rw [C.hp1328_eq]
    have : (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) / paramInt L 1292 .w32 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) :=
      Int.ediv_le_self _ (by nlinarith)
    omega
  have hp1316_pos : 1 ≤ paramInt L 1316 .w32 := by
    rw [C.hp1316_eq]; split_ifs with h0
    · omega
    · have := Int.emod_nonneg (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) (by omega : paramInt L 1292 .w32 ≠ 0)
      omega
  have hp1316_lt31 : paramInt L 1316 .w32 < 2 ^ 31 := by
    rw [C.hp1316_eq]; split_ifs
    · omega
    · have := Int.emod_lt_of_pos (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) (by omega : 0 < paramInt L 1292 .w32)
      omega
  have hcx_lt31 := S.hcx_lt31
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hsk_pos := C.hseqk_pos; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hNN_lt31 : (sz.NN : ℤ) < 2 ^ 31 := by omega
  have hsec_rng := S.hsec_rng; have hrem_rng := S.hrem_rng; have hd_rng := S.hd_rng
  have hnb_rng := S.hnb_rng; have hbh_rng := S.hbh_rng; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
  have ht380 : evalInt env M₀ t380 = some (paramInt L 1304 .w32) := by structural_eval_dag
  have ht381 : evalInt env M₀ t381 = some S.sec := by rw [S.hsec_eq]; structural_eval_dag
  have ht385 : evalInt env M₀ t385 = some S.rem := by rw [S.hrem_eq]; structural_eval_dag
  have ht391 : evalInt env M₀ t391 = some (sz.NN : ℤ) := by structural_eval_dag
  have ht392 : evalInt env M₀ t392 = some (paramInt L 1292 .w32) := by structural_eval_dag
  have ht393 : evalInt env M₀ t393 = some S.d := by
    have hq_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1328 .w32))) =
        some (paramInt L 1328 .w32) := by structural_eval_dag
    have hr_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1316 .w32))) =
        some (paramInt L 1316 .w32) := by structural_eval_dag
    have hcmp := evalInt_zcmp (c := .lt) ht381 hq_ev
    simp only [Cmp.eval, decide_eq_true_eq] at hcmp
    rw [S.hd_eq]; dsimp only [t393]
    split_ifs with hlt
    · rw [if_pos hlt] at hcmp; exact evalInt_selp_true hcmp ht392
    · rw [if_neg hlt] at hcmp; exact evalInt_selp_false hcmp hr_ev
  have ht394 : evalInt env M₀ t394 = some S.nb := by rw [S.hnb_eq]; structural_eval_dag
  have ht396 : evalInt env M₀ t396 = some (S.nb * S.d) := by structural_eval_dag
  have ht405 : evalInt env M₀ t405 = some S.bh := by rw [S.hbh_eq]; structural_eval_dag
  have ht410 : evalInt env M₀ t410 = some (sz.B : ℤ) := by structural_eval_dag
  have ht411 : evalInt env M₀ t411 = some ((sz.Hk * sz.G : ℕ) : ℤ) := by structural_eval_dag
  have ht412 : evalInt env M₀ t412 = some S.b := by rw [S.hb_eq]; structural_eval_dag
  have ht416 : evalInt env M₀ t416 = some S.h := by rw [S.hh_eq]; structural_eval_dag
  have ht388_ev : evalInt env M₀ t388 = some (if S.sec < paramInt L 1328 .w32 then 1 else 0) := by
    have hsec_m : EvalMod 32 env M₀ t381 S.sec := EvalMod.of_evalInt ht381 hsec_rng.1 (by omega)
    have hq_m : EvalMod 32 env M₀ (.var (.param 1328 .w32)) (paramInt L 1328 .w32) :=
      EvalMod.of_evalInt hp1328 hq_nn (by omega)
    simpa [t388, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hsec_m hq_m
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have ht414_ev : evalInt env M₀ t414 = some S.h := by
    have ht2_ev := E.ht2
    have hmul : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 })
        (.var (.param 1280 .w32)) t2) (((sz.Hk * sz.G : ℕ) : ℤ) * S.b) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1280 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht2_ev hb_rng.1 (by omega)))
    have hsub := EvalMod.sub (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht405 hbh_rng.1 (by omega)) hmul
    unfold EvalMod at hsub; simp only [Width.bits] at hsub
    rw [t414, hsub]; congr 1
    have hbh_dec : S.bh - ((sz.Hk * sz.G : ℕ) : ℤ) * S.b = S.h := by
      rw [S.hb_eq, S.hh_eq]
      have := Int.mul_ediv_add_emod S.bh ((sz.Hk * sz.G : ℕ) : ℤ)
      linarith
    rw [hbh_dec]; exact Int.emod_eq_of_lt hh_rng.1 (by omega)
  rcases hsh with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · -- S0: t381 = cid.x / L2M
    have ht383 : evalInt env M₀ t383 = some S.sec := by
      rw [S.hsec_eq]
      exact evalInt_fastDivmod_quot hp1304 hp1308 hp1312 hcx_ev hL2M_pos hL2M_lt31
        C.hp1308_rng.1 C.hp1308_rng.2 C.hp1312_nn C.hfd_l2M_s (Int.natCast_nonneg _) hcx_lt31 C.hfd_l2M
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.sec, ht383, hsec_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht383 hsec_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t384, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht381)).mpr rfl
  · -- S1: t385 = cid.x % L2M
    have ht386 : evalInt env M₀ t386 = some S.rem := by
      have hmul : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 })
          (.var (.param 1304 .w32)) t381) (paramInt L 1304 .w32 * S.sec) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1304 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht381 hsec_rng.1 (by omega)))
      have hsub := EvalMod.sub (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) hcx_ev (Int.natCast_nonneg _) (by omega)) hmul
      unfold EvalMod at hsub; simp only [Width.bits] at hsub
      rw [t386, hsub]; congr 1
      have hdec : (cid.x : ℤ) - paramInt L 1304 .w32 * S.sec = S.rem := by
        rw [S.hsec_eq, S.hrem_eq]
        have := Int.mul_ediv_add_emod (cid.x : ℤ) (paramInt L 1304 .w32); linarith
      rw [hdec]; exact Int.emod_eq_of_lt hrem_rng.1 (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.rem, ht386, hrem_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht386 hrem_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t387, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht385)).mpr rfl
  · -- S2: t6 = nb (sec < q)
    have hlt : S.sec < paramInt L 1328 .w32 := (holdsIn_ite_iff ht388_ev).mp hruns
    have hd_l2m : S.d = paramInt L 1292 .w32 := by rw [S.hd_eq, if_pos hlt]
    have ht389 : evalInt env M₀ t389 = some S.nb := by
      rw [S.hnb_eq, hd_l2m]
      exact evalInt_fastDivmod_quot hp1292 hp1296 hp1300 ht385 (by omega) hL2m_lt31
        C.hp1296_rng.1 C.hp1296_rng.2 C.hp1300_nn C.hfd_l2m_s hrem_rng.1 (by omega) C.hfd_l2m
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nb, ht389, hnb_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t390 = some S.nb := evalInt_s32_signed_of_nonneg ht389 hnb_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t390) = some 1 := by
        simpa [Cmp.eval, hnb_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t390 t391) = some 1 := by
        simpa [Cmp.eval, hnb_rng.2] using evalInt_zcmp (c := .lt) hs ht391
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t390 t394) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht394
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S3: t396 = nb * d (sec < q)
    have hlt : S.sec < paramInt L 1328 .w32 := (holdsIn_ite_iff ht388_ev).mp hruns
    have hd_l2m : S.d = paramInt L 1292 .w32 := by rw [S.hd_eq, if_pos hlt]
    have hprod_nn : 0 ≤ S.nb * S.d := mul_nonneg hnb_rng.1 (by omega)
    have hprod_le : S.nb * S.d ≤ S.rem := by
      have h1 : S.d * (S.rem / S.d) + S.rem % S.d = S.rem := Int.mul_ediv_add_emod S.rem S.d
      have h2 : 0 ≤ S.rem % S.d := Int.emod_nonneg S.rem (by omega)
      rw [S.hnb_eq]; nlinarith
    have ht397 : evalInt env M₀ t397 = some (S.nb * S.d) := by
      have hmul : EvalMod 32 env M₀ t397 (paramInt L 1292 .w32 * S.nb) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1292 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) E.ht6 hnb_rng.1 (by omega)))
      unfold EvalMod at hmul
      rw [hmul]; congr 1
      rw [show paramInt L 1292 .w32 * S.nb = S.nb * S.d by rw [hd_l2m]; ring]
      exact Int.emod_eq_of_lt hprod_nn (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nb * S.d, ht397, hprod_nn, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht397 hprod_nn (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t398, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht396)).mpr rfl
  · -- S4: t6 = nb (¬ sec < q)
    have hnot : ¬ (S.sec < paramInt L 1328 .w32) := (holdsIn_ite_iff (evalInt_pnot_ite ht388_ev)).mp hruns
    have hd_l2r : S.d = paramInt L 1316 .w32 := by rw [S.hd_eq, if_neg hnot]
    have ht400 : evalInt env M₀ t400 = some S.nb := by
      rw [S.hnb_eq, hd_l2r]
      exact evalInt_fastDivmod_quot hp1316 hp1320 hp1324 ht385 (by omega) hp1316_lt31
        C.hp1320_rng.1 C.hp1320_rng.2 C.hp1324_nn C.hfd_l2r_s hrem_rng.1 (by omega) C.hfd_l2r
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nb, ht400, hnb_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t401 = some S.nb := evalInt_s32_signed_of_nonneg ht400 hnb_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t401) = some 1 := by
        simpa [Cmp.eval, hnb_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t401 t391) = some 1 := by
        simpa [Cmp.eval, hnb_rng.2] using evalInt_zcmp (c := .lt) hs ht391
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t401 t394) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht394
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S5: t396 = nb * d (¬ sec < q)
    have hnot : ¬ (S.sec < paramInt L 1328 .w32) := (holdsIn_ite_iff (evalInt_pnot_ite ht388_ev)).mp hruns
    have hd_l2r : S.d = paramInt L 1316 .w32 := by rw [S.hd_eq, if_neg hnot]
    have hprod_nn : 0 ≤ S.nb * S.d := mul_nonneg hnb_rng.1 (by omega)
    have hprod_le : S.nb * S.d ≤ S.rem := by
      have h1 : S.d * (S.rem / S.d) + S.rem % S.d = S.rem := Int.mul_ediv_add_emod S.rem S.d
      have h2 : 0 ≤ S.rem % S.d := Int.emod_nonneg S.rem (by omega)
      rw [S.hnb_eq]; nlinarith
    have ht403 : evalInt env M₀ t403 = some (S.nb * S.d) := by
      have hmul : EvalMod 32 env M₀ t403 (paramInt L 1316 .w32 * S.nb) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1316 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) E.ht6 hnb_rng.1 (by omega)))
      unfold EvalMod at hmul
      rw [hmul]; congr 1
      rw [show paramInt L 1316 .w32 * S.nb = S.nb * S.d by rw [hd_l2r]; ring]
      exact Int.emod_eq_of_lt hprod_nn (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nb * S.d, ht403, hprod_nn, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht403 hprod_nn (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t404, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht396)).mpr rfl
  · -- S6: t405 = bh = sec * L2m + rem % d
    have hrm_eq : S.rem - S.nb * S.d = S.rem % S.d := by
      rw [S.hnb_eq]; have := Int.mul_ediv_add_emod S.rem S.d; linarith
    have hsub_ev : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t385 t396) =
        some (S.rem % S.d) := by
      have hsub := EvalMod.sub (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) ht385 hrem_rng.1 (by omega))
        (EvalMod.of_evalInt (w := 32) ht396 (mul_nonneg hnb_rng.1 (by omega)) (by
          have h1 : S.d * (S.rem / S.d) + S.rem % S.d = S.rem := Int.mul_ediv_add_emod S.rem S.d
          have h2 : 0 ≤ S.rem % S.d := Int.emod_nonneg S.rem (by omega)
          rw [S.hnb_eq]; nlinarith))
      unfold EvalMod at hsub; simp only [Width.bits] at hsub
      rw [hsub]; congr 1; rw [hrm_eq]
      exact Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega)) (by
        have := Int.emod_lt_of_pos S.rem (by omega : 0 < S.d); omega)
    have ht406 : evalInt env M₀ t406 = some S.bh := by
      have hmad := EvalCong.madLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1292 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht381 hsec_rng.1 (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hsub_ev (Int.emod_nonneg _ (by omega)) (by
          have := Int.emod_lt_of_pos S.rem (by omega : 0 < S.d); omega)))
      unfold EvalMod at hmad; simp only [Width.bits] at hmad
      rw [t406, hmad]; congr 1
      rw [show paramInt L 1292 .w32 * S.sec + S.rem % S.d = S.bh by rw [S.hbh_eq]; ring]
      exact Int.emod_eq_of_lt hbh_rng.1 (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.bh, ht406, hbh_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht406 hbh_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t407, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht405)).mpr rfl
  · -- S7: t2 = b = bh / H
    have ht408 : evalInt env M₀ t408 = some S.b := by
      rw [S.hb_eq]
      exact evalInt_fastDivmod_quot hp1280 hp1284 hp1288 ht405 hH_pos hH_lt31
        C.hp1284_rng.1 C.hp1284_rng.2 C.hp1288_nn C.hfd_head_s hbh_rng.1 (by omega) C.hfd_head
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.b, ht408, hb_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t409 = some S.b := evalInt_s32_signed_of_nonneg ht408 hb_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t409) = some 1 := by
        simpa [Cmp.eval, hb_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t409 t410) = some 1 := by
        simpa [Cmp.eval, hb_rng.2] using evalInt_zcmp (c := .lt) hs ht410
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t409 t412) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht412
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S8: t28 = h = bh % H
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.h, ht414_ev, hh_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t415 = some S.h := evalInt_s32_signed_of_nonneg ht414_ev hh_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t415) = some 1 := by
        simpa [Cmp.eval, hh_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t415 t411) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hh_rng.2] using evalInt_zcmp (c := .lt) hs ht411
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t415 t416) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht416
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S9: t5 = NM = (seqlen_q + 63) / 64
    have ht418m : EvalMod 32 env M₀ t418 (paramInt L 0 .w32 + 63) :=
      EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) hp0 (by omega) (by omega))
        (EvalMod.const 32 env M₀ (z := 63) (by omega) (by omega))
    have ht420 : evalInt env M₀ t420 = some (sz.NM : ℤ) := by
      rw [hNM]; exact evalInt_sdiv64_nonneg ht418m (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨(sz.NM : ℤ), ht420, Int.natCast_nonneg _, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t421 = some (sz.NM : ℤ) :=
        evalInt_s32_signed_of_nonneg ht420 (Int.natCast_nonneg _) (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t421) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t421 t5) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs E.ht5
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · -- S10: t12 = mMin = max 0 ((nb * 128 + seqlen_q - seqlen_k) / 64)
    have hmMin_lt := E.hmMin_rng.2
    have ht294m : EvalMod 32 env M₀ t294 (S.nb * 128) := by
      have ht6' := E.ht6
      have h294 : evalInt env M₀ t294 = some (S.nb * 128) := by structural_eval_dag
      exact EvalMod.of_evalInt (w := 32) h294 (by omega) (by omega)
    have ht424m : EvalMod 32 env M₀ t424 (S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) := by
      have h1 := EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) hp0 (by omega) (by omega)) ht294m
      have h2 := EvalMod.sub (t := { basic := .s, width := .w32 }) h1
        (EvalMod.of_evalInt (w := 32) hp16 (by omega) (by omega))
      have h3 := EvalMod.sub (t := { basic := .s, width := .w32 }) h2
        (EvalMod.of_evalInt (w := 32) hp972 (by omega) (by omega))
      simpa [t424, t423, Width.bits, show paramInt L 0 .w32 + S.nb * 128 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - 0 =
        S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) by ring] using h3
    have ht426 : evalInt env M₀ t426 = some E.mMin := by
      rw [E.hmMin_eq]
      exact evalInt_sdiv64_max0 ht424m (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨E.mMin, ht426, E.hmMin_rng.1, by simp only [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht426 E.hmMin_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t427, Cmp.eval] using evalInt_zcmp (c := .eq) hs E.ht12)).mpr rfl
  · -- S11: t172 = h / G
    have hq_nn' : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
    have hq_lt31' : S.h / (sz.G : ℤ) < 2 ^ 31 := by
      have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self (sz.G : ℤ) hh_rng.1; omega
    have ht428 : evalInt env M₀ t428 = some (S.h / (sz.G : ℤ)) :=
      evalInt_fastDivmod_quot hp1168 hp1172 hp1176 ht414_ev (by omega) hG_lt31
        C.hp1172_rng.1 C.hp1172_rng.2 C.hp1176_nn C.hfd_ep_s hh_rng.1 (by omega) C.hfd_ep
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.h / (sz.G : ℤ), ht428, hq_nn', by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t429 = some (S.h / (sz.G : ℤ)) :=
        evalInt_s32_signed_of_nonneg ht428 hq_nn' hq_lt31'
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t429) = some 1 := by
        simpa [Cmp.eval, hq_nn'] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t429 t172) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs E.ht172
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl

theorem dq_accum_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz) (b : Fin sz.B) (h : Fin (sz.Hk * sz.G)) (i : Fin (sz.seqlen_q b)) (d : Fin sz.D) :
    eval binding params L M₀
      (Layout.Expr.var "mainloop.mdQaccum" +
        (↑↑h * (Layout.Expr.var "mainloop.stride_dQaccum")[1] +
          ↑↑b * (Layout.Expr.var "mainloop.stride_dQaccum")[2] +
          ↑↑i / Layout.Expr.var "kBlockM" *
            (Layout.Expr.var "kBlockM" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2]) +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") % ↑64 / ↑16 * ↑128 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") % ↑8 * ↑16 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d %
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
              ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")) % ↑8 / ↑2 * ↑4 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") % ↑16 / ↑8 * ↑2 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d %
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
              ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")) % ↑2 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d %
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
              ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")) / ↑8 * ↑512 +
          ((Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") / ↑64 +
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] (Layout.Expr.var "kBlockM") / ↑64 *
              ((Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d /
                (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
                  (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
                  ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                    (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                      Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")))) *
            (Layout.Expr.var "kBlockM" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
              Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups"))) =
      some (.pointer
        (paramInt L 64 .w64 +
          ((h.val : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
            (b.val : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
            ((i.val : ℤ) / 64) * 8192 +
            ((i.val : ℤ) % 64 % 64 / 16 * 128 + (i.val : ℤ) % 64 % 8 * 16 +
              (d.val : ℤ) % 64 % 8 / 2 * 4 + (i.val : ℤ) % 64 % 16 / 8 * 2 +
              (d.val : ℤ) % 64 % 2 + (d.val : ℤ) % 64 / 8 * 512 +
              ((i.val : ℤ) % 64 / 64 + 1 * ((d.val : ℤ) / 64)) * 4096)) * 4)
        (.float .fp32)) := by
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq, Spec.Layout.Expr.mod_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes,
    Spec.Lowering.load_bind_decode_int, Spec.Lowering.load_bind_decode_pointer,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul,
    Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.map_some, Option.some.injEq, C.hint_64, C.hint_88, C.hint_96,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceLT, Int.reduceToNat,
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 64),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 128),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 8192),
    show ((64 : ℤ) = 0) = False from by decide, show ((16 : ℤ) = 0) = False from by decide,
    show ((8 : ℤ) = 0) = False from by decide, show ((2 : ℤ) = 0) = False from by decide,
    show ((1 : ℤ) = 0) = False from by decide, show ((128 : ℤ) = 0) = False from by decide,
    not_false_eq_true, not_true_eq_false, ne_eq, decide_eq_true_eq, ite_true, ite_false]
  simp only [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (i.val : ℤ) % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (i.val : ℤ) % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (i.val : ℤ) % 64 % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (i.val : ℤ) % 64 % 16),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 64 % 8),
    Int.reduceDiv, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  ring

theorem dq_accum_buffer_dims {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    bufferDims binding params L "mainloop.mdQaccum" =
      some [((sz.NM : ℤ) * 64 * 128, 1),
            (((sz.Hk * sz.G : ℕ) : ℤ), signedBits .w64 (paramInt L 88 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 96 .w64))] := by
  obtain ⟨r72, hr72, hs72⟩ := Option.map_eq_some_iff.mp C.hshQacc.1
  obtain ⟨r76, hr76, hs76⟩ := Option.map_eq_some_iff.mp C.hshQacc.2.1
  obtain ⟨r80, hr80, hs80⟩ := Option.map_eq_some_iff.mp C.hshQacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("mainloop.mdQaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr72, hr76, hr80, hs72, hs76, hs80, C.hint_88, C.hint_96,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

def bwdLayout (sz : Sizes) :
    Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz) :=
  ((FlashAttnBwdSm90_spec sz.B sz.Hk sz.G sz.D sz.Dv sz.NM sz.NN sz.seqlen_q sz.seqlen_k).Layout).get (by rfl)

def dqAccumView (sz : Sizes) :
    TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)) :=
  (bwdLayout (𝕜 := 𝕜) sz).outputs.head (by dsimp [bwdLayout, FlashAttnBwdSm90_spec]; exact List.cons_ne_nil _ _)

theorem dq_accum_srcVar {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    srcVar binding params L "mainloop.mdQaccum" = some (.pointer (paramInt L 64 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, C.hint_64, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dqAccumView_hasBuffer {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    (dqAccumView (𝕜 := 𝕜) sz).hasBuffer binding params L = true := by
  have hdims := dq_accum_buffer_dims C
  dsimp only [dqAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.head]
  simp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer,
    String.reduceAppend, reduceBindingIsSome, hdims, Option.isSome_some, Bool.and_self]

theorem dqAccumView_buffer_eq {sz : Sizes} :
    (dqAccumView (𝕜 := 𝕜) sz).buffer = some "mainloop.mdQaccum" := rfl

theorem dqAccumView_cellAt_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz)
    {e : (dqAccumView (𝕜 := 𝕜) sz).shape.Index} {q : ℤ} {wo : Width}
    (hcell : (dqAccumView (𝕜 := 𝕜) sz).CellAt params binding L M₀ e q wo) :
    ∃ (eb : Fin sz.B) (eh : Fin (sz.Hk * sz.G)) (ei : Fin (sz.seqlen_q eb)) (ed : Fin sz.D),
      wo = .w32 ∧
      q = paramInt L 64 .w64 +
        ((eh.val : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
         (eb.val : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
         (ei.val : ℤ) / 64 * 8192 +
         (ei.val : ℤ) % 64 % 64 / 16 * 128 +
         (ei.val : ℤ) % 64 % 8 * 16 +
         (ed.val : ℤ) % 64 % 8 / 2 * 4 +
         (ei.val : ℤ) % 64 % 16 / 8 * 2 +
         (ed.val : ℤ) % 64 % 2 +
         (ed.val : ℤ) % 64 / 8 * 512 +
         ((ei.val : ℤ) % 64 / 64 + 1 * ((ed.val : ℤ) / 64)) * 4096) * 4 := by
  unfold dqAccumView bwdLayout at e hcell
  dsimp only [FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.head,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape] at e hcell
  rcases hcell with ⟨fl', hfl', target', hev', hwt'⟩
  rcases Option.some.inj hfl' with rfl
  rcases e with ⟨eb, eh, ei, ed, ⟨⟩⟩
  dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq] at hev'
  have h_ev := dq_accum_eval C eb eh ei ed
  simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev hev'
  rw [h_ev, Option.some.injEq] at hev'
  injection hev' with hq_eq htar_eq; subst htar_eq
  simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Option.some.injEq] at hwt'
  exact ⟨eb, eh, ei, ed, hwt'.symm, by rw [← hq_eq]; ring⟩

theorem bwd_layout_outputs_0_eq {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    layout.outputs[0]? = some (dqAccumView (𝕜 := 𝕜) sz) := by
  dsimp only [MemSpec.of, memSpec] at hlay
  rcases Option.some.inj hlay with rfl
  rfl

theorem bwd_other_outputs_ne_dqaccum {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k' : ℕ} (hk0 : k' ≠ 0)
    {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))}
    (ho' : layout.outputs[k']? = some o) :
    o.buffer ≠ some "mainloop.mdQaccum" := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  dsimp only [Spec.Layout.outputs, GetElem?.getElem?] at ho'
  rcases k' with _ | _ | _ | _ | _ | _ | _ | _ | k'
  · exact absurd rfl hk0
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_nil] at ho'; cases ho'

theorem dk_accum_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz) (b : Fin sz.B) (g : Fin sz.Hk) (j : Fin (sz.seqlen_k b)) (d : Fin sz.D) :
    eval binding params L M₀
      (Layout.Expr.var "epilogue.mdKaccum" +
        (↑↑g * (Layout.Expr.var "epilogue.stride_dKaccum")[1] +
          ↑↑b * (Layout.Expr.var "epilogue.stride_dKaccum")[2] +
          ↑↑j / Layout.Expr.var "kBlockN" *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2]) +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑64 / ↑16 * ↑128 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑8 * ↑16 +
          ↑↑d % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑8 / ↑2 * ↑4 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑16 / ↑8 * ↑2 +
          ↑↑d % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑2 +
          ↑↑d % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) / ↑8 * ↑512 +
          (↑↑j % Layout.Expr.var "kBlockN" / ↑64 +
            Layout.Expr.var "kBlockN" / ↑64 *
              (↑↑d / ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")))) *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
              Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups"))) =
      some (.pointer
        (paramInt L 1088 .w64 +
          ((g.val : ℤ) * signedBits .w64 (paramInt L 1112 .w64) +
            (b.val : ℤ) * signedBits .w64 (paramInt L 1120 .w64) +
            ((j.val : ℤ) / 128) * 16384 +
            ((j.val : ℤ) % 128 % 64 / 16 * 128 + (j.val : ℤ) % 128 % 8 * 16 +
              (d.val : ℤ) % 128 % 8 / 2 * 4 + (j.val : ℤ) % 128 % 16 / 8 * 2 +
              (d.val : ℤ) % 128 % 2 + (d.val : ℤ) % 128 / 8 * 512 +
              ((j.val : ℤ) % 128 / 64 + 2 * ((d.val : ℤ) / 128)) * 8192)) * 4)
        (.float .fp32)) := by
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq, Spec.Layout.Expr.mod_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes,
    Spec.Lowering.load_bind_decode_int, Spec.Lowering.load_bind_decode_pointer,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul,
    Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.map_some, Option.some.injEq, C.hint_1088, C.hint_1112, C.hint_1120,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceLT, Int.reduceToNat,
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 128),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 16384),
    show ((128 : ℤ) = 0) = False from by decide, show ((64 : ℤ) = 0) = False from by decide,
    show ((16 : ℤ) = 0) = False from by decide, show ((8 : ℤ) = 0) = False from by decide,
    show ((2 : ℤ) = 0) = False from by decide, show ((1 : ℤ) = 0) = False from by decide,
    not_false_eq_true, ne_eq, decide_eq_true_eq, ite_true, ite_false]
  simp only [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 16),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 128 % 8),
    Int.reduceDiv, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  ring

theorem dv_accum_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz) (b : Fin sz.B) (g : Fin sz.Hk) (j : Fin (sz.seqlen_k b)) (e : Fin sz.Dv) :
    eval binding params L M₀
      (Layout.Expr.var "epilogue.mdVaccum" +
        (↑↑g * (Layout.Expr.var "epilogue.stride_dVaccum")[1] +
          ↑↑b * (Layout.Expr.var "epilogue.stride_dVaccum")[2] +
          ↑↑j / Layout.Expr.var "kBlockN" *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2]) +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑64 / ↑16 * ↑128 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑8 * ↑16 +
          ↑↑e % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑8 / ↑2 * ↑4 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑16 / ↑8 * ↑2 +
          ↑↑e % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑2 +
          ↑↑e % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) / ↑8 * ↑512 +
          (↑↑j % Layout.Expr.var "kBlockN" / ↑64 +
            Layout.Expr.var "kBlockN" / ↑64 *
              (↑↑e / ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")))) *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
              Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups"))) =
      some (.pointer
        (paramInt L 1128 .w64 +
          ((g.val : ℤ) * signedBits .w64 (paramInt L 1152 .w64) +
            (b.val : ℤ) * signedBits .w64 (paramInt L 1160 .w64) +
            ((j.val : ℤ) / 128) * 16384 +
            ((j.val : ℤ) % 128 % 64 / 16 * 128 + (j.val : ℤ) % 128 % 8 * 16 +
              (e.val : ℤ) % 128 % 8 / 2 * 4 + (j.val : ℤ) % 128 % 16 / 8 * 2 +
              (e.val : ℤ) % 128 % 2 + (e.val : ℤ) % 128 / 8 * 512 +
              ((j.val : ℤ) % 128 / 64 + 2 * ((e.val : ℤ) / 128)) * 8192)) * 4)
        (.float .fp32)) := by
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq, Spec.Layout.Expr.mod_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes,
    Spec.Lowering.load_bind_decode_int, Spec.Lowering.load_bind_decode_pointer,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul,
    Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.map_some, Option.some.injEq, C.hint_1128, C.hint_1152, C.hint_1160,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceLT, Int.reduceToNat,
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 128),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 16384),
    show ((128 : ℤ) = 0) = False from by decide, show ((64 : ℤ) = 0) = False from by decide,
    show ((16 : ℤ) = 0) = False from by decide, show ((8 : ℤ) = 0) = False from by decide,
    show ((2 : ℤ) = 0) = False from by decide, show ((1 : ℤ) = 0) = False from by decide,
    not_false_eq_true, ne_eq, decide_eq_true_eq, ite_true, ite_false]
  simp only [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 16),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (e.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (e.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (e.val : ℤ) % 128 % 8),
    Int.reduceDiv, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  ring

theorem dk_accum_buffer_dims {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    bufferDims binding params L "epilogue.mdKaccum" =
      some [((sz.NN : ℤ) * 128 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1112 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1120 .w64))] := by
  obtain ⟨r0, hr0, hs0⟩ := Option.map_eq_some_iff.mp C.hshKacc.1
  obtain ⟨r1, hr1, hs1⟩ := Option.map_eq_some_iff.mp C.hshKacc.2.1
  obtain ⟨r2, hr2, hs2⟩ := Option.map_eq_some_iff.mp C.hshKacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("epilogue.mdKaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr0, hr1, hr2, hs0, hs1, hs2, C.hint_1112, C.hint_1120,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dv_accum_buffer_dims {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    bufferDims binding params L "epilogue.mdVaccum" =
      some [((sz.NN : ℤ) * 128 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1152 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1160 .w64))] := by
  obtain ⟨r0, hr0, hs0⟩ := Option.map_eq_some_iff.mp C.hshVacc.1
  obtain ⟨r1, hr1, hs1⟩ := Option.map_eq_some_iff.mp C.hshVacc.2.1
  obtain ⟨r2, hr2, hs2⟩ := Option.map_eq_some_iff.mp C.hshVacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("epilogue.mdVaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr0, hr1, hr2, hs0, hs1, hs2, C.hint_1152, C.hint_1160,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

def dkAccumView (sz : Sizes) :
    TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)) :=
  (bwdLayout (𝕜 := 𝕜) sz).outputs.tail.head (by dsimp [bwdLayout, FlashAttnBwdSm90_spec]; exact List.cons_ne_nil _ _)

def dvAccumView (sz : Sizes) :
    TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)) :=
  (bwdLayout (𝕜 := 𝕜) sz).outputs.tail.tail.head (by dsimp [bwdLayout, FlashAttnBwdSm90_spec]; exact List.cons_ne_nil _ _)

theorem dk_accum_srcVar {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    srcVar binding params L "epilogue.mdKaccum" = some (.pointer (paramInt L 1088 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, C.hint_1088, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dv_accum_srcVar {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    srcVar binding params L "epilogue.mdVaccum" = some (.pointer (paramInt L 1128 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, C.hint_1128, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dkAccumView_hasBuffer {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    (dkAccumView (𝕜 := 𝕜) sz).hasBuffer binding params L = true := by
  have hdims := dk_accum_buffer_dims C
  dsimp only [dkAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head]
  simp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer,
    String.reduceAppend, reduceBindingIsSome, hdims, Option.isSome_some, Bool.and_self]

theorem dvAccumView_hasBuffer {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    (dvAccumView (𝕜 := 𝕜) sz).hasBuffer binding params L = true := by
  have hdims := dv_accum_buffer_dims C
  dsimp only [dvAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head]
  simp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer,
    String.reduceAppend, reduceBindingIsSome, hdims, Option.isSome_some, Bool.and_self]

theorem dkAccumView_buffer_eq {sz : Sizes} : (dkAccumView (𝕜 := 𝕜) sz).buffer = some "epilogue.mdKaccum" := rfl
theorem dvAccumView_buffer_eq {sz : Sizes} : (dvAccumView (𝕜 := 𝕜) sz).buffer = some "epilogue.mdVaccum" := rfl

theorem bwd_layout_outputs_1_eq {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    layout.outputs[1]? = some (dkAccumView (𝕜 := 𝕜) sz) := by
  dsimp only [MemSpec.of, memSpec] at hlay; rcases Option.some.inj hlay with rfl; rfl

theorem bwd_layout_outputs_2_eq {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    layout.outputs[2]? = some (dvAccumView (𝕜 := 𝕜) sz) := by
  dsimp only [MemSpec.of, memSpec] at hlay; rcases Option.some.inj hlay with rfl; rfl

theorem dkAccumView_cellAt_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz)
    {e : (dkAccumView (𝕜 := 𝕜) sz).shape.Index} {q : ℤ} {wo : Width}
    (hcell : (dkAccumView (𝕜 := 𝕜) sz).CellAt params binding L M₀ e q wo) :
    ∃ (eb : Fin sz.B) (eg : Fin sz.Hk) (ej : Fin (sz.seqlen_k eb)) (ed : Fin sz.D),
      wo = .w32 ∧
      q = paramInt L 1088 .w64 +
        ((eg.val : ℤ) * signedBits .w64 (paramInt L 1112 .w64) +
         (eb.val : ℤ) * signedBits .w64 (paramInt L 1120 .w64) +
         (ej.val : ℤ) / 128 * 16384 +
         (ej.val : ℤ) % 128 % 64 / 16 * 128 +
         (ej.val : ℤ) % 128 % 8 * 16 +
         (ed.val : ℤ) % 128 % 8 / 2 * 4 +
         (ej.val : ℤ) % 128 % 16 / 8 * 2 +
         (ed.val : ℤ) % 128 % 2 +
         (ed.val : ℤ) % 128 / 8 * 512 +
         ((ej.val : ℤ) % 128 / 64 + 2 * ((ed.val : ℤ) / 128)) * 8192) * 4 := by
  unfold dkAccumView bwdLayout at e hcell
  dsimp only [FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape] at e hcell
  rcases hcell with ⟨fl', hfl', target', hev', hwt'⟩
  rcases Option.some.inj hfl' with rfl
  rcases e with ⟨eb, eg, ej, ed, ⟨⟩⟩
  dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq] at hev'
  have h_ev := dk_accum_eval C eb eg ej ed
  simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev hev'
  rw [h_ev, Option.some.injEq] at hev'
  injection hev' with hq_eq htar_eq; subst htar_eq
  simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Option.some.injEq] at hwt'
  exact ⟨eb, eg, ej, ed, hwt'.symm, by rw [← hq_eq]; ring⟩

theorem dvAccumView_cellAt_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz)
    {e : (dvAccumView (𝕜 := 𝕜) sz).shape.Index} {q : ℤ} {wo : Width}
    (hcell : (dvAccumView (𝕜 := 𝕜) sz).CellAt params binding L M₀ e q wo) :
    ∃ (eb : Fin sz.B) (eg : Fin sz.Hk) (ej : Fin (sz.seqlen_k eb)) (ed : Fin sz.Dv),
      wo = .w32 ∧
      q = paramInt L 1128 .w64 +
        ((eg.val : ℤ) * signedBits .w64 (paramInt L 1152 .w64) +
         (eb.val : ℤ) * signedBits .w64 (paramInt L 1160 .w64) +
         (ej.val : ℤ) / 128 * 16384 +
         (ej.val : ℤ) % 128 % 64 / 16 * 128 +
         (ej.val : ℤ) % 128 % 8 * 16 +
         (ed.val : ℤ) % 128 % 8 / 2 * 4 +
         (ej.val : ℤ) % 128 % 16 / 8 * 2 +
         (ed.val : ℤ) % 128 % 2 +
         (ed.val : ℤ) % 128 / 8 * 512 +
         ((ej.val : ℤ) % 128 / 64 + 2 * ((ed.val : ℤ) / 128)) * 8192) * 4 := by
  unfold dvAccumView bwdLayout at e hcell
  dsimp only [FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape] at e hcell
  rcases hcell with ⟨fl', hfl', target', hev', hwt'⟩
  rcases Option.some.inj hfl' with rfl
  rcases e with ⟨eb, eg, ej, ed, ⟨⟩⟩
  dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq] at hev'
  have h_ev := dv_accum_eval C eb eg ej ed
  simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev hev'
  rw [h_ev, Option.some.injEq] at hev'
  injection hev' with hq_eq htar_eq; subst htar_eq
  simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Option.some.injEq] at hwt'
  exact ⟨eb, eg, ej, ed, hwt'.symm, by rw [← hq_eq]; ring⟩

theorem bwd_other_outputs_ne_dkaccum {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k' : ℕ} (hk1 : k' ≠ 1)
    {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))}
    (ho' : layout.outputs[k']? = some o) :
    o.buffer ≠ some "epilogue.mdKaccum" := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  dsimp only [Spec.Layout.outputs, GetElem?.getElem?] at ho'
  rcases k' with _ | _ | _ | _ | _ | _ | _ | _ | k'
  · simp only [List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · exact absurd rfl hk1
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_nil] at ho'; cases ho'

theorem bwd_other_outputs_ne_dvaccum {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k' : ℕ} (hk2 : k' ≠ 2)
    {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))}
    (ho' : layout.outputs[k']? = some o) :
    o.buffer ≠ some "epilogue.mdVaccum" := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  dsimp only [Spec.Layout.outputs, GetElem?.getElem?] at ho'
  rcases k' with _ | _ | _ | _ | _ | _ | _ | _ | k'
  · simp only [List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · exact absurd rfl hk2
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_nil] at ho'; cases ho'

end StructuralProofs

end FA_3.FlashAttnBwdSm90.b2656a37e7.Structural
