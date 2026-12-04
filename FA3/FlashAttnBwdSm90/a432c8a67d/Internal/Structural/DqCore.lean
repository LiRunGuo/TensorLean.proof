import FA3.FlashAttnBwdSm90.a432c8a67d.Internal.Structural.Ctx

/-! LPT scheduler cuts and accumulator view lemmas for `FA-3/FlashAttnBwdSm90` (`a432c8a67d`). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb0ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb0EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.a432c8a67d.Structural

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
  hHB_lt31 : (sz.Hk : ℤ) * (sz.B : ℤ) < 2 ^ 31
  hsec_eq  : sec = (cid.x : ℤ) / paramInt L 1744 .w32
  hrem_eq  : rem = (cid.x : ℤ) % paramInt L 1744 .w32
  hd_eq    : d = if sec < paramInt L 1768 .w32 then paramInt L 1732 .w32 else paramInt L 1756 .w32
  hnb_eq   : nb = rem / d
  hbh_eq   : bh = sec * paramInt L 1732 .w32 + rem % d
  hb_eq    : b = bh / (sz.Hk : ℤ)
  hh_eq    : h = bh % (sz.Hk : ℤ)
  hsec_rng : 0 ≤ sec ∧ sec ≤ paramInt L 1768 .w32
  hrem_rng : 0 ≤ rem ∧ rem < paramInt L 1744 .w32
  hd_rng   : 1 ≤ d ∧ d ≤ paramInt L 1732 .w32
  hnb_rng  : 0 ≤ nb ∧ nb < sz.NN
  hbh_rng  : 0 ≤ bh ∧ bh < (sz.Hk : ℤ) * (sz.B : ℤ)
  hb_rng   : 0 ≤ b ∧ b < sz.B
  hh_rng   : 0 ≤ h ∧ h < (sz.Hk : ℤ)
  hcase_lt : sec < paramInt L 1768 .w32 → rem < (sz.NN : ℤ) * paramInt L 1732 .w32
  hcase_ge : ¬ sec < paramInt L 1768 .w32 →
    sec = paramInt L 1768 .w32 ∧
    0 < ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 ∧
    d = ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 ∧
    rem < (sz.NN : ℤ) * d
  hcut_b   : cuts 199 (cid.x : ℤ) 0 = b
  hcut_nb  : cuts 144 (cid.x : ℤ) 0 = nb
  hcut_h   : cuts 201 (cid.x : ℤ) 0 = h

def extract_lpt_sched {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat}
    (C : BwdCtx L M₀ sz)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid : InGrid L summary.ntid cid t)
    (hcuts : summary.CutValSatisfies L M₀ cuts) :
    LptSched L sz cuts cid := by
  have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos
  have hcx_lt : cid.x < sz.NN * sz.Hk * sz.B := by have := hgrid.1; rw [C.hgx] at this; exact this
  have hcy0 : cid.y = 0 := by have := hgrid.2.1; rw [C.hgy] at this; omega
  have hcz0 : cid.z = 0 := by have := hgrid.2.2.1; rw [C.hgz] at this; omega
  have hcx_lt31 : (cid.x : ℤ) < 2 ^ 31 := by have := hL.2.2.1; have := hgrid.1; omega
  have hG_pos : 0 < sz.G := by have := C.hG_eq1; omega
  have hNN_pos : 0 < sz.NN := by
    by_contra h0; have : sz.NN = 0 := by omega
    simp [this] at hcx_lt
  have hH_pos : 0 < (sz.Hk : ℤ) := by exact_mod_cast hHk_pos
  have hNNHB_lt31 : (sz.NN : ℤ) * (sz.Hk : ℤ) * (sz.B : ℤ) < 2 ^ 31 := by
    have := hL.2.2.1; rw [C.hgx] at this
    exact_mod_cast this
  have hHB_lt31 : (sz.Hk : ℤ) * (sz.B : ℤ) < 2 ^ 31 := by
    have h1 : 1 * ((sz.Hk : ℤ) * (sz.B : ℤ)) ≤ (sz.NN : ℤ) * ((sz.Hk : ℤ) * (sz.B : ℤ)) :=
      mul_le_mul_of_nonneg_right (by omega) (by nlinarith)
    linarith
  have hcx_ltZ : (cid.x : ℤ) < (sz.NN : ℤ) * (sz.Hk : ℤ) * (sz.B : ℤ) := by
    exact_mod_cast hcx_lt
  have hlb := lpt_scheduler_bounds (B := (sz.B : ℤ)) (H := (sz.Hk : ℤ)) (NN := (sz.NN : ℤ))
    (L2m := paramInt L 1732 .w32) (L2M := paramInt L 1744 .w32) (q := paramInt L 1768 .w32)
    (L2r := paramInt L 1756 .w32) (x := (cid.x : ℤ))
    (by omega) hH_pos (by omega) C.hp1732_pos C.hp1744_eq C.hp1768_eq C.hp1756_eq
    (Int.natCast_nonneg _) hcx_ltZ
  dsimp only at hlb
  rcases hlb with ⟨hsec_nn, hsec_le, hrem_nn, hrem_lt, hd_lo, hd_hi, hnb_nn, hnb_lt,
    hbh_nn, hbh_lt, hb_nn, hb_lt, hh_nn, hh_lt, hcase_lt, hcase_ge⟩
  set sec : ℤ := (cid.x : ℤ) / paramInt L 1744 .w32
  set rem : ℤ := (cid.x : ℤ) % paramInt L 1744 .w32
  set d   : ℤ := if sec < paramInt L 1768 .w32 then paramInt L 1732 .w32 else paramInt L 1756 .w32
  set nb  : ℤ := rem / d
  set bh  : ℤ := sec * paramInt L 1732 .w32 + rem % d
  set b   : ℤ := bh / (sz.Hk : ℤ)
  set h   : ℤ := bh % (sz.Hk : ℤ)
  set env := cutThreadEnv cuts L cid t
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv]
  have hcy_ev : evalInt env M₀ (.var (.sreg .ctaidY)) = some 0 := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, hcy0]
  have hcz_ev : evalInt env M₀ (.var (.sreg .ctaidZ)) = some 0 := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, hcz0]
  have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
  have hp1708 : evalInt env M₀ (.var (.param 1708 .w32)) = some (sz.NN : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1708, C.hp1708_eq]
  have hp1720 : evalInt env M₀ (.var (.param 1720 .w32)) = some (sz.Hk : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1720, C.hp1720_eq]
  have hp1732 : evalInt env M₀ (.var (.param 1732 .w32)) = some (paramInt L 1732 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1732]
  have hp1744 : evalInt env M₀ (.var (.param 1744 .w32)) = some (paramInt L 1744 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1744]
  have hp1756 : evalInt env M₀ (.var (.param 1756 .w32)) = some (paramInt L 1756 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1756]
  have hp1768 : evalInt env M₀ (.var (.param 1768 .w32)) = some (paramInt L 1768 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1768]
  have hq_nn : 0 ≤ paramInt L 1768 .w32 := by rw [C.hp1768_eq]; exact Int.ediv_nonneg (by nlinarith) (by omega)
  have hq_lt31 : paramInt L 1768 .w32 < 2 ^ 31 := by
    rw [C.hp1768_eq]
    have : ((sz.Hk : ℤ) * (sz.B : ℤ)) / paramInt L 1732 .w32 ≤ (sz.Hk : ℤ) * (sz.B : ℤ) :=
      Int.ediv_le_self (paramInt L 1732 .w32) (by nlinarith)
    omega
  have hp1756_nn : 0 ≤ paramInt L 1756 .w32 := by
    rw [C.hp1756_eq]; split_ifs
    · omega
    · exact Int.emod_nonneg _ (by omega)
  have hp1756_lt31 : paramInt L 1756 .w32 < 2 ^ 31 := by
    rw [C.hp1756_eq]; split_ifs
    · omega
    · have := Int.emod_lt_of_pos ((sz.Hk : ℤ) * (sz.B : ℤ)) (by omega : 0 < paramInt L 1732 .w32)
      have := C.hp1732_lt31; omega
  have hL2m_pos := C.hp1732_pos; have hL2m_lt31 := C.hp1732_lt31
  have hL2M_pos : 0 < paramInt L 1744 .w32 := by rw [C.hp1744_eq]; nlinarith
  have hL2M_lt31 := C.hp1744_lt31
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  have hNN_lt31 : (sz.NN : ℤ) < 2 ^ 31 := by have := C.hseqk_le; have := C.hNN_eq; omega
  have ht1376 : evalInt env M₀ t1376 = some (paramInt L 1744 .w32) := by structural_eval_dag
  have ht1377 : evalInt env M₀ t1377 = some sec := by structural_eval_dag
  have ht1381 : evalInt env M₀ t1381 = some rem := by structural_eval_dag
  have ht1387 : evalInt env M₀ t1387 = some (sz.NN : ℤ) := by structural_eval_dag
  have ht1388 : evalInt env M₀ t1388 = some (paramInt L 1732 .w32) := by structural_eval_dag
  have ht1389 : evalInt env M₀ t1389 = some d := by
    have hq_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1768 .w32))) =
        some (paramInt L 1768 .w32) := by structural_eval_dag
    have hr_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1756 .w32))) =
        some (paramInt L 1756 .w32) := by structural_eval_dag
    have hcmp := evalInt_zcmp (c := .lt) ht1377 hq_ev
    simp only [Cmp.eval, decide_eq_true_eq] at hcmp
    dsimp only [t1389, d]
    split_ifs with hlt
    · rw [if_pos hlt] at hcmp; exact evalInt_selp_true hcmp ht1388
    · rw [if_neg hlt] at hcmp; exact evalInt_selp_false hcmp hr_ev
  have ht1390 : evalInt env M₀ t1390 = some nb := by structural_eval_dag
  have ht1401 : evalInt env M₀ t1401 = some bh := by structural_eval_dag
  have ht1406 : evalInt env M₀ t1406 = some (sz.B : ℤ) := by structural_eval_dag
  have ht1407 : evalInt env M₀ t1407 = some (sz.Hk : ℤ) := by structural_eval_dag
  have ht1408 : evalInt env M₀ t1408 = some b := by structural_eval_dag
  have ht1412 : evalInt env M₀ t1412 = some h := by structural_eval_dag
  have ht0 : evalInt env M₀ t0 = some (cid.x : ℤ) := by structural_eval_dag
  have ht1 : evalInt env M₀ t1 = some (cid.x : ℤ) := by structural_eval_dag
  have ht2 : evalInt env M₀ t2 = some (cuts 199 (cid.x : ℤ) 0) :=
    evalInt_cutValue ht1 (evalInt_const env M₀ 0)
  have ht6 : evalInt env M₀ t6 = some (cuts 144 (cid.x : ℤ) 0) :=
    evalInt_cutValue ht1 (evalInt_const env M₀ 0)
  have ht29 : evalInt env M₀ t29 = some (cuts 201 (cid.x : ℤ) 0) :=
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
  have hcut_b : cuts 199 (cid.x : ℤ) 0 = b :=
    extract_cut ht2 ht1408 rfl hb_nn (by omega) hcf0 (holdsIn_pbin_and_elim hcf1).2
  have hcut_nb : cuts 144 (cid.x : ℤ) 0 = nb :=
    extract_cut ht6 ht1390 rfl hnb_nn (by omega) hcf3 (holdsIn_pbin_and_elim hcf4).2
  have hcut_h : cuts 201 (cid.x : ℤ) 0 = h :=
    extract_cut ht29 ht1412 rfl hh_nn (by omega) hcf7 (holdsIn_pbin_and_elim hcf8).2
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
  ht29    : evalInt env M₀ t29 = some S.h
  ht36    : evalInt env M₀ t36 = some S.b
  ht37    : evalInt env M₀ t37 = some S.h
  ht43    : evalInt env M₀ t43 = some mMin
  ht44    : evalInt env M₀ t44 = some mMin
  ht13_ev    : evalInt env M₀ t13 = some (if (sz.NM : ℤ) ≤ mMin then 1 else 0)
  ht186      : evalInt env M₀ t186 = some (S.nb * 128)
  ht14_imp   : HoldsIn env M₀ t14 → mMin < (sz.NM : ℤ)
  ht165_imp  : HoldsIn env M₀ t165 → (sz.NM : ℤ) ≤ mMin
  ht1154_imp : HoldsIn env M₀ t1154 → mMin < (sz.NM : ℤ)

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
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  have hb_rng := S.hb_rng; have hnb_rng := S.hnb_rng; have hh_rng := S.hh_rng
  have ht0 : evalInt env M₀ t0 = some (cid.x : ℤ) := by structural_eval_dag
  have ht1 : evalInt env M₀ t1 = some (cid.x : ℤ) := by structural_eval_dag
  have ht2 : evalInt env M₀ t2 = some S.b := by
    rw [← S.hcut_b]; exact hcut_ev 199 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
  have ht6 : evalInt env M₀ t6 = some S.nb := by
    rw [← S.hcut_nb]; exact hcut_ev 144 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
  have ht29 : evalInt env M₀ t29 = some S.h := by
    rw [← S.hcut_h]; exact hcut_ev 201 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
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
  set mMin : ℤ := max 0 ((S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64)
  have hmMin_rng : 0 ≤ mMin ∧ mMin < 2 ^ 16 := by
    dsimp only [mMin]; omega
  have ht12 : evalInt env M₀ t12 = some mMin := by
    have : evalInt env M₀ t12 = some (max 0 ((S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - 0) / 64)) := by
      structural_eval_dag
    rw [this]; congr 1; dsimp only [mMin]; omega
  have ht43 : evalInt env M₀ t43 = some mMin := by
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
    have ht42 : evalInt env M₀ t42 = some (S.nb * 128 + paramInt L 0 .w32) := by
      rw [t42]; exact evalInt_zbin_add (evalInt_zbin_mul hsel (evalInt_const env M₀ 128)) ht4
    have hsub1 := evalInt_zbin_sub ht42 ht10
    have hsub2 := evalInt_zbin_sub hsub1 (evalInt_const env M₀ 0)
    have hdiv := evalInt_zbin_ediv hsub2 (evalInt_const env M₀ 64)
    have hmx := evalInt_zbin_max (evalInt_const env M₀ 0) hdiv
    rw [t43, hmx]; congr 1; dsimp only [mMin]; omega
  have ht36 : evalInt env M₀ t36 = some S.b := by structural_eval_dag
  have ht37 : evalInt env M₀ t37 = some S.h := by structural_eval_dag
  have ht44 : evalInt env M₀ t44 = some mMin := by structural_eval_dag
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
  have ht186 : evalInt env M₀ t186 = some (S.nb * 128) := by structural_eval_dag
  have ht164_ev : evalInt env M₀ t164 = some (if (sz.NM : ℤ) ≤ mMin then 1 else 0) := by
    rw [t164]
    split_ifs with hle
    · rw [if_pos hle] at ht13_ev; exact evalInt_selp_true ht13_ev (evalInt_const env M₀ 1)
    · rw [if_neg hle] at ht13_ev; exact evalInt_selp_false ht13_ev (evalInt_const env M₀ 0)
  have ht165_imp : HoldsIn env M₀ t165 → (sz.NM : ℤ) ≤ mMin := by
    intro h165
    have h164 := (holdsIn_pbin_and_elim h165).2
    rw [holdsIn_ite_iff ht164_ev] at h164; exact h164
  have ht1154_imp : HoldsIn env M₀ t1154 → mMin < (sz.NM : ℤ) := by
    intro h1154
    have hnot := (holdsIn_pbin_and_elim h1154).2
    have hv := evalInt_pnot_ite ht164_ev
    rw [holdsIn_ite_iff hv] at hnot; omega
  exact {
    mMin, hmMin_eq := rfl, hmMin_rng
    ht0, ht1, ht2, ht3, ht5, ht6, ht9, ht12, ht29, ht36, ht37, ht43, ht44, ht13_ev, ht186
    ht14_imp, ht165_imp, ht1154_imp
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
      (cl'.width = .w32 ∧ cl'.call = t1377 ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t1379] ∧ cl'.rawHolds = [t1380]) ∨
      (cl'.width = .w32 ∧ cl'.call = t1381 ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t1382] ∧ cl'.rawHolds = [t1383]) ∨
      (cl'.width = .w32 ∧ cl'.call = t6   ∧ cl'.runs = t1384 ∧ cl'.rawVals = [t1385] ∧ cl'.rawHolds = [t1391]) ∨
      (cl'.width = .w32 ∧ cl'.call = t1392 ∧ cl'.runs = t1384 ∧ cl'.rawVals = [t1393] ∧ cl'.rawHolds = [t1394]) ∨
      (cl'.width = .w32 ∧ cl'.call = t6   ∧ cl'.runs = t1395 ∧ cl'.rawVals = [t1396] ∧ cl'.rawHolds = [t1398]) ∨
      (cl'.width = .w32 ∧ cl'.call = t1392 ∧ cl'.runs = t1395 ∧ cl'.rawVals = [t1399] ∧ cl'.rawHolds = [t1400]) ∨
      (cl'.width = .w32 ∧ cl'.call = t1401 ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t1402] ∧ cl'.rawHolds = [t1403]) ∨
      (cl'.width = .w32 ∧ cl'.call = t2   ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t1404] ∧ cl'.rawHolds = [t1409]) ∨
      (cl'.width = .w32 ∧ cl'.call = t29  ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t1410] ∧ cl'.rawHolds = [t1413]) ∨
      (cl'.width = .w32 ∧ cl'.call = t5   ∧ cl'.runs = t3   ∧ cl'.rawVals = [t1416] ∧ cl'.rawHolds = [t1418]) ∨
      (cl'.width = .w32 ∧ cl'.call = t12  ∧ cl'.runs = t3   ∧ cl'.rawVals = [t1422] ∧ cl'.rawHolds = [t1423]) := by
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
  have hp1708 : evalInt env M₀ (.var (.param 1708 .w32)) = some (sz.NN : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1708, C.hp1708_eq]
  have hp1720 : evalInt env M₀ (.var (.param 1720 .w32)) = some (sz.Hk : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1720, C.hp1720_eq]
  have hp1724 : evalInt env M₀ (.var (.param 1724 .w32)) = some (paramInt L 1724 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1724]
  have hp1728 : evalInt env M₀ (.var (.param 1728 .w32)) = some (paramInt L 1728 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1728]
  have hp1732 : evalInt env M₀ (.var (.param 1732 .w32)) = some (paramInt L 1732 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1732]
  have hp1736 : evalInt env M₀ (.var (.param 1736 .w32)) = some (paramInt L 1736 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1736]
  have hp1740 : evalInt env M₀ (.var (.param 1740 .w32)) = some (paramInt L 1740 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1740]
  have hp1744 : evalInt env M₀ (.var (.param 1744 .w32)) = some (paramInt L 1744 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1744]
  have hp1748 : evalInt env M₀ (.var (.param 1748 .w32)) = some (paramInt L 1748 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1748]
  have hp1752 : evalInt env M₀ (.var (.param 1752 .w32)) = some (paramInt L 1752 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1752]
  have hp1756 : evalInt env M₀ (.var (.param 1756 .w32)) = some (paramInt L 1756 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1756]
  have hp1760 : evalInt env M₀ (.var (.param 1760 .w32)) = some (paramInt L 1760 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1760]
  have hp1764 : evalInt env M₀ (.var (.param 1764 .w32)) = some (paramInt L 1764 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1764]
  have hp1768 : evalInt env M₀ (.var (.param 1768 .w32)) = some (paramInt L 1768 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1768]
  have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos; have hG_pos := S.hG_pos; have hNN_pos := S.hNN_pos
  have hH_pos : 0 < (sz.Hk : ℤ) := by exact_mod_cast hHk_pos
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31; have hHB_lt31 := S.hHB_lt31
  have hL2m_pos := C.hp1732_pos; have hL2m_lt31 := C.hp1732_lt31
  have hL2M_pos : 0 < paramInt L 1744 .w32 := by rw [C.hp1744_eq]; nlinarith
  have hL2M_lt31 := C.hp1744_lt31
  have hq_nn : 0 ≤ paramInt L 1768 .w32 := by rw [C.hp1768_eq]; exact Int.ediv_nonneg (by nlinarith) (by omega)
  have hq_lt31 : paramInt L 1768 .w32 < 2 ^ 31 := by
    rw [C.hp1768_eq]
    have : ((sz.Hk : ℤ) * (sz.B : ℤ)) / paramInt L 1732 .w32 ≤ (sz.Hk : ℤ) * (sz.B : ℤ) :=
      Int.ediv_le_self _ (by nlinarith)
    omega
  have hp1756_pos : 1 ≤ paramInt L 1756 .w32 := by
    rw [C.hp1756_eq]; split_ifs with h0
    · omega
    · have := Int.emod_nonneg ((sz.Hk : ℤ) * (sz.B : ℤ)) (by omega : paramInt L 1732 .w32 ≠ 0)
      omega
  have hp1756_lt31 : paramInt L 1756 .w32 < 2 ^ 31 := by
    rw [C.hp1756_eq]; split_ifs
    · omega
    · have := Int.emod_lt_of_pos ((sz.Hk : ℤ) * (sz.B : ℤ)) (by omega : 0 < paramInt L 1732 .w32)
      omega
  have hcx_lt31 := S.hcx_lt31
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hsk_pos := C.hseqk_pos; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hNN_lt31 : (sz.NN : ℤ) < 2 ^ 31 := by omega
  have hsec_rng := S.hsec_rng; have hrem_rng := S.hrem_rng; have hd_rng := S.hd_rng
  have hnb_rng := S.hnb_rng; have hbh_rng := S.hbh_rng; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
  have ht1376 : evalInt env M₀ t1376 = some (paramInt L 1744 .w32) := by structural_eval_dag
  have ht1377 : evalInt env M₀ t1377 = some S.sec := by rw [S.hsec_eq]; structural_eval_dag
  have ht1381 : evalInt env M₀ t1381 = some S.rem := by rw [S.hrem_eq]; structural_eval_dag
  have ht1387 : evalInt env M₀ t1387 = some (sz.NN : ℤ) := by structural_eval_dag
  have ht1388 : evalInt env M₀ t1388 = some (paramInt L 1732 .w32) := by structural_eval_dag
  have ht1389 : evalInt env M₀ t1389 = some S.d := by
    have hq_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1768 .w32))) =
        some (paramInt L 1768 .w32) := by structural_eval_dag
    have hr_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1756 .w32))) =
        some (paramInt L 1756 .w32) := by structural_eval_dag
    have hcmp := evalInt_zcmp (c := .lt) ht1377 hq_ev
    simp only [Cmp.eval, decide_eq_true_eq] at hcmp
    rw [S.hd_eq]; dsimp only [t1389]
    split_ifs with hlt
    · rw [if_pos hlt] at hcmp; exact evalInt_selp_true hcmp ht1388
    · rw [if_neg hlt] at hcmp; exact evalInt_selp_false hcmp hr_ev
  have ht1390 : evalInt env M₀ t1390 = some S.nb := by rw [S.hnb_eq]; structural_eval_dag
  have ht1392 : evalInt env M₀ t1392 = some (S.nb * S.d) := by structural_eval_dag
  have ht1401 : evalInt env M₀ t1401 = some S.bh := by rw [S.hbh_eq]; structural_eval_dag
  have ht1406 : evalInt env M₀ t1406 = some (sz.B : ℤ) := by structural_eval_dag
  have ht1407 : evalInt env M₀ t1407 = some (sz.Hk : ℤ) := by structural_eval_dag
  have ht1408 : evalInt env M₀ t1408 = some S.b := by rw [S.hb_eq]; structural_eval_dag
  have ht1412 : evalInt env M₀ t1412 = some S.h := by rw [S.hh_eq]; structural_eval_dag
  have ht1384_ev : evalInt env M₀ t1384 = some (if S.sec < paramInt L 1768 .w32 then 1 else 0) := by
    have hsec_m : EvalMod 32 env M₀ t1377 S.sec := EvalMod.of_evalInt ht1377 hsec_rng.1 (by omega)
    have hq_m : EvalMod 32 env M₀ (.var (.param 1768 .w32)) (paramInt L 1768 .w32) :=
      EvalMod.of_evalInt hp1768 hq_nn (by omega)
    simpa [t1384, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hsec_m hq_m
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have ht1410_ev : evalInt env M₀ t1410 = some S.h := by
    have ht2_ev := E.ht2
    have hmul : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 })
        (.var (.param 1720 .w32)) t2) ((sz.Hk : ℤ) * S.b) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1720 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht2_ev hb_rng.1 (by omega)))
    have hsub := EvalMod.sub (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht1401 hbh_rng.1 (by omega)) hmul
    unfold EvalMod at hsub; simp only [Width.bits] at hsub
    rw [t1410, hsub]; congr 1
    have hbh_dec : S.bh - (sz.Hk : ℤ) * S.b = S.h := by
      rw [S.hb_eq, S.hh_eq]
      have := Int.mul_ediv_add_emod S.bh (sz.Hk : ℤ)
      linarith
    rw [hbh_dec]; exact Int.emod_eq_of_lt hh_rng.1 (by omega)
  rcases hsh with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · -- S0: t1377 = cid.x / L2M
    have ht1379 : evalInt env M₀ t1379 = some S.sec := by
      rw [S.hsec_eq]
      exact evalInt_fastDivmod_quot hp1744 hp1748 hp1752 hcx_ev hL2M_pos hL2M_lt31
        C.hp1748_rng.1 C.hp1748_rng.2 C.hp1752_nn C.hfd_l2M_s (Int.natCast_nonneg _) hcx_lt31 C.hfd_l2M
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.sec, ht1379, hsec_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht1379 hsec_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t1380, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht1377)).mpr rfl
  · -- S1: t1381 = cid.x % L2M
    have ht1382 : evalInt env M₀ t1382 = some S.rem := by
      have hmul : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 })
          (.var (.param 1744 .w32)) t1377) (paramInt L 1744 .w32 * S.sec) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1744 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht1377 hsec_rng.1 (by omega)))
      have hsub := EvalMod.sub (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) hcx_ev (Int.natCast_nonneg _) (by omega)) hmul
      unfold EvalMod at hsub; simp only [Width.bits] at hsub
      rw [t1382, hsub]; congr 1
      have hdec : (cid.x : ℤ) - paramInt L 1744 .w32 * S.sec = S.rem := by
        rw [S.hsec_eq, S.hrem_eq]
        have := Int.mul_ediv_add_emod (cid.x : ℤ) (paramInt L 1744 .w32); linarith
      rw [hdec]; exact Int.emod_eq_of_lt hrem_rng.1 (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.rem, ht1382, hrem_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht1382 hrem_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t1383, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht1381)).mpr rfl
  · -- S2: t6 = nb (sec < q)
    have hlt : S.sec < paramInt L 1768 .w32 := (holdsIn_ite_iff ht1384_ev).mp hruns
    have hd_l2m : S.d = paramInt L 1732 .w32 := by rw [S.hd_eq, if_pos hlt]
    have ht1385 : evalInt env M₀ t1385 = some S.nb := by
      rw [S.hnb_eq, hd_l2m]
      exact evalInt_fastDivmod_quot hp1732 hp1736 hp1740 ht1381 (by omega) hL2m_lt31
        C.hp1736_rng.1 C.hp1736_rng.2 C.hp1740_nn C.hfd_l2m_s hrem_rng.1 (by omega) C.hfd_l2m
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nb, ht1385, hnb_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t1386 = some S.nb := evalInt_s32_signed_of_nonneg ht1385 hnb_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t1386) = some 1 := by
        simpa [Cmp.eval, hnb_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t1386 t1387) = some 1 := by
        simpa [Cmp.eval, hnb_rng.2] using evalInt_zcmp (c := .lt) hs ht1387
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t1386 t1390) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht1390
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S3: t1392 = nb * d (sec < q)
    have hlt : S.sec < paramInt L 1768 .w32 := (holdsIn_ite_iff ht1384_ev).mp hruns
    have hd_l2m : S.d = paramInt L 1732 .w32 := by rw [S.hd_eq, if_pos hlt]
    have hprod_nn : 0 ≤ S.nb * S.d := mul_nonneg hnb_rng.1 (by omega)
    have hprod_le : S.nb * S.d ≤ S.rem := by
      have h1 : S.d * (S.rem / S.d) + S.rem % S.d = S.rem := Int.mul_ediv_add_emod S.rem S.d
      have h2 : 0 ≤ S.rem % S.d := Int.emod_nonneg S.rem (by omega)
      rw [S.hnb_eq]; nlinarith
    have ht1393 : evalInt env M₀ t1393 = some (S.nb * S.d) := by
      have hmul : EvalMod 32 env M₀ t1393 (paramInt L 1732 .w32 * S.nb) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1732 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) E.ht6 hnb_rng.1 (by omega)))
      unfold EvalMod at hmul
      rw [hmul]; congr 1
      rw [show paramInt L 1732 .w32 * S.nb = S.nb * S.d by rw [hd_l2m]; ring]
      exact Int.emod_eq_of_lt hprod_nn (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nb * S.d, ht1393, hprod_nn, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht1393 hprod_nn (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t1394, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht1392)).mpr rfl
  · -- S4: t6 = nb (¬ sec < q)
    have hnot : ¬ (S.sec < paramInt L 1768 .w32) := (holdsIn_ite_iff (evalInt_pnot_ite ht1384_ev)).mp hruns
    have hd_l2r : S.d = paramInt L 1756 .w32 := by rw [S.hd_eq, if_neg hnot]
    have ht1396 : evalInt env M₀ t1396 = some S.nb := by
      rw [S.hnb_eq, hd_l2r]
      exact evalInt_fastDivmod_quot hp1756 hp1760 hp1764 ht1381 (by omega) hp1756_lt31
        C.hp1760_rng.1 C.hp1760_rng.2 C.hp1764_nn C.hfd_l2r_s hrem_rng.1 (by omega) C.hfd_l2r
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nb, ht1396, hnb_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t1397 = some S.nb := evalInt_s32_signed_of_nonneg ht1396 hnb_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t1397) = some 1 := by
        simpa [Cmp.eval, hnb_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t1397 t1387) = some 1 := by
        simpa [Cmp.eval, hnb_rng.2] using evalInt_zcmp (c := .lt) hs ht1387
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t1397 t1390) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht1390
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S5: t1392 = nb * d (¬ sec < q)
    have hnot : ¬ (S.sec < paramInt L 1768 .w32) := (holdsIn_ite_iff (evalInt_pnot_ite ht1384_ev)).mp hruns
    have hd_l2r : S.d = paramInt L 1756 .w32 := by rw [S.hd_eq, if_neg hnot]
    have hprod_nn : 0 ≤ S.nb * S.d := mul_nonneg hnb_rng.1 (by omega)
    have hprod_le : S.nb * S.d ≤ S.rem := by
      have h1 : S.d * (S.rem / S.d) + S.rem % S.d = S.rem := Int.mul_ediv_add_emod S.rem S.d
      have h2 : 0 ≤ S.rem % S.d := Int.emod_nonneg S.rem (by omega)
      rw [S.hnb_eq]; nlinarith
    have ht1399 : evalInt env M₀ t1399 = some (S.nb * S.d) := by
      have hmul : EvalMod 32 env M₀ t1399 (paramInt L 1756 .w32 * S.nb) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1756 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) E.ht6 hnb_rng.1 (by omega)))
      unfold EvalMod at hmul
      rw [hmul]; congr 1
      rw [show paramInt L 1756 .w32 * S.nb = S.nb * S.d by rw [hd_l2r]; ring]
      exact Int.emod_eq_of_lt hprod_nn (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nb * S.d, ht1399, hprod_nn, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht1399 hprod_nn (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t1400, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht1392)).mpr rfl
  · -- S6: t1401 = bh = sec * L2m + rem % d
    have hrm_eq : S.rem - S.nb * S.d = S.rem % S.d := by
      rw [S.hnb_eq]; have := Int.mul_ediv_add_emod S.rem S.d; linarith
    have hsub_ev : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t1381 t1392) =
        some (S.rem % S.d) := by
      have hsub := EvalMod.sub (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) ht1381 hrem_rng.1 (by omega))
        (EvalMod.of_evalInt (w := 32) ht1392 (mul_nonneg hnb_rng.1 (by omega)) (by
          have h1 : S.d * (S.rem / S.d) + S.rem % S.d = S.rem := Int.mul_ediv_add_emod S.rem S.d
          have h2 : 0 ≤ S.rem % S.d := Int.emod_nonneg S.rem (by omega)
          rw [S.hnb_eq]; nlinarith))
      unfold EvalMod at hsub; simp only [Width.bits] at hsub
      rw [hsub]; congr 1; rw [hrm_eq]
      exact Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega)) (by
        have := Int.emod_lt_of_pos S.rem (by omega : 0 < S.d); omega)
    have ht1402 : evalInt env M₀ t1402 = some S.bh := by
      have hmad := EvalCong.madLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1732 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht1377 hsec_rng.1 (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hsub_ev (Int.emod_nonneg _ (by omega)) (by
          have := Int.emod_lt_of_pos S.rem (by omega : 0 < S.d); omega)))
      unfold EvalMod at hmad; simp only [Width.bits] at hmad
      rw [t1402, hmad]; congr 1
      rw [show paramInt L 1732 .w32 * S.sec + S.rem % S.d = S.bh by rw [S.hbh_eq]; ring]
      exact Int.emod_eq_of_lt hbh_rng.1 (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.bh, ht1402, hbh_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht1402 hbh_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t1403, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht1401)).mpr rfl
  · -- S7: t2 = b = bh / H
    have ht1404 : evalInt env M₀ t1404 = some S.b := by
      rw [S.hb_eq]
      exact evalInt_fastDivmod_quot hp1720 hp1724 hp1728 ht1401 hH_pos hH_lt31
        C.hp1724_rng.1 C.hp1724_rng.2 C.hp1728_nn C.hfd_head_s hbh_rng.1 (by omega) C.hfd_head
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.b, ht1404, hb_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t1405 = some S.b := evalInt_s32_signed_of_nonneg ht1404 hb_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t1405) = some 1 := by
        simpa [Cmp.eval, hb_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t1405 t1406) = some 1 := by
        simpa [Cmp.eval, hb_rng.2] using evalInt_zcmp (c := .lt) hs ht1406
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t1405 t1408) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht1408
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S8: t29 = h = bh % H
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.h, ht1410_ev, hh_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t1411 = some S.h := evalInt_s32_signed_of_nonneg ht1410_ev hh_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t1411) = some 1 := by
        simpa [Cmp.eval, hh_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t1411 t1407) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hh_rng.2] using evalInt_zcmp (c := .lt) hs ht1407
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t1411 t1412) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht1412
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S9: t5 = NM = (seqlen_q + 63) / 64
    have ht1414m : EvalMod 32 env M₀ t1414 (paramInt L 0 .w32 + 63) :=
      EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) hp0 (by omega) (by omega))
        (EvalMod.const 32 env M₀ (z := 63) (by omega) (by omega))
    have ht1416 : evalInt env M₀ t1416 = some (sz.NM : ℤ) := by
      rw [hNM]; exact evalInt_sdiv64_nonneg ht1414m (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨(sz.NM : ℤ), ht1416, Int.natCast_nonneg _, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t1417 = some (sz.NM : ℤ) :=
        evalInt_s32_signed_of_nonneg ht1416 (Int.natCast_nonneg _) (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t1417) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t1417 t5) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs E.ht5
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · -- S10: t12 = mMin = max 0 ((nb * 128 + seqlen_q - seqlen_k) / 64)
    have hmMin_lt := E.hmMin_rng.2
    have ht171m : EvalMod 32 env M₀ t171 (S.nb * 128) := by
      have ht6' := E.ht6
      have h294 : evalInt env M₀ t171 = some (S.nb * 128) := by structural_eval_dag
      exact EvalMod.of_evalInt (w := 32) h294 (by omega) (by omega)
    have ht1420m : EvalMod 32 env M₀ t1420 (S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) := by
      have h1 := EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) hp0 (by omega) (by omega)) ht171m
      have h2 := EvalMod.sub (t := { basic := .s, width := .w32 }) h1
        (EvalMod.of_evalInt (w := 32) hp16 (by omega) (by omega))
      have h3 := EvalMod.sub (t := { basic := .s, width := .w32 }) h2
        (EvalMod.of_evalInt (w := 32) hp972 (by omega) (by omega))
      simpa [t1420, t1419, Width.bits, show paramInt L 0 .w32 + S.nb * 128 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - 0 =
        S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) by ring] using h3
    have ht1422 : evalInt env M₀ t1422 = some E.mMin := by
      rw [E.hmMin_eq]
      exact evalInt_sdiv64_max0 ht1420m (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨E.mMin, ht1422, E.hmMin_rng.1, by simp only [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht1422 E.hmMin_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t1423, Cmp.eval] using evalInt_zcmp (c := .eq) hs E.ht12)).mpr rfl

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
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 88 .w64)),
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


end StructuralProofs

end FA_3.FlashAttnBwdSm90.a432c8a67d.Structural
