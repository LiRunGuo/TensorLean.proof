import FA3.FlashAttnBwdSm90.sm90_4a765dea3e.Internal.Structural.Ctx

/-! LPT scheduler cuts, deterministic semaphore cuts, and accumulator view lemmas for
    `FA-3/FlashAttnBwdSm90` (`4a765dea3e`, GQA, causal, deterministic). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb1EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«4a765dea3e».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

structure LptSched (L : Launch 𝕜) (sz : Sizes) (cuts : CutVal) (cid : Dim3) : Type where
  sec   : ℤ
  rem   : ℤ
  d     : ℤ
  nbRaw : ℤ
  nb    : ℤ
  bh    : ℤ
  b     : ℤ
  h     : ℤ
  hG_pos    : 0 < sz.G
  hNN_pos   : 0 < sz.NN
  hcx_lt31  : (cid.x : ℤ) < 2 ^ 31
  hcy0      : cid.y = 0
  hcz0      : cid.z = 0
  hHB_lt31  : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) < 2 ^ 31
  hsec_eq   : sec = (cid.x : ℤ) / paramInt L 1304 .w32
  hrem_eq   : rem = (cid.x : ℤ) % paramInt L 1304 .w32
  hd_eq     : d = if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
  hnbRaw_eq : nbRaw = rem / d
  hnb_eq    : nb = (sz.NN : ℤ) - 1 - nbRaw
  hbh_eq    : bh = sec * paramInt L 1292 .w32 + rem % d
  hb_eq     : b = bh / ((sz.Hk * sz.G : ℕ) : ℤ)
  hh_eq     : h = bh % ((sz.Hk * sz.G : ℕ) : ℤ)
  hsec_rng   : 0 ≤ sec ∧ sec ≤ paramInt L 1328 .w32
  hrem_rng   : 0 ≤ rem ∧ rem < paramInt L 1304 .w32
  hd_rng     : 1 ≤ d ∧ d ≤ paramInt L 1292 .w32
  hnbRaw_rng : 0 ≤ nbRaw ∧ nbRaw < sz.NN
  hnb_rng    : 0 ≤ nb ∧ nb < sz.NN
  hbh_rng    : 0 ≤ bh ∧ bh < ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)
  hb_rng     : 0 ≤ b ∧ b < sz.B
  hh_rng     : 0 ≤ h ∧ h < ((sz.Hk * sz.G : ℕ) : ℤ)
  hcase_lt   : sec < paramInt L 1328 .w32 → rem < (sz.NN : ℤ) * paramInt L 1292 .w32
  hcase_ge   : ¬ sec < paramInt L 1328 .w32 →
    sec = paramInt L 1328 .w32 ∧
    0 < (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 ∧
    d = (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 ∧
    rem < (sz.NN : ℤ) * d
  hcut_b     : cuts 193 (cid.x : ℤ) 0 = b
  hcut_nbRaw : cuts 138 (cid.x : ℤ) 0 = nbRaw
  hcut_h     : cuts 195 (cid.x : ℤ) 0 = h

def extract_lpt_sched {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat}
    (C : BwdCtx L M₀ sz)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid : InGrid L summary.ntid cid t)
    (hcuts : summary.IterCutValSatisfies L M₀ cuts) :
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
  rcases hlb with ⟨hsec_nn, hsec_le, hrem_nn, hrem_lt, hd_lo, hd_hi, hnbRaw_nn, hnbRaw_lt,
    hbh_nn, hbh_lt, hb_nn, hb_lt, hh_nn, hh_lt, hcase_lt, hcase_ge⟩
  set sec   : ℤ := (cid.x : ℤ) / paramInt L 1304 .w32
  set rem   : ℤ := (cid.x : ℤ) % paramInt L 1304 .w32
  set d     : ℤ := if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
  set nbRaw : ℤ := rem / d
  set nb    : ℤ := (sz.NN : ℤ) - 1 - nbRaw
  set bh    : ℤ := sec * paramInt L 1292 .w32 + rem % d
  set b     : ℤ := bh / ((sz.Hk * sz.G : ℕ) : ℤ)
  set h     : ℤ := bh % ((sz.Hk * sz.G : ℕ) : ℤ)
  set env := cutIter0Env cuts L cid t 0
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv]
  have hcy_ev : evalInt env M₀ (.var (.sreg .ctaidY)) = some 0 := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, hcy0]
  have hcz_ev : evalInt env M₀ (.var (.sreg .ctaidZ)) = some 0 := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, hcz0]
  have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
  have hp1268 : evalInt env M₀ (.var (.param 1268 .w32)) = some (sz.NN : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1268, C.hp1268_eq]
  have hp1280 : evalInt env M₀ (.var (.param 1280 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1280, C.hp1280_eq]
  have hp1292 : evalInt env M₀ (.var (.param 1292 .w32)) = some (paramInt L 1292 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1292]
  have hp1304 : evalInt env M₀ (.var (.param 1304 .w32)) = some (paramInt L 1304 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1304]
  have hp1316 : evalInt env M₀ (.var (.param 1316 .w32)) = some (paramInt L 1316 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1316]
  have hp1328 : evalInt env M₀ (.var (.param 1328 .w32)) = some (paramInt L 1328 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1328]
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
  have ht416 : evalInt env M₀ t416 = some (paramInt L 1304 .w32) := by structural_eval_dag
  have ht417 : evalInt env M₀ t417 = some sec := by structural_eval_dag
  have ht421 : evalInt env M₀ t421 = some rem := by structural_eval_dag
  have ht6   : evalInt env M₀ t6   = some (sz.NN : ℤ) := by structural_eval_dag
  have ht427 : evalInt env M₀ t427 = some (paramInt L 1292 .w32) := by structural_eval_dag
  have ht428 : evalInt env M₀ t428 = some d := by
    have hq_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1328 .w32))) =
        some (paramInt L 1328 .w32) := by structural_eval_dag
    have hr_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1316 .w32))) =
        some (paramInt L 1316 .w32) := by structural_eval_dag
    have hcmp := evalInt_zcmp (c := .lt) ht417 hq_ev
    simp only [Cmp.eval, decide_eq_true_eq] at hcmp
    dsimp only [t428, d]
    split_ifs with hlt
    · rw [if_pos hlt] at hcmp; exact evalInt_selp_true hcmp ht427
    · rw [if_neg hlt] at hcmp; exact evalInt_selp_false hcmp hr_ev
  have ht429 : evalInt env M₀ t429 = some nbRaw := by structural_eval_dag
  have ht440 : evalInt env M₀ t440 = some bh := by structural_eval_dag
  have ht445 : evalInt env M₀ t445 = some (sz.B : ℤ) := by structural_eval_dag
  have ht446 : evalInt env M₀ t446 = some ((sz.Hk * sz.G : ℕ) : ℤ) := by structural_eval_dag
  have ht447 : evalInt env M₀ t447 = some b := by structural_eval_dag
  have ht451 : evalInt env M₀ t451 = some h := by structural_eval_dag
  have ht0 : evalInt env M₀ t0 = some (cid.x : ℤ) := by structural_eval_dag
  have ht1 : evalInt env M₀ t1 = some (cid.x : ℤ) := by structural_eval_dag
  have hcut_ev : ∀ s w (a b : SymTerm) va vb,
      evalInt env M₀ a = some va → evalInt env M₀ b = some vb →
      evalInt env M₀ (.app2 (.cutValue s w) a b) = some (cuts s va vb) := by
    intro s w a b va vb ha hb
    rw [evalInt, SymTerm.evalVal]
    simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Fn2.evalVal,
      env, cutIter0Env, cutThreadEnv, withCutVal]
  have ht2 : evalInt env M₀ t2 = some (cuts 193 (cid.x : ℤ) 0) :=
    hcut_ev 193 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
  have ht8 : evalInt env M₀ t8 = some (cuts 138 (cid.x : ℤ) 0) :=
    hcut_ev 138 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
  have ht32 : evalInt env M₀ t32 = some (cuts 195 (cid.x : ℤ) 0) :=
    hcut_ev 195 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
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
  have hcf0 : HoldsIn env M₀ (summary.cutFacts[0]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t 0 hgrid (by omega)
  have hcf1 : HoldsIn env M₀ (summary.cutFacts[1]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t 0 hgrid (by omega)
  have hcf3 : HoldsIn env M₀ (summary.cutFacts[3]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t 0 hgrid (by omega)
  have hcf4 : HoldsIn env M₀ (summary.cutFacts[4]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t 0 hgrid (by omega)
  have hcf7 : HoldsIn env M₀ (summary.cutFacts[7]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t 0 hgrid (by omega)
  have hcf8 : HoldsIn env M₀ (summary.cutFacts[8]'(by decide)) := hcuts _ (List.getElem_mem (by decide)) cid t 0 hgrid (by omega)
  dsimp only [summary, List.getElem_cons_succ, List.getElem_cons_zero] at hcf0 hcf1 hcf3 hcf4 hcf7 hcf8
  have hcut_b : cuts 193 (cid.x : ℤ) 0 = b :=
    extract_cut ht2 ht447 rfl hb_nn (by omega) hcf0 (holdsIn_pbin_and_elim hcf1).2
  have hcut_nbRaw : cuts 138 (cid.x : ℤ) 0 = nbRaw :=
    extract_cut ht8 ht429 rfl hnbRaw_nn (by omega) hcf3 (holdsIn_pbin_and_elim hcf4).2
  have hcut_h : cuts 195 (cid.x : ℤ) 0 = h :=
    extract_cut ht32 ht451 rfl hh_nn (by omega) hcf7 (holdsIn_pbin_and_elim hcf8).2
  exact {
    sec, rem, d, nbRaw, nb, bh, b, h
    hG_pos, hNN_pos, hcx_lt31, hcy0, hcz0, hHB_lt31
    hsec_eq := rfl, hrem_eq := rfl, hd_eq := rfl, hnbRaw_eq := rfl, hnb_eq := rfl
    hbh_eq := rfl, hb_eq := rfl, hh_eq := rfl
    hsec_rng := ⟨hsec_nn, hsec_le⟩, hrem_rng := ⟨hrem_nn, hrem_lt⟩, hd_rng := ⟨hd_lo, hd_hi⟩
    hnbRaw_rng := ⟨hnbRaw_nn, hnbRaw_lt⟩, hnb_rng := ⟨by omega, by omega⟩
    hbh_rng := ⟨hbh_nn, hbh_lt⟩, hb_rng := ⟨hb_nn, hb_lt⟩, hh_rng := ⟨hh_nn, hh_lt⟩
    hcase_lt, hcase_ge, hcut_b, hcut_nbRaw, hcut_h
  }

structure LptCore {cuts : CutVal} {cid : Dim3} (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (C : BwdCtx L M₀ sz)
    (env : Var → Option (Val 𝕜)) (S : LptSched L sz cuts cid) : Type where
  mMin      : ℤ
  hmMin_eq  : mMin = max 0 ((S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64)
  hmMin_rng : 0 ≤ mMin ∧ mMin < 2 ^ 16
  ht0       : evalInt env M₀ t0 = some (cid.x : ℤ)
  ht1       : evalInt env M₀ t1 = some (cid.x : ℤ)
  ht2       : evalInt env M₀ t2 = some S.b
  ht3       : evalInt env M₀ t3 = some 1
  ht5       : evalInt env M₀ t5 = some (sz.NM : ℤ)
  ht6       : evalInt env M₀ t6 = some (sz.NN : ℤ)
  ht7       : evalInt env M₀ t7 = some ((sz.NN : ℤ) - 1)
  ht8       : evalInt env M₀ t8 = some S.nbRaw
  ht11      : evalInt env M₀ t11 = some S.nbRaw
  ht14      : evalInt env M₀ t14 = some mMin
  ht32      : evalInt env M₀ t32 = some S.h
  ht33      : evalInt env M₀ t33 = some S.h
  ht39      : evalInt env M₀ t39 = some S.b
  ht40      : evalInt env M₀ t40 = some S.h
  ht47      : evalInt env M₀ t47 = some mMin
  ht48      : evalInt env M₀ t48 = some mMin
  ht190     : evalInt env M₀ t190 = some S.h
  ht192     : evalInt env M₀ t192 = some (S.h / (sz.G : ℤ))
  ht193     : evalInt env M₀ t193 = some (S.h / (sz.G : ℤ))
  ht194     : evalInt env M₀ t194 = some S.nb
  ht198     : evalInt env M₀ t198 = some (S.h / (sz.G : ℤ))
  ht201     : evalInt env M₀ t201 = some S.nbRaw
  ht16_imp  : HoldsIn env M₀ t16 → mMin < (sz.NM : ℤ)
  ht183_imp : HoldsIn env M₀ t183 → mMin < (sz.NM : ℤ)

def eval_lpt_core_env {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat}
    (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid)
    (env : Var → Option (Val 𝕜))
    (hvar_eq : ∀ v : Var, (∀ d, v ≠ .iter d) → v ≠ .boxElem → env v = cutThreadEnv cuts L cid t v) :
    LptCore L M₀ sz C env S := by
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
  have hp1268 : evalInt env M₀ (.var (.param 1268 .w32)) = some (sz.NN : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.param 1268 .w32) (fun _ h => nomatch h) (fun h => nomatch h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1268, C.hp1268_eq]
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
  have hb_rng := S.hb_rng; have hnbRaw_rng := S.hnbRaw_rng; have hnb_rng := S.hnb_rng; have hh_rng := S.hh_rng
  have ht0 : evalInt env M₀ t0 = some (cid.x : ℤ) := by structural_eval_dag
  have ht1 : evalInt env M₀ t1 = some (cid.x : ℤ) := by structural_eval_dag
  have ht2 : evalInt env M₀ t2 = some S.b := by
    rw [← S.hcut_b]; exact hcut_ev 193 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
  have ht8 : evalInt env M₀ t8 = some S.nbRaw := by
    rw [← S.hcut_nbRaw]; exact hcut_ev 138 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
  have ht32 : evalInt env M₀ t32 = some S.h := by
    rw [← S.hcut_h]; exact hcut_ev 195 .w32 t1 (.const 0) (cid.x : ℤ) 0 ht1 (evalInt_const env M₀ 0)
  have ht3 : evalInt env M₀ t3 = some 1 := by
    have ht2m : EvalMod 32 env M₀ t2 S.b := EvalMod.of_evalInt ht2 hb_rng.1 (by omega)
    have hlt := evalInt_setp_s_range (c := .lt) (w := .w32) ht2m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega))
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
    simp only [Cmp.eval, show ¬ (S.b < 0) by omega, decide_false, ite_false] at hlt
    rw [t3, evalInt, SymTerm.evalVal, evalVal_of_evalInt hlt]; rfl
  have ht5 : evalInt env M₀ t5 = some (sz.NM : ℤ) := by
    have : evalInt env M₀ t5 = some ((paramInt L 0 .w32 + 64 - 1) / 64) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht6 : evalInt env M₀ t6 = some (sz.NN : ℤ) := by structural_eval_dag
  have ht7 : evalInt env M₀ t7 = some ((sz.NN : ℤ) - 1) := by structural_eval_dag
  have ht11 : evalInt env M₀ t11 = some S.nbRaw := evalInt_s32_signed_of_nonneg ht8 hnbRaw_rng.1 (by omega)
  have ht33 : evalInt env M₀ t33 = some S.h := by structural_eval_dag
  have ht190 : evalInt env M₀ t190 = some S.h := evalInt_s32_signed_of_nonneg ht32 hh_rng.1 (by omega)
  have hnot8 : EvalMod 32 env M₀ (SymTerm.app1 (Fn1.iun IUn.not { basic := Basic.b, width := Width.w32 }) t8) (-S.nbRaw - 1) := by
    unfold EvalMod; rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht8]
    simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits]
  have ht194 : evalInt env M₀ t194 = some S.nb := by
    have hadd := EvalMod.add (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) hp1268 (by omega) (by omega)) hnot8
    unfold EvalMod at hadd; simp only [Width.bits] at hadd
    rw [t194, hadd]; congr 1
    rw [show (sz.NN : ℤ) + (-S.nbRaw - 1) = S.nb by rw [S.hnb_eq]; ring]
    exact Int.emod_eq_of_lt hnb_rng.1 (by omega)
  set mMin : ℤ := max 0 ((S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) / 64)
  have hmMin_rng : 0 ≤ mMin ∧ mMin < 2 ^ 16 := by
    dsimp only [mMin]; omega
  have ht14 : evalInt env M₀ t14 = some mMin := by
    have : evalInt env M₀ t14 = some (max 0 ((((sz.NN : ℤ) - 1 - S.nbRaw) * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - 0) / 64)) := by
      structural_eval_dag
    rw [this]; congr 1; dsimp only [mMin]; rw [S.hnb_eq]; omega
  have ht47 : evalInt env M₀ t47 = some mMin := by
    have ht9 : evalInt env M₀ t9 = some 0 := by
      rw [t9, evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht8]
      simp [Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ S.nbRaw) by omega]
    have hsel_eq : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.u, width := Width.w64 }) t9 (SymTerm.const 1)) = some 0 := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht9, evalVal_of_evalInt (evalInt_const env M₀ 1)]
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Cmp.eval, Width.bits]
    have hsel : evalInt env M₀ (SymTerm.app3 Fn3.selp
        (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.u, width := Width.w64 }) t9 (SymTerm.const 1)) t10 t8) = some S.nbRaw :=
      evalInt_selp_false hsel_eq ht8
    have ht4 : evalInt env M₀ t4 = some (paramInt L 0 .w32) := by structural_eval_dag
    have ht12 : evalInt env M₀ t12 = some (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by structural_eval_dag
    have ht45 : evalInt env M₀ t45 = some (((sz.NN : ℤ) - 1 - S.nbRaw) * 128) := by
      rw [t45]; exact evalInt_zbin_mul (evalInt_zbin_sub ht7 hsel) (evalInt_const env M₀ 128)
    have hadd := evalInt_zbin_add ht45 ht4
    have hsub1 := evalInt_zbin_sub hadd ht12
    have hsub2 := evalInt_zbin_sub hsub1 (evalInt_const env M₀ 0)
    have hdiv : evalInt env M₀ t46 = some ((((sz.NN : ℤ) - 1 - S.nbRaw) * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - 0) / 64) :=
      evalInt_zbin_ediv hsub2 (evalInt_const env M₀ 64)
    have hmx := evalInt_zbin_max (evalInt_const env M₀ 0) hdiv
    rw [t47, hmx]; congr 1; dsimp only [mMin]; rw [S.hnb_eq]; omega
  have ht39 : evalInt env M₀ t39 = some S.b := by structural_eval_dag
  have ht40 : evalInt env M₀ t40 = some S.h := by structural_eval_dag
  have ht48 : evalInt env M₀ t48 = some mMin := by structural_eval_dag
  have ht192 : evalInt env M₀ t192 = some (S.h / (sz.G : ℤ)) := by structural_eval_dag
  have hq_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
  have hq_lt31 : S.h / (sz.G : ℤ) < 2 ^ 31 := by
    have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self (sz.G : ℤ) hh_rng.1; omega
  have ht193 : evalInt env M₀ t193 = some (S.h / (sz.G : ℤ)) := by structural_eval_dag
  have ht198 : evalInt env M₀ t198 = some (S.h / (sz.G : ℤ)) := by
    have ht188 : evalInt env M₀ t188 = some 0 := by
      rw [t188, evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht32]
      simp [Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ S.h) by omega]
    have hsel_eq : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.u, width := Width.w64 }) t188 (SymTerm.const 1)) = some 0 := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht188, evalVal_of_evalInt (evalInt_const env M₀ 1)]
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Cmp.eval, Width.bits]
    have hsel : evalInt env M₀ (SymTerm.app3 Fn3.selp
        (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.u, width := Width.w64 }) t188 (SymTerm.const 1)) t189 t32) = some S.h :=
      evalInt_selp_false hsel_eq ht32
    have ht191 : evalInt env M₀ t191 = some (sz.G : ℤ) := by structural_eval_dag
    have hdiv : evalInt env M₀ (SymTerm.app2 (Fn2.zbin ZBin.ediv ZTy.int)
        (SymTerm.app3 Fn3.selp (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.u, width := Width.w64 }) t188 (SymTerm.const 1)) t189 t32)
        t191) = some (S.h / (sz.G : ℤ)) := evalInt_zbin_ediv hsel ht191
    have hmod32 : S.h / (sz.G : ℤ) % 4294967296 = S.h / (sz.G : ℤ) := Int.emod_eq_of_lt hq_nn (by omega)
    have hlt31 : ¬ ((2147483648 : ℤ) ≤ S.h / (sz.G : ℤ)) := by omega
    have hmod64 : S.h / (sz.G : ℤ) % 18446744073709551616 = S.h / (sz.G : ℤ) := Int.emod_eq_of_lt hq_nn (by omega)
    rw [t198, evalInt, SymTerm.evalVal, evalVal_of_evalInt hdiv]
    simp [Fn1.evalVal, Fn1.isData, Fn1.eval, toSigned, Width.bits, hmod32, hmod64, hlt31]
  have ht201 : evalInt env M₀ t201 = some S.nbRaw := by structural_eval_dag
  have ht15_ev : evalInt env M₀ t15 = some (if (sz.NM : ℤ) ≤ mMin then 1 else 0) := by
    have ht5m : EvalMod 32 env M₀ t5 (sz.NM : ℤ) := EvalMod.of_evalInt ht5 (by omega) (by omega)
    have ht14m : EvalMod 32 env M₀ t14 mMin := EvalMod.of_evalInt ht14 hmMin_rng.1 (by omega)
    simpa [t15, Cmp.eval] using evalInt_setp_s_range (c := .le) (w := .w32) ht5m ht14m
      (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
      (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
  have ht16_imp : HoldsIn env M₀ t16 → mMin < (sz.NM : ℤ) := by
    intro h16
    have hnot := (holdsIn_pbin_and_elim h16).2
    have hv := evalInt_pnot_ite ht15_ev
    rw [holdsIn_ite_iff hv] at hnot; omega
  have ht183_imp : HoldsIn env M₀ t183 → mMin < (sz.NM : ℤ) := by
    intro h183
    have hnot := (holdsIn_pbin_and_elim h183).2
    have hsel : evalInt env M₀ (SymTerm.app3 Fn3.selp t15 (SymTerm.const 1) (SymTerm.const 0)) =
        some (if (sz.NM : ℤ) ≤ mMin then 1 else 0) := by
      split_ifs with hle
      · rw [if_pos hle] at ht15_ev; exact evalInt_selp_true ht15_ev (evalInt_const env M₀ 1)
      · rw [if_neg hle] at ht15_ev; exact evalInt_selp_false ht15_ev (evalInt_const env M₀ 0)
    have hv := evalInt_pnot_ite hsel
    rw [holdsIn_ite_iff hv] at hnot; omega
  exact {
    mMin, hmMin_eq := rfl, hmMin_rng
    ht0, ht1, ht2, ht3, ht5, ht6, ht7, ht8, ht11, ht14, ht32, ht33, ht39, ht40, ht47, ht48
    ht190, ht192, ht193, ht194, ht198, ht201
    ht16_imp, ht183_imp
  }

def eval_lpt_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat}
    (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid)
    (loop : Option LoopSummary) (iter : Nat) (boxElems : Option Nat) (boxElem : Nat) :
    LptCore L M₀ sz C (cutIterBoxEnv cuts L cid t loop iter boxElems boxElem) S :=
  eval_lpt_core_env C S (cutIterBoxEnv cuts L cid t loop iter boxElems boxElem) (by
    intro v hni hnb
    simp only [cutIterBoxEnv, cutIterEnv]
    cases boxElems with
    | none =>
      cases loop with
      | none => rfl
      | some l => simp [boxEnvAt, LoopSummary.envAt, beq_iff_eq, hni l.depth]
    | some _ =>
      cases loop with
      | none => simp [boxEnvAt, LoopSummary.envAt, beq_iff_eq, hnb]
      | some l => simp [boxEnvAt, LoopSummary.envAt, beq_iff_eq, hni l.depth, hnb])

def eval_lpt_core_iter0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat}
    (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid) (iter : Nat) :
    LptCore L M₀ sz C (cutIter0Env cuts L cid t iter) S :=
  eval_lpt_core_env (t := t) C S (cutIter0Env cuts L cid t iter) (by
    intro v hni _hnb
    simp [cutIter0Env, beq_iff_eq, hni 0])

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.IterCutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.IterCutLineHoldsAt L M₀ cuts cl := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts cl hcl
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have hshape : ∀ cl' ∈ summary.cutLines,
      (cl'.width = .w32 ∧ cl'.call = t417 ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t419] ∧ cl'.rawHolds = [t420]) ∨
      (cl'.width = .w32 ∧ cl'.call = t421 ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t422] ∧ cl'.rawHolds = [t423]) ∨
      (cl'.width = .w32 ∧ cl'.call = t8   ∧ cl'.runs = t424 ∧ cl'.rawVals = [t425] ∧ cl'.rawHolds = [t430]) ∨
      (cl'.width = .w32 ∧ cl'.call = t431 ∧ cl'.runs = t424 ∧ cl'.rawVals = [t432] ∧ cl'.rawHolds = [t433]) ∨
      (cl'.width = .w32 ∧ cl'.call = t8   ∧ cl'.runs = t434 ∧ cl'.rawVals = [t435] ∧ cl'.rawHolds = [t437]) ∨
      (cl'.width = .w32 ∧ cl'.call = t431 ∧ cl'.runs = t434 ∧ cl'.rawVals = [t438] ∧ cl'.rawHolds = [t439]) ∨
      (cl'.width = .w32 ∧ cl'.call = t440 ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t441] ∧ cl'.rawHolds = [t442]) ∨
      (cl'.width = .w32 ∧ cl'.call = t2   ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t443] ∧ cl'.rawHolds = [t448]) ∨
      (cl'.width = .w32 ∧ cl'.call = t32  ∧ cl'.runs = SymTerm.const 1 ∧ cl'.rawVals = [t449] ∧ cl'.rawHolds = [t452]) ∨
      (cl'.width = .w32 ∧ cl'.call = t5   ∧ cl'.runs = t3   ∧ cl'.rawVals = [t455] ∧ cl'.rawHolds = [t457]) ∨
      (cl'.width = .w32 ∧ cl'.call = t14  ∧ cl'.runs = t3   ∧ cl'.rawVals = [t461] ∧ cl'.rawHolds = [t462]) ∨
      (cl'.width = .w32 ∧ cl'.call = t192 ∧ cl'.runs = t183 ∧ cl'.rawVals = [t478] ∧ cl'.rawHolds = [t480]) ∨
      (cl'.width = .w64 ∧ cl'.call = t101 ∧ cl'.runs = t16  ∧ cl'.rawVals = [t463] ∧
        cl'.rawHolds = [SymTerm.app2 (Fn2.pbin PBin.and) (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t464) (SymTerm.app2 (Fn2.zcmp Cmp.lt) t464 t466)]) ∨
      (cl'.width = .w32 ∧ cl'.call = t102 ∧ cl'.runs = t19  ∧ cl'.rawVals = [t468] ∧
        cl'.rawHolds = [SymTerm.app2 (Fn2.pbin PBin.and) (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t469) (SymTerm.app2 (Fn2.zcmp Cmp.le) t469 t470)]) ∨
      (cl'.width = .w32 ∧ cl'.call = t153 ∧ cl'.runs = t472 ∧ cl'.rawVals = [t473] ∧
        cl'.rawHolds = [SymTerm.app2 (Fn2.pbin PBin.and) (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t474) (SymTerm.app2 (Fn2.zcmp Cmp.le) t474 t475)]) ∨
      (cl'.width = .w32 ∧ cl'.call = t180 ∧ cl'.runs = t472 ∧ cl'.rawVals = [t476] ∧
        cl'.rawHolds = [SymTerm.app2 (Fn2.pbin PBin.and) (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t477) (SymTerm.app2 (Fn2.zcmp Cmp.le) t477 t470)]) ∨
      (cl'.width = .w64 ∧ cl'.call = t225 ∧ cl'.runs = t183 ∧ cl'.rawVals = [t481] ∧ cl'.rawHolds = [t486]) ∨
      (cl'.width = .w32 ∧ cl'.call = t226 ∧ cl'.runs = t183 ∧ cl'.rawVals = [t487] ∧ cl'.rawHolds = [t491]) := by
    dsimp only [summary]
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      eq_self_iff_true, true_and, and_true, true_or, or_true, and_self, implies_true]
  rcases cl with ⟨site, width, call, runs, rawVals, rawHolds⟩
  have hsh := hshape _ hcl
  dsimp only at hsh
  intro cid t iter hgrid hiter hruns
  set env := cutIter0Env cuts L cid t iter
  have S := extract_lpt_sched C hL hgrid hcuts
  set E := eval_lpt_core_iter0 (t := t) C S iter
  have hcx_ev : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv]
  have hit_var : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env]
  have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
  have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
  have hp16 : evalInt env M₀ (.var (.param 16 .w32)) = some (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_16, C.hp16_eq]
  have hp972 : evalInt env M₀ (.var (.param 972 .w32)) = some 0 := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_972, C.hp972_eq]
  have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
  have hp1100 : evalInt env M₀ (.var (.param 1100 .w32)) = some (sz.Hk : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1100, C.hp1100_eq]
  have hp1168 : evalInt env M₀ (.var (.param 1168 .w32)) = some (sz.G : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1168, C.hp1168_eq]
  have hp1172 : evalInt env M₀ (.var (.param 1172 .w32)) = some (paramInt L 1172 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1172]
  have hp1176 : evalInt env M₀ (.var (.param 1176 .w32)) = some (paramInt L 1176 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1176]
  have hp1200 : evalInt env M₀ (.var (.param 1200 .w32)) = some (sz.B : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1200, C.hp1200_eq]
  have hp1268 : evalInt env M₀ (.var (.param 1268 .w32)) = some (sz.NN : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1268, C.hp1268_eq]
  have hp1280 : evalInt env M₀ (.var (.param 1280 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1280, C.hp1280_eq]
  have hp1284 : evalInt env M₀ (.var (.param 1284 .w32)) = some (paramInt L 1284 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1284]
  have hp1288 : evalInt env M₀ (.var (.param 1288 .w32)) = some (paramInt L 1288 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1288]
  have hp1292 : evalInt env M₀ (.var (.param 1292 .w32)) = some (paramInt L 1292 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1292]
  have hp1296 : evalInt env M₀ (.var (.param 1296 .w32)) = some (paramInt L 1296 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1296]
  have hp1300 : evalInt env M₀ (.var (.param 1300 .w32)) = some (paramInt L 1300 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1300]
  have hp1304 : evalInt env M₀ (.var (.param 1304 .w32)) = some (paramInt L 1304 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1304]
  have hp1308 : evalInt env M₀ (.var (.param 1308 .w32)) = some (paramInt L 1308 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1308]
  have hp1312 : evalInt env M₀ (.var (.param 1312 .w32)) = some (paramInt L 1312 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1312]
  have hp1316 : evalInt env M₀ (.var (.param 1316 .w32)) = some (paramInt L 1316 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1316]
  have hp1320 : evalInt env M₀ (.var (.param 1320 .w32)) = some (paramInt L 1320 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1320]
  have hp1324 : evalInt env M₀ (.var (.param 1324 .w32)) = some (paramInt L 1324 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1324]
  have hp1328 : evalInt env M₀ (.var (.param 1328 .w32)) = some (paramInt L 1328 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1328]
  have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos; have hG_pos := S.hG_pos; have hNN_pos := S.hNN_pos
  have hH_pos : 0 < ((sz.Hk * sz.G : ℕ) : ℤ) := by
    have : 0 < sz.Hk * sz.G := Nat.mul_pos hHk_pos hG_pos; exact_mod_cast this
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31; have hG_lt31 := C.hG_lt31; have hHB_lt31 := S.hHB_lt31
  have hHk_lt31 : (sz.Hk : ℤ) < 2 ^ 31 := by
    have : sz.Hk * 1 ≤ sz.Hk * sz.G := Nat.mul_le_mul_left sz.Hk hG_pos; omega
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
  have hNM_pos : 1 ≤ (sz.NM : ℤ) := by omega
  have hNN_lt31 : (sz.NN : ℤ) < 2 ^ 31 := by omega
  have hNM_BH_le : (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) ≤ 2 ^ 31 := by exact_mod_cast C.hNM_B_H_le
  have hNN_BHk_le : (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31 := by exact_mod_cast C.hNN_B_Hk_le
  have hsec_rng := S.hsec_rng; have hrem_rng := S.hrem_rng; have hd_rng := S.hd_rng
  have hnbRaw_rng := S.hnbRaw_rng; have hnb_rng := S.hnb_rng
  have hbh_rng := S.hbh_rng; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
  have ht416 : evalInt env M₀ t416 = some (paramInt L 1304 .w32) := by structural_eval_dag
  have ht417 : evalInt env M₀ t417 = some S.sec := by rw [S.hsec_eq]; structural_eval_dag
  have ht421 : evalInt env M₀ t421 = some S.rem := by rw [S.hrem_eq]; structural_eval_dag
  have ht6   : evalInt env M₀ t6   = some (sz.NN : ℤ) := E.ht6
  have ht427 : evalInt env M₀ t427 = some (paramInt L 1292 .w32) := by structural_eval_dag
  have ht428 : evalInt env M₀ t428 = some S.d := by
    have hq_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1328 .w32))) =
        some (paramInt L 1328 .w32) := by structural_eval_dag
    have hr_ev : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64) (.var (.param 1316 .w32))) =
        some (paramInt L 1316 .w32) := by structural_eval_dag
    have hcmp := evalInt_zcmp (c := .lt) ht417 hq_ev
    simp only [Cmp.eval, decide_eq_true_eq] at hcmp
    rw [S.hd_eq]; dsimp only [t428]
    split_ifs with hlt
    · rw [if_pos hlt] at hcmp; exact evalInt_selp_true hcmp ht427
    · rw [if_neg hlt] at hcmp; exact evalInt_selp_false hcmp hr_ev
  have ht429 : evalInt env M₀ t429 = some S.nbRaw := by rw [S.hnbRaw_eq]; structural_eval_dag
  have ht431 : evalInt env M₀ t431 = some (S.nbRaw * S.d) := by structural_eval_dag
  have ht440 : evalInt env M₀ t440 = some S.bh := by rw [S.hbh_eq]; structural_eval_dag
  have ht445 : evalInt env M₀ t445 = some (sz.B : ℤ) := by structural_eval_dag
  have ht446 : evalInt env M₀ t446 = some ((sz.Hk * sz.G : ℕ) : ℤ) := by structural_eval_dag
  have ht447 : evalInt env M₀ t447 = some S.b := by rw [S.hb_eq]; structural_eval_dag
  have ht451 : evalInt env M₀ t451 = some S.h := by rw [S.hh_eq]; structural_eval_dag
  have ht424_ev : evalInt env M₀ t424 = some (if S.sec < paramInt L 1328 .w32 then 1 else 0) := by
    have hsec_m : EvalMod 32 env M₀ t417 S.sec := EvalMod.of_evalInt ht417 hsec_rng.1 (by omega)
    have hq_m : EvalMod 32 env M₀ (.var (.param 1328 .w32)) (paramInt L 1328 .w32) :=
      EvalMod.of_evalInt hp1328 hq_nn (by omega)
    simpa [t424, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hsec_m hq_m
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have ht449_ev : evalInt env M₀ t449 = some S.h := by
    have ht2_ev : evalInt env M₀ t2 = some S.b := E.ht2
    have hmul : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 })
        (.var (.param 1280 .w32)) t2) (((sz.Hk * sz.G : ℕ) : ℤ) * S.b) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1280 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht2_ev hb_rng.1 (by omega)))
    have hsub := EvalMod.sub (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht440 hbh_rng.1 (by omega)) hmul
    unfold EvalMod at hsub; simp only [Width.bits] at hsub
    rw [t449, hsub]; congr 1
    have hbh_dec : S.bh - ((sz.Hk * sz.G : ℕ) : ℤ) * S.b = S.h := by
      rw [S.hb_eq, S.hh_eq]
      have := Int.mul_ediv_add_emod S.bh ((sz.Hk * sz.G : ℕ) : ℤ)
      linarith
    rw [hbh_dec]; exact Int.emod_eq_of_lt hh_rng.1 (by omega)
  rcases hsh with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · -- S0: t417 = cid.x / L2M
    have ht419 : evalInt env M₀ t419 = some S.sec := by
      rw [S.hsec_eq]
      exact evalInt_fastDivmod_quot hp1304 hp1308 hp1312 hcx_ev hL2M_pos hL2M_lt31
        C.hp1308_rng.1 C.hp1308_rng.2 C.hp1312_nn C.hfd_l2M_s (Int.natCast_nonneg _) hcx_lt31 C.hfd_l2M
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.sec, ht419, hsec_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht419 hsec_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t420, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht417)).mpr rfl
  · -- S1: t421 = cid.x % L2M
    have ht422 : evalInt env M₀ t422 = some S.rem := by
      have hmul : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 })
          (.var (.param 1304 .w32)) t417) (paramInt L 1304 .w32 * S.sec) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1304 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht417 hsec_rng.1 (by omega)))
      have hsub := EvalMod.sub (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) hcx_ev (Int.natCast_nonneg _) (by omega)) hmul
      unfold EvalMod at hsub; simp only [Width.bits] at hsub
      rw [t422, hsub]; congr 1
      have hdec : (cid.x : ℤ) - paramInt L 1304 .w32 * S.sec = S.rem := by
        rw [S.hsec_eq, S.hrem_eq]
        have := Int.mul_ediv_add_emod (cid.x : ℤ) (paramInt L 1304 .w32); linarith
      rw [hdec]; exact Int.emod_eq_of_lt hrem_rng.1 (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.rem, ht422, hrem_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht422 hrem_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t423, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht421)).mpr rfl
  · -- S2: t8 = nbRaw (sec < q)
    have hlt : S.sec < paramInt L 1328 .w32 := (holdsIn_ite_iff ht424_ev).mp hruns
    have hd_l2m : S.d = paramInt L 1292 .w32 := by rw [S.hd_eq, if_pos hlt]
    have ht425 : evalInt env M₀ t425 = some S.nbRaw := by
      rw [S.hnbRaw_eq, hd_l2m]
      exact evalInt_fastDivmod_quot hp1292 hp1296 hp1300 ht421 (by omega) hL2m_lt31
        C.hp1296_rng.1 C.hp1296_rng.2 C.hp1300_nn C.hfd_l2m_s hrem_rng.1 (by omega) C.hfd_l2m
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nbRaw, ht425, hnbRaw_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t426 = some S.nbRaw := evalInt_s32_signed_of_nonneg ht425 hnbRaw_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t426) = some 1 := by
        simpa [Cmp.eval, hnbRaw_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t426 t6) = some 1 := by
        simpa [Cmp.eval, hnbRaw_rng.2] using evalInt_zcmp (c := .lt) hs ht6
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t426 t429) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht429
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S3: t431 = nbRaw * d (sec < q)
    have hlt : S.sec < paramInt L 1328 .w32 := (holdsIn_ite_iff ht424_ev).mp hruns
    have hd_l2m : S.d = paramInt L 1292 .w32 := by rw [S.hd_eq, if_pos hlt]
    have hprod_nn : 0 ≤ S.nbRaw * S.d := mul_nonneg hnbRaw_rng.1 (by omega)
    have hprod_le : S.nbRaw * S.d ≤ S.rem := by
      have h1 : S.d * (S.rem / S.d) + S.rem % S.d = S.rem := Int.mul_ediv_add_emod S.rem S.d
      have h2 : 0 ≤ S.rem % S.d := Int.emod_nonneg S.rem (by omega)
      rw [S.hnbRaw_eq]; nlinarith
    have ht432 : evalInt env M₀ t432 = some (S.nbRaw * S.d) := by
      have ht8_ev : evalInt env M₀ t8 = some S.nbRaw := E.ht8
      have hmul : EvalMod 32 env M₀ t432 (paramInt L 1292 .w32 * S.nbRaw) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1292 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht8_ev hnbRaw_rng.1 (by omega)))
      unfold EvalMod at hmul
      rw [hmul]; congr 1
      rw [show paramInt L 1292 .w32 * S.nbRaw = S.nbRaw * S.d by rw [hd_l2m]; ring]
      exact Int.emod_eq_of_lt hprod_nn (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nbRaw * S.d, ht432, hprod_nn, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht432 hprod_nn (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t433, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht431)).mpr rfl
  · -- S4: t8 = nbRaw (¬ sec < q)
    have hnot : ¬ (S.sec < paramInt L 1328 .w32) := (holdsIn_ite_iff (evalInt_pnot_ite ht424_ev)).mp hruns
    have hd_l2r : S.d = paramInt L 1316 .w32 := by rw [S.hd_eq, if_neg hnot]
    have ht435 : evalInt env M₀ t435 = some S.nbRaw := by
      rw [S.hnbRaw_eq, hd_l2r]
      exact evalInt_fastDivmod_quot hp1316 hp1320 hp1324 ht421 (by omega) hp1316_lt31
        C.hp1320_rng.1 C.hp1320_rng.2 C.hp1324_nn C.hfd_l2r_s hrem_rng.1 (by omega) C.hfd_l2r
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nbRaw, ht435, hnbRaw_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t436 = some S.nbRaw := evalInt_s32_signed_of_nonneg ht435 hnbRaw_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t436) = some 1 := by
        simpa [Cmp.eval, hnbRaw_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t436 t6) = some 1 := by
        simpa [Cmp.eval, hnbRaw_rng.2] using evalInt_zcmp (c := .lt) hs ht6
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t436 t429) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht429
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S5: t431 = nbRaw * d (¬ sec < q)
    have hnot : ¬ (S.sec < paramInt L 1328 .w32) := (holdsIn_ite_iff (evalInt_pnot_ite ht424_ev)).mp hruns
    have hd_l2r : S.d = paramInt L 1316 .w32 := by rw [S.hd_eq, if_neg hnot]
    have hprod_nn : 0 ≤ S.nbRaw * S.d := mul_nonneg hnbRaw_rng.1 (by omega)
    have hprod_le : S.nbRaw * S.d ≤ S.rem := by
      have h1 : S.d * (S.rem / S.d) + S.rem % S.d = S.rem := Int.mul_ediv_add_emod S.rem S.d
      have h2 : 0 ≤ S.rem % S.d := Int.emod_nonneg S.rem (by omega)
      rw [S.hnbRaw_eq]; nlinarith
    have ht438 : evalInt env M₀ t438 = some (S.nbRaw * S.d) := by
      have ht8_ev : evalInt env M₀ t8 = some S.nbRaw := E.ht8
      have hmul : EvalMod 32 env M₀ t438 (paramInt L 1316 .w32 * S.nbRaw) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1316 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht8_ev hnbRaw_rng.1 (by omega)))
      unfold EvalMod at hmul
      rw [hmul]; congr 1
      rw [show paramInt L 1316 .w32 * S.nbRaw = S.nbRaw * S.d by rw [hd_l2r]; ring]
      exact Int.emod_eq_of_lt hprod_nn (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.nbRaw * S.d, ht438, hprod_nn, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht438 hprod_nn (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t439, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht431)).mpr rfl
  · -- S6: t440 = bh = sec * L2m + rem % d
    have hrm_eq : S.rem - S.nbRaw * S.d = S.rem % S.d := by
      rw [S.hnbRaw_eq]; have := Int.mul_ediv_add_emod S.rem S.d; linarith
    have hsub_ev : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t421 t431) =
        some (S.rem % S.d) := by
      have hsub := EvalMod.sub (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) ht421 hrem_rng.1 (by omega))
        (EvalMod.of_evalInt (w := 32) ht431 (mul_nonneg hnbRaw_rng.1 (by omega)) (by
          have h1 : S.d * (S.rem / S.d) + S.rem % S.d = S.rem := Int.mul_ediv_add_emod S.rem S.d
          have h2 : 0 ≤ S.rem % S.d := Int.emod_nonneg S.rem (by omega)
          rw [S.hnbRaw_eq]; nlinarith))
      unfold EvalMod at hsub; simp only [Width.bits] at hsub
      rw [hsub]; congr 1; rw [hrm_eq]
      exact Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega)) (by
        have := Int.emod_lt_of_pos S.rem (by omega : 0 < S.d); omega)
    have ht441 : evalInt env M₀ t441 = some S.bh := by
      have hmad := EvalCong.madLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1292 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht417 hsec_rng.1 (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hsub_ev (Int.emod_nonneg _ (by omega)) (by
          have := Int.emod_lt_of_pos S.rem (by omega : 0 < S.d); omega)))
      unfold EvalMod at hmad; simp only [Width.bits] at hmad
      rw [t441, hmad]; congr 1
      rw [show paramInt L 1292 .w32 * S.sec + S.rem % S.d = S.bh by rw [S.hbh_eq]; ring]
      exact Int.emod_eq_of_lt hbh_rng.1 (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.bh, ht441, hbh_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht441 hbh_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t442, Cmp.eval] using evalInt_zcmp (c := .eq) hs ht440)).mpr rfl
  · -- S7: t2 = b = bh / H
    have ht443 : evalInt env M₀ t443 = some S.b := by
      rw [S.hb_eq]
      exact evalInt_fastDivmod_quot hp1280 hp1284 hp1288 ht440 hH_pos hH_lt31
        C.hp1284_rng.1 C.hp1284_rng.2 C.hp1288_nn C.hfd_head_s hbh_rng.1 (by omega) C.hfd_head
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.b, ht443, hb_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t444 = some S.b := evalInt_s32_signed_of_nonneg ht443 hb_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t444) = some 1 := by
        simpa [Cmp.eval, hb_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t444 t445) = some 1 := by
        simpa [Cmp.eval, hb_rng.2] using evalInt_zcmp (c := .lt) hs ht445
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t444 t447) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht447
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S8: t32 = h = bh % H
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.h, ht449_ev, hh_rng.1, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t450 = some S.h := evalInt_s32_signed_of_nonneg ht449_ev hh_rng.1 (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t450) = some 1 := by
        simpa [Cmp.eval, hh_rng.1] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t450 t446) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hh_rng.2] using evalInt_zcmp (c := .lt) hs ht446
      have hc3 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t450 t451) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs ht451
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · -- S9: t5 = NM = (seqlen_q + 63) / 64
    have ht453m : EvalMod 32 env M₀ t453 (paramInt L 0 .w32 + 63) :=
      EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) hp0 (by omega) (by omega))
        (EvalMod.const 32 env M₀ (z := 63) (by omega) (by omega))
    have ht455 : evalInt env M₀ t455 = some (sz.NM : ℤ) := by
      rw [hNM]; exact evalInt_sdiv64_nonneg ht453m (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨(sz.NM : ℤ), ht455, Int.natCast_nonneg _, by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t456 = some (sz.NM : ℤ) :=
        evalInt_s32_signed_of_nonneg ht455 (Int.natCast_nonneg _) (by omega)
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t456) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t456 t5) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs E.ht5
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · -- S10: t14 = mMin = max 0 ((nb * 128 + seqlen_q - seqlen_k) / 64)
    have hmMin_lt := E.hmMin_rng.2
    have ht329m : EvalMod 32 env M₀ t329 (S.nb * 128) := by
      have ht194_ev : evalInt env M₀ t194 = some S.nb := E.ht194
      have h329 : evalInt env M₀ t329 = some (S.nb * 128) := by structural_eval_dag
      exact EvalMod.of_evalInt (w := 32) h329 (by omega) (by omega)
    have ht459m : EvalMod 32 env M₀ t459 (S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ)) := by
      have h1 := EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) hp0 (by omega) (by omega)) ht329m
      have h2 := EvalMod.sub (t := { basic := .s, width := .w32 }) h1
        (EvalMod.of_evalInt (w := 32) hp16 (by omega) (by omega))
      have h3 := EvalMod.sub (t := { basic := .s, width := .w32 }) h2
        (EvalMod.of_evalInt (w := 32) hp972 (by omega) (by omega))
      simpa [t459, t458, Width.bits, show paramInt L 0 .w32 + S.nb * 128 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - 0 =
        S.nb * 128 + paramInt L 0 .w32 - (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) by ring] using h3
    have ht461 : evalInt env M₀ t461 = some E.mMin := by
      rw [E.hmMin_eq]
      exact evalInt_sdiv64_max0 ht459m (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨E.mMin, ht461, E.hmMin_rng.1, by simp only [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs := evalInt_s32_signed_of_nonneg ht461 E.hmMin_rng.1 (by omega)
      exact (holdsIn_iff_evalInt (by simpa [t462, Cmp.eval] using evalInt_zcmp (c := .eq) hs E.ht14)).mpr rfl
  · -- S11 (epilogue): t192 = h / G
    have hq_nn' : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
    have hq_lt31' : S.h / (sz.G : ℤ) < 2 ^ 31 := by
      have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self (sz.G : ℤ) hh_rng.1; omega
    have ht478 : evalInt env M₀ t478 = some (S.h / (sz.G : ℤ)) :=
      evalInt_fastDivmod_quot hp1168 hp1172 hp1176 E.ht32 (by omega) hG_lt31
        C.hp1172_rng.1 C.hp1172_rng.2 C.hp1176_nn C.hfd_ep_s hh_rng.1 (by omega) C.hfd_ep
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.h / (sz.G : ℤ), ht478, hq_nn', by simp [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hs : evalInt env M₀ t479 = some (S.h / (sz.G : ℤ)) :=
        evalInt_s32_signed_of_nonneg ht478 hq_nn' hq_lt31'
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t479) = some 1 := by
        simpa [Cmp.eval, hq_nn'] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t479 t192) = some 1 := by
        simpa [Cmp.eval] using evalInt_zcmp (c := .eq) hs E.ht192
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · -- S12 (site 2039): t101 = S.h + H * S.b
    have hBH_le : (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) ≤ 2 ^ 31 := by nlinarith
    have hprod_lt : ((sz.Hk * sz.G : ℕ) : ℤ) * S.b < 2 ^ 31 := by nlinarith
    have hval_nn : 0 ≤ S.h + ((sz.Hk * sz.G : ℕ) : ℤ) * S.b := by nlinarith
    have hval_lt : S.h + ((sz.Hk * sz.G : ℕ) : ℤ) * S.b < (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by nlinarith
    have ht463 : evalInt env M₀ t463 = some (S.h + ((sz.Hk * sz.G : ℕ) : ℤ) * S.b) := by
      have ht2_ev : evalInt env M₀ t2 = some S.b := E.ht2
      have ht33_ev : evalInt env M₀ t33 = some S.h := E.ht33
      have hmulm : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 8 .w32)) t2)
          (((sz.Hk * sz.G : ℕ) : ℤ) * S.b) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp8 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht2_ev hb_rng.1 (by omega)))
      have hmul : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 8 .w32)) t2) =
          some (((sz.Hk * sz.G : ℕ) : ℤ) * S.b) := by
        unfold EvalMod at hmulm; rw [hmulm]; congr 1
        exact Int.emod_eq_of_lt (by nlinarith) (by omega)
      have hcvt : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64)
          (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 8 .w32)) t2)) =
          some (((sz.Hk * sz.G : ℕ) : ℤ) * S.b) := by
        have hmod32 : ((sz.Hk * sz.G : ℕ) : ℤ) * S.b % 4294967296 = ((sz.Hk * sz.G : ℕ) : ℤ) * S.b := Int.emod_eq_of_lt (by nlinarith) (by omega)
        have hlt31 : ¬ ((2147483648 : ℤ) ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * S.b) := by omega
        have hmod64 : ((sz.Hk * sz.G : ℕ) : ℤ) * S.b % 18446744073709551616 = ((sz.Hk * sz.G : ℕ) : ℤ) * S.b := Int.emod_eq_of_lt (by nlinarith) (by omega)
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hmul]
        simp [-Int.natCast_mul, -Nat.cast_mul, Fn1.evalVal, Fn1.isData, Fn1.eval, toSigned, Width.bits, hmod32, hlt31, hmod64]
      have hadd := EvalMod.add (t := { basic := .s, width := .w64 })
        (EvalMod.of_evalInt (w := 64) ht33_ev hh_rng.1 (by omega))
        (EvalMod.of_evalInt (w := 64) hcvt (by nlinarith) (by omega))
      unfold EvalMod at hadd; simp only [Width.bits] at hadd; rw [t463, hadd]; congr 1
      exact Int.emod_eq_of_lt hval_nn (by omega)
    have ht464 : evalInt env M₀ t464 = some (S.h + ((sz.Hk * sz.G : ℕ) : ℤ) * S.b) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 9223372036854775808) t463) = some 0 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, show ¬ ((9223372036854775808 : ℤ) ≤ S.h + ((sz.Hk * sz.G : ℕ) : ℤ) * S.b) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 9223372036854775808) ht463
      exact evalInt_selp_false hcond ht463
    have ht466 : evalInt env M₀ t466 = some ((sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ)) := by structural_eval_dag
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨S.h + ((sz.Hk * sz.G : ℕ) : ℤ) * S.b, ht463, hval_nn, by simp only [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t464) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_nn] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht464
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t464 t466) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_lt] using evalInt_zcmp (c := .lt) ht464 ht466
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · -- S13 (site 2068): t102 = (H * B) * mMin (runs = t19)
    have hm_lt : E.mMin < (sz.NM : ℤ) := E.ht16_imp (holdsIn_pbin_and_elim hruns).1
    have hHB_nn : 0 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := mul_nonneg (by omega) (by omega)
    have hval_nn : 0 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * E.mMin := mul_nonneg hHB_nn E.hmMin_rng.1
    have hval_le : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * E.mMin ≤ ((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by
      have h1 : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * E.mMin ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * ((sz.NM : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by omega) hHB_nn
      linarith
    have hval_lt31 : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * E.mMin < 2 ^ 31 := by
      have hHB_pos : 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by nlinarith
      nlinarith
    have h467m : EvalMod 32 env M₀ t467 (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp8 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp992 (by omega) (by omega)))
    have ht14_ev : evalInt env M₀ t14 = some E.mMin := E.ht14
    have h468m : EvalMod 32 env M₀ t468 ((((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) * E.mMin) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod h467m)
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht14_ev E.hmMin_rng.1 (by have := E.hmMin_rng.2; omega)))
    have ht468 : evalInt env M₀ t468 = some (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * E.mMin) := by
      unfold EvalMod at h468m; rw [h468m]; congr 1
      exact Int.emod_eq_of_lt hval_nn (by omega)
    have ht469 : evalInt env M₀ t469 = some (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * E.mMin) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) t468) = some 0 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * E.mMin) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht468
      exact evalInt_selp_false hcond ht468
    have ht5_ev : evalInt env M₀ t5 = some (sz.NM : ℤ) := E.ht5
    have ht470 : evalInt env M₀ t470 = some (((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by
      structural_eval_dag
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * E.mMin, ht468, hval_nn, by simp only [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t469) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_nn] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht469
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) t469 t470) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_le] using evalInt_zcmp (c := .le) ht469 ht470
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · -- S14 (site 2139): t153 = (H * B) * t111 (runs = t472)
    have hmMin_nn := E.hmMin_rng.1; have hmMin_lt := E.hmMin_rng.2
    have h472 := holdsIn_pbin_and_elim hruns
    have ht106 := holdsIn_pbin_and_elim h472.1
    have hm_lt : E.mMin < (sz.NM : ℤ) := E.ht16_imp ht106.1
    have ht5_ev : evalInt env M₀ t5 = some (sz.NM : ℤ) := E.ht5
    have ht14_ev : evalInt env M₀ t14 = some E.mMin := E.ht14
    have ht105 : evalInt env M₀ t105 = some (E.mMin + 1) := by structural_eval_dag
    have hm_ge2 : E.mMin + 2 ≤ (sz.NM : ℤ) := by
      have hne_hold := ht106.2
      have heq_ev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t5 t105) =
          some (if (sz.NM : ℤ) = E.mMin + 1 then 1 else 0) := by
        simpa [Cmp.eval] using evalInt_setp_eq_mod (bas := .s) (w := .w32)
          (EvalMod.of_evalInt (w := 32) ht5_ev (by omega) (by omega))
          (EvalMod.of_evalInt (w := 32) ht105 (by omega) (by omega))
          (by omega) (by simp [Width.bits]; omega) (by omega) (by simp [Width.bits]; omega)
      have hv := evalInt_pnot_ite heq_ev
      rw [holdsIn_ite_iff hv] at hne_hold; omega
    set mStart : ℤ := E.mMin + ((sz.NM : ℤ) - E.mMin) % 2
    have hmStart_rng : E.mMin ≤ mStart ∧ mStart + 2 ≤ (sz.NM : ℤ) ∧ ((sz.NM : ℤ) - mStart) % 2 = 0 := by
      dsimp only [mStart]; omega
    have ht17_ev : evalInt env M₀ t17 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) := by
      have hsub : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t14) =
          some ((sz.NM : ℤ) - E.mMin) := by structural_eval_dag
      have hand : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 })
          (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t14) (SymTerm.const 1)) =
          some (((sz.NM : ℤ) - E.mMin) % 2) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hsub, evalVal_of_evalInt (evalInt_const env M₀ 1)]
        simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ite_false,
          Fn2.eval, ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]
        have hmod : ((sz.NM : ℤ) - E.mMin) % 2 ^ 32 = (sz.NM : ℤ) - E.mMin := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]
        have h1 : (1 : ℤ) % 2 ^ 32 = 1 := by norm_num
        rw [h1, show ((1 : ℤ).toNat) = 1 from rfl, Nat.and_one_is_mod]
        have hcast : ((((sz.NM : ℤ) - E.mMin).toNat % 2 : ℕ) : ℤ) = ((sz.NM : ℤ) - E.mMin) % 2 := by omega
        rw [hcast]; exact Int.emod_eq_of_lt (by omega) (by omega)
      simpa [t17, Cmp.eval] using evalInt_setp_eq_mod (bas := .b) (w := .w32)
        (EvalMod.of_evalInt (w := 32) hand (by omega) (by omega))
        (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega))
        (by omega) (by simp [Width.bits]; omega) (by omega) (by simp [Width.bits])
    have ht18_ev : evalInt env M₀ t18 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) := by
      rw [t18, evalInt, SymTerm.evalVal, evalVal_of_evalInt ht17_ev, evalVal_of_evalInt (evalInt_const env M₀ 0)]
      split_ifs <;> simp [Fn2.evalVal, Fn2.isData, Fn2.eval]
    have ht109 : evalInt env M₀ t109 = some mStart := by
      have hnot := evalInt_pnot_ite ht18_ev
      dsimp only [t109, mStart]
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_neg (by omega)] at hnot
        rw [evalInt_selp_false hnot ht105, hodd]
      · rw [if_pos hodd] at hnot
        have hev : ((sz.NM : ℤ) - E.mMin) % 2 = 0 := by omega
        rw [evalInt_selp_true hnot ht14_ev, hev, add_zero]
    have ht120 : evalInt env M₀ t120 = some (mStart + 2) := by structural_eval_dag
    have ht121 : evalInt env M₀ t121 = some ((sz.NM : ℤ) - (mStart + 2) + 1) := by structural_eval_dag
    have hdiv_eq : ((sz.NM : ℤ) - (mStart + 2) + 1) / 2 = ((sz.NM : ℤ) - mStart - 2) / 2 := by omega
    have ht122 : evalInt env M₀ t122 = some (((sz.NM : ℤ) - mStart - 2) / 2) := by
      have hdiv : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.s, width := Width.w64 }) t121 (SymTerm.const 2)) =
          some (((sz.NM : ℤ) - (mStart + 2) + 1) / 2) := by structural_eval_dag
      rw [t122, evalInt, SymTerm.evalVal, evalVal_of_evalInt (evalInt_const env M₀ 0), evalVal_of_evalInt hdiv]
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, toSigned, IBin.eval, Width.bits, hdiv_eq]
      split_ifs <;> omega
    have ht123 : evalInt env M₀ t123 = some (((sz.NM : ℤ) - mStart) / 2) := by
      have : evalInt env M₀ t123 = some ((((sz.NM : ℤ) - mStart - 2) / 2) + 1) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hiter_lt : (iter : ℤ) < ((sz.NM : ℤ) - mStart) / 2 := by
      have hlt_hold := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim h472.2).2).2
      have hlt_ev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w64 }) (.var (.iter 0)) t123) =
          some (if (iter : ℤ) < ((sz.NM : ℤ) - mStart) / 2 then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hit_var, evalVal_of_evalInt ht123]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      rw [holdsIn_ite_iff hlt_ev] at hlt_hold; exact hlt_hold
    have hmIt_le : mStart + 2 * (iter : ℤ) ≤ (sz.NM : ℤ) - 2 := by omega
    have ht111 : evalInt env M₀ t111 = some (mStart + 2 * (iter : ℤ)) := by
      have ht108_ev : evalInt env M₀ t108 = some (if (1 : ℤ) ≤ (iter : ℤ) then 1 else 0) := by
        rw [t108, evalInt, SymTerm.evalVal, evalVal_of_evalInt hit_var, evalVal_of_evalInt (evalInt_const env M₀ 1)]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq, ge_iff_le]
      by_cases h1 : (1 : ℤ) ≤ (iter : ℤ)
      · rw [if_pos h1] at ht108_ev
        have hsub1 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.u, width := Width.w64 }) (.var (.iter 0)) (SymTerm.const 1)) =
            some ((iter : ℤ) - 1) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.u, width := Width.w64 }) (.var (.iter 0)) (SymTerm.const 1)) =
              some (((iter : ℤ) - 1) % 2 ^ 64) := by structural_eval_dag
          rw [this]; congr 1; omega
        have ht110_ev : evalInt env M₀ t110 = some (((iter : ℤ) - 1) * 2) := by
          have hmul : EvalMod 32 env M₀ t110 (((iter : ℤ) - 1) * 2) :=
            EvalCong.mulLo (t := { basic := .s, width := .w32 })
              (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hsub1 (by omega) (by omega)))
              (EvalCong.of_evalMod (EvalMod.const 32 env M₀ (z := 2) (by omega) (by omega)))
          unfold EvalMod at hmul; rw [hmul]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 })
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t109 t110) (SymTerm.const 2)) =
            some (mStart + 2 * (iter : ℤ)) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 })
              (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t109 t110) (SymTerm.const 2)) =
              some (mStart + ((iter : ℤ) - 1) * 2 + 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_true ht108_ev hbr
      · rw [if_neg h1] at ht108_ev
        have : (iter : ℤ) = 0 := by omega
        rw [this, mul_zero, add_zero]
        exact evalInt_selp_false ht108_ev ht109
    have hHB_nn : 0 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := mul_nonneg (by omega) (by omega)
    have hval_nn : 0 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (mStart + 2 * (iter : ℤ)) := mul_nonneg hHB_nn (by omega)
    have hval_le : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (mStart + 2 * (iter : ℤ)) ≤ ((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by
      have h1 : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (mStart + 2 * (iter : ℤ)) ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * ((sz.NM : ℤ) - 2) :=
        mul_le_mul_of_nonneg_left hmIt_le hHB_nn
      linarith
    have hval_lt31 : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (mStart + 2 * (iter : ℤ)) < 2 ^ 31 := by
      have hHB_pos : 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by nlinarith
      nlinarith
    have h467m : EvalMod 32 env M₀ t467 (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp8 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp992 (by omega) (by omega)))
    have h473m : EvalMod 32 env M₀ t473 ((((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) * (mStart + 2 * (iter : ℤ))) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod h467m)
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht111 (by omega) (by omega)))
    have ht473 : evalInt env M₀ t473 = some (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (mStart + 2 * (iter : ℤ))) := by
      unfold EvalMod at h473m; rw [h473m]; congr 1
      exact Int.emod_eq_of_lt hval_nn (by omega)
    have ht474 : evalInt env M₀ t474 = some (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (mStart + 2 * (iter : ℤ))) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) t473) = some 0 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (mStart + 2 * (iter : ℤ))) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht473
      exact evalInt_selp_false hcond ht473
    have ht475 : evalInt env M₀ t475 = some (((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) * (mStart + 2 * (iter : ℤ)), ht473, hval_nn, by simp only [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t474) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_nn] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht474
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) t474 t475) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_le] using evalInt_zcmp (c := .le) ht474 ht475
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · -- S15 (site 2199): t180 = t153 + H * B (runs = t472)
    have ht5_ev : evalInt env M₀ t5 = some (sz.NM : ℤ) := E.ht5
    have ht475 : evalInt env M₀ t475 = some (((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    have ht470 : evalInt env M₀ t470 = some (((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    have hcf14 : HoldsIn env M₀ (summary.cutFacts[14]'(by decide)) :=
      hcuts _ (List.getElem_mem (by decide)) cid t iter hgrid hiter
    have hcf15 : HoldsIn env M₀ (summary.cutFacts[15]'(by decide)) :=
      hcuts _ (List.getElem_mem (by decide)) cid t iter hgrid hiter
    have ⟨z153, hz153_ev, hz153_0, hz153_le, hz153_lt31⟩ :
        ∃ z153, evalInt env M₀ t153 = some z153 ∧ 0 ≤ z153 ∧ z153 ≤ ((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) ∧ z153 < 2 ^ 31 := by
      dsimp only [summary, List.getElem_cons_succ, List.getElem_cons_zero] at hcf14 hcf15
      have hcf14' := holdsIn_pbin_and_elim hcf14
      have hcf15' := holdsIn_pbin_and_elim hcf15
      obtain ⟨z153, hz153⟩ : ∃ z153, evalInt env M₀ t153 = some z153 := by
        have hv := hcf14'.1
        cases h : SymTerm.evalVal env M₀ t153 with
        | none => simp [HoldsIn, evalInt, SymTerm.evalVal, h] at hv
        | some vv => cases vv with
          | int z => exact ⟨z, by simp [evalInt, h]⟩
          | _ => simp [HoldsIn, evalInt, SymTerm.evalVal, Fn2.evalVal, Fn2.eval, h] at hv
      have h0 : 0 ≤ z153 := (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hz153)).mp hcf14'.1
      have hlt32 : z153 < 4294967296 :=
        (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .lt) hz153 (evalInt_const env M₀ 4294967296))).mp hcf14'.2
      have hs153_ev : evalInt env M₀ t498 = some (if 2147483648 ≤ z153 then z153 - 4294967296 else z153) := by
        have hc := evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) hz153
        simp only [Cmp.eval, decide_eq_true_eq] at hc
        split_ifs with hge
        · rw [if_pos hge] at hc
          exact evalInt_selp_true hc (by simpa using evalInt_zbin_sub hz153 (evalInt_const env M₀ 4294967296))
        · rw [if_neg hge] at hc
          exact evalInt_selp_false hc hz153
      have hs0 : 0 ≤ (if 2147483648 ≤ z153 then z153 - 4294967296 else z153) :=
        (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs153_ev)).mp hcf15'.1
      have hsle : (if 2147483648 ≤ z153 then z153 - 4294967296 else z153) ≤ ((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) :=
        (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) hs153_ev ht475)).mp hcf15'.2
      split_ifs at hs0 hsle with hge
      · omega
      · exact ⟨z153, hz153, hs0, hsle, by omega⟩
    have hval_le : z153 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) ≤ ((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by nlinarith
    have hval_lt31 : z153 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) < 2 ^ 31 := by nlinarith
    have h467m : EvalMod 32 env M₀ t467 (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp8 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp992 (by omega) (by omega)))
    have h476m : EvalMod 32 env M₀ t476 (z153 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) :=
      EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) hz153_ev (by omega) (by omega)) h467m
    have ht476 : evalInt env M₀ t476 = some (z153 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by
      unfold EvalMod at h476m; rw [h476m]; congr 1
      exact Int.emod_eq_of_lt (by nlinarith) (by omega)
    have ht477 : evalInt env M₀ t477 = some (z153 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) t476) = some 0 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ z153 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht476
      exact evalInt_selp_false hcond ht476
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨z153 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ), ht476, by nlinarith, by simp only [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t477) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, show (0 : ℤ) ≤ z153 + ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) by nlinarith] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht477
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) t477 t470) = some 1 := by
        simpa [-Int.natCast_mul, -Nat.cast_mul, Cmp.eval, hval_le] using evalInt_zcmp (c := .le) ht477 ht470
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · -- S16 (site 1535): t225 = Hk * S.b + S.h / G (runs = t183)
    have hq_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
    have hq_lt : S.h / (sz.G : ℤ) < (sz.Hk : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < sz.G)]
      exact_mod_cast (show S.h < (sz.Hk : ℤ) * (sz.G : ℤ) by have := hh_rng.2; push_cast at this; exact this)
    have hBHk_le : (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31 := by nlinarith
    have hprod_lt : (sz.Hk : ℤ) * S.b < 2 ^ 31 := by nlinarith
    have hval_nn : 0 ≤ (sz.Hk : ℤ) * S.b + S.h / (sz.G : ℤ) := by nlinarith
    have hval_lt : (sz.Hk : ℤ) * S.b + S.h / (sz.G : ℤ) < (sz.B : ℤ) * (sz.Hk : ℤ) := by nlinarith
    have ht481 : evalInt env M₀ t481 = some ((sz.Hk : ℤ) * S.b + S.h / (sz.G : ℤ)) := by
      have ht2_ev : evalInt env M₀ t2 = some S.b := E.ht2
      have ht193_ev : evalInt env M₀ t193 = some (S.h / (sz.G : ℤ)) := E.ht193
      have hmulm : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 1100 .w32)) t2)
          ((sz.Hk : ℤ) * S.b) :=
        EvalCong.mulLo (t := { basic := .s, width := .w32 })
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1100 (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht2_ev hb_rng.1 (by omega)))
      have hmul : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 1100 .w32)) t2) =
          some ((sz.Hk : ℤ) * S.b) := by
        unfold EvalMod at hmulm; rw [hmulm]; congr 1
        exact Int.emod_eq_of_lt (by nlinarith) (by omega)
      have hcvt : evalInt env M₀ (SymTerm.app1 (Fn1.cvt true Width.w32 true Width.w64 Width.w64)
          (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 1100 .w32)) t2)) =
          some ((sz.Hk : ℤ) * S.b) := by
        have hmod32 : (sz.Hk : ℤ) * S.b % 4294967296 = (sz.Hk : ℤ) * S.b := Int.emod_eq_of_lt (by nlinarith) (by omega)
        have hlt31 : ¬ ((2147483648 : ℤ) ≤ (sz.Hk : ℤ) * S.b) := by omega
        have hmod64 : (sz.Hk : ℤ) * S.b % 18446744073709551616 = (sz.Hk : ℤ) * S.b := Int.emod_eq_of_lt (by nlinarith) (by omega)
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hmul]
        simp [Fn1.evalVal, Fn1.isData, Fn1.eval, toSigned, Width.bits, hmod32, hlt31, hmod64]
      have hadd := EvalMod.add (t := { basic := .s, width := .w64 })
        (EvalMod.of_evalInt (w := 64) hcvt (by nlinarith) (by omega))
        (EvalMod.of_evalInt (w := 64) ht193_ev hq_nn (by omega))
      unfold EvalMod at hadd; simp only [Width.bits] at hadd; rw [t481, hadd]; congr 1
      exact Int.emod_eq_of_lt hval_nn (by omega)
    have ht482 : evalInt env M₀ t482 = some ((sz.Hk : ℤ) * S.b + S.h / (sz.G : ℤ)) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 9223372036854775808) t481) = some 0 := by
        simpa [Cmp.eval, show ¬ ((9223372036854775808 : ℤ) ≤ (sz.Hk : ℤ) * S.b + S.h / (sz.G : ℤ)) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 9223372036854775808) ht481
      exact evalInt_selp_false hcond ht481
    have ht485 : evalInt env M₀ t485 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨(sz.Hk : ℤ) * S.b + S.h / (sz.G : ℤ), ht481, hval_nn, by simp only [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t482) = some 1 := by
        simpa [Cmp.eval, hval_nn] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht482
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.lt) t482 t485) = some 1 := by
        simpa [Cmp.eval, hval_lt] using evalInt_zcmp (c := .lt) ht482 ht485
      exact (holdsIn_iff_evalInt (evalInt_pbin_and_one hc1 hc2)).mpr rfl
  · -- S17 (site 1538): t226 = B * S.nb * Hk (runs = t183)
    have hval_nn : 0 ≤ (sz.B : ℤ) * S.nb * (sz.Hk : ℤ) :=
      mul_nonneg (mul_nonneg (by omega) hnb_rng.1) (by omega)
    have hval_le : (sz.B : ℤ) * S.nb * (sz.Hk : ℤ) ≤ ((sz.NN : ℤ) - 1) * (sz.B : ℤ) * (sz.Hk : ℤ) := by
      have h1 : (sz.B : ℤ) * S.nb ≤ ((sz.NN : ℤ) - 1) * (sz.B : ℤ) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by omega)
    have hval_lt31 : (sz.B : ℤ) * S.nb * (sz.Hk : ℤ) < 2 ^ 31 := by
      have hBHk_pos : 1 ≤ (sz.B : ℤ) * (sz.Hk : ℤ) := by nlinarith
      nlinarith
    have ht194_ev : evalInt env M₀ t194 = some S.nb := E.ht194
    have hmul1 : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w32 }) (.var (.param 1200 .w32)) t194)
        ((sz.B : ℤ) * S.nb) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1200 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) ht194_ev hnb_rng.1 (by omega)))
    have hmul2 : EvalMod 32 env M₀ t487 (((sz.B : ℤ) * S.nb) * (sz.Hk : ℤ)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w32 })
        (EvalCong.of_evalMod hmul1)
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 32) hp1100 (by omega) (by omega)))
    have ht487 : evalInt env M₀ t487 = some ((sz.B : ℤ) * S.nb * (sz.Hk : ℤ)) := by
      unfold EvalMod at hmul2; rw [hmul2]; congr 1
      exact Int.emod_eq_of_lt hval_nn (by omega)
    have ht488 : evalInt env M₀ t488 = some ((sz.B : ℤ) * S.nb * (sz.Hk : ℤ)) := by
      have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) t487) = some 0 := by
        simpa [Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ (sz.B : ℤ) * S.nb * (sz.Hk : ℤ)) by omega] using
          evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) ht487
      exact evalInt_selp_false hcond ht487
    have ht490 : evalInt env M₀ t490 = some (((sz.NN : ℤ) - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
      have : evalInt env M₀ t490 = some ((((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
        structural_eval_dag
      rw [this]; congr 1
      have hNN' : ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 = (sz.NN : ℤ) := by omega
      rw [hNN']
    refine ⟨?_, ?_⟩
    · intro _ v hv; rcases List.mem_singleton.mp hv with rfl
      exact ⟨(sz.B : ℤ) * S.nb * (sz.Hk : ℤ), ht487, hval_nn, by simp only [Width.bits]; omega⟩
    · intro h hm; rcases List.mem_singleton.mp hm with rfl
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t488) = some 1 := by
        simpa [Cmp.eval, hval_nn] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht488
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) t488 t490) = some 1 := by
        simpa [Cmp.eval, hval_le] using evalInt_zcmp (c := .le) ht488 ht490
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

end FA_3.FlashAttnBwdSm90.«4a765dea3e».Structural
