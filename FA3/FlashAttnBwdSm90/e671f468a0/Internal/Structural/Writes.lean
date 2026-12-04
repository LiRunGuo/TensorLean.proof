import FA3.FlashAttnBwdSm90.e671f468a0.Internal.Structural.Core

/-! Write-event landing proofs for `FA-3/FlashAttnBwdSm90` (`e671f468a0`, GQA, causal, deterministic). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb1EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.e671f468a0.Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem extract_cut_s64_lt {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tc ts tbound : SymTerm} {B : ℤ}
    (hts : ts = SymTerm.app3 Fn3.selp
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 9223372036854775808) tc)
      (SymTerm.app2 (Fn2.zbin ZBin.sub ZTy.int) tc (SymTerm.const 18446744073709551616)) tc)
    (hb : evalInt env M₀ tbound = some B)
    (h1 : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin PBin.and)
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) tc)
      (SymTerm.app2 (Fn2.zcmp Cmp.lt) tc (SymTerm.const 18446744073709551616))))
    (h2 : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin PBin.and)
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) ts)
      (SymTerm.app2 (Fn2.zcmp Cmp.lt) ts tbound))) :
    ∃ z, evalInt env M₀ tc = some z ∧ 0 ≤ z ∧ z < B := by
  have h1' := holdsIn_pbin_and_elim h1
  have h2' := holdsIn_pbin_and_elim h2
  obtain ⟨z, hz⟩ : ∃ z, evalInt env M₀ tc = some z := by
    have hv := h1'.1
    cases h : SymTerm.evalVal env M₀ tc with
    | none => simp [HoldsIn, evalInt, SymTerm.evalVal, h] at hv
    | some vv => cases vv with
      | int z => exact ⟨z, by simp [evalInt, h]⟩
      | _ => simp [HoldsIn, evalInt, SymTerm.evalVal, Fn2.evalVal, Fn2.eval, h] at hv
  have h0 : 0 ≤ z := (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hz)).mp h1'.1
  have hlt : z < 18446744073709551616 :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .lt) hz (evalInt_const env M₀ 18446744073709551616))).mp h1'.2
  have hs_ev : evalInt env M₀ ts = some (if 9223372036854775808 ≤ z then z - 18446744073709551616 else z) := by
    rw [hts]
    have hc := evalInt_zcmp (c := .le) (evalInt_const env M₀ 9223372036854775808) hz
    simp only [Cmp.eval, decide_eq_true_eq] at hc
    split_ifs with hge
    · rw [if_pos hge] at hc
      exact evalInt_selp_true hc (by simpa using evalInt_zbin_sub hz (evalInt_const env M₀ 18446744073709551616))
    · rw [if_neg hge] at hc
      exact evalInt_selp_false hc hz
  have hs0 : 0 ≤ (if 9223372036854775808 ≤ z then z - 18446744073709551616 else z) :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs_ev)).mp h2'.1
  have hslt : (if 9223372036854775808 ≤ z then z - 18446744073709551616 else z) < B :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .lt) hs_ev hb)).mp h2'.2
  split_ifs at hs0 hslt <;> exact ⟨z, hz, by omega, by omega⟩

private theorem extract_cut_s32_le {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tc ts tbound : SymTerm} {B : ℤ}
    (hts : ts = SymTerm.app3 Fn3.selp
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 2147483648) tc)
      (SymTerm.app2 (Fn2.zbin ZBin.sub ZTy.int) tc (SymTerm.const 4294967296)) tc)
    (hb : evalInt env M₀ tbound = some B)
    (h1 : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin PBin.and)
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) tc)
      (SymTerm.app2 (Fn2.zcmp Cmp.lt) tc (SymTerm.const 4294967296))))
    (h2 : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin PBin.and)
      (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) ts)
      (SymTerm.app2 (Fn2.zcmp Cmp.le) ts tbound))) :
    ∃ z, evalInt env M₀ tc = some z ∧ 0 ≤ z ∧ z ≤ B := by
  have h1' := holdsIn_pbin_and_elim h1
  have h2' := holdsIn_pbin_and_elim h2
  obtain ⟨z, hz⟩ : ∃ z, evalInt env M₀ tc = some z := by
    have hv := h1'.1
    cases h : SymTerm.evalVal env M₀ tc with
    | none => simp [HoldsIn, evalInt, SymTerm.evalVal, h] at hv
    | some vv => cases vv with
      | int z => exact ⟨z, by simp [evalInt, h]⟩
      | _ => simp [HoldsIn, evalInt, SymTerm.evalVal, Fn2.evalVal, Fn2.eval, h] at hv
  have h0 : 0 ≤ z := (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hz)).mp h1'.1
  have hlt : z < 4294967296 :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .lt) hz (evalInt_const env M₀ 4294967296))).mp h1'.2
  have hs_ev : evalInt env M₀ ts = some (if 2147483648 ≤ z then z - 4294967296 else z) := by
    rw [hts]
    have hc := evalInt_zcmp (c := .le) (evalInt_const env M₀ 2147483648) hz
    simp only [Cmp.eval, decide_eq_true_eq] at hc
    split_ifs with hge
    · rw [if_pos hge] at hc
      exact evalInt_selp_true hc (by simpa using evalInt_zbin_sub hz (evalInt_const env M₀ 4294967296))
    · rw [if_neg hge] at hc
      exact evalInt_selp_false hc hz
  have hs0 : 0 ≤ (if 2147483648 ≤ z then z - 4294967296 else z) :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) hs_ev)).mp h2'.1
  have hsle : (if 2147483648 ≤ z then z - 4294967296 else z) ≤ B :=
    (holdsIn_ite_iff (by simpa [Cmp.eval, decide_eq_true_eq] using evalInt_zcmp (c := .le) hs_ev hb)).mp h2'.2
  split_ifs at hs0 hsle <;> exact ⟨z, hz, by omega, by omega⟩

private theorem eval_t18_t114_t109 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat} (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid)
    (loop : Option LoopSummary) (iter : Nat) (boxElems : Option Nat) (boxElem : Nat) :
    let env := cutIterBoxEnv cuts L cid t loop iter boxElems boxElem
    let E := eval_lpt_core (t := t) C S loop iter boxElems boxElem
    E.mMin + 2 ≤ (sz.NM : ℤ) →
    evalInt env M₀ t18 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) ∧
    evalInt env M₀ t114 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) ∧
    evalInt env M₀ t109 = some (E.mMin + ((sz.NM : ℤ) - E.mMin) % 2) := by
  intro env E hge2
  have h0_le := C.hseqq_le; have hNM := C.hNM_eq; have hm_rng := E.hmMin_rng
  have ht5 := E.ht5; have ht14 := E.ht14; have ht47 := E.ht47
  have hsub14 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t14) =
      some ((sz.NM : ℤ) - E.mMin) := by
    have hs := EvalMod.sub (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega))
      (EvalMod.of_evalInt (w := 32) ht14 hm_rng.1 (by omega))
    unfold EvalMod at hs; simp only [Width.bits] at hs
    rw [hs]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hand14 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 })
      (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t14) (SymTerm.const 1)) =
      some (((sz.NM : ℤ) - E.mMin) % 2) := by
    rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hsub14, evalVal_of_evalInt (evalInt_const env M₀ 1)]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ite_false,
      Fn2.eval, ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]
    have hmod : ((sz.NM : ℤ) - E.mMin) % 2 ^ 32 = (sz.NM : ℤ) - E.mMin := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have h1 : (1 : ℤ) % 2 ^ 32 = 1 := by norm_num
    rw [h1, show ((1 : ℤ).toNat) = 1 from rfl, Nat.and_one_is_mod]
    have hcast : ((((sz.NM : ℤ) - E.mMin).toNat % 2 : ℕ) : ℤ) = ((sz.NM : ℤ) - E.mMin) % 2 := by omega
    rw [hcast]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht17 : evalInt env M₀ t17 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) := by
    simpa [t17, Cmp.eval] using evalInt_setp_eq_mod (bas := .b) (w := .w32)
      (EvalMod.of_evalInt (w := 32) hand14 (by omega) (by omega))
      (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega))
      (by omega) (by simp only [Width.bits]; omega) (by omega) (by simp only [Width.bits]; omega)
  have ht18 : evalInt env M₀ t18 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) := by
    rw [t18, evalInt, SymTerm.evalVal, evalVal_of_evalInt ht17, evalVal_of_evalInt (evalInt_const env M₀ 0)]
    split_ifs <;> simp [Fn2.evalVal, Fn2.isData, Fn2.eval]
  have hsub47 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t48) =
      some ((sz.NM : ℤ) - E.mMin) := by
    have hs := EvalMod.sub (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega))
      (EvalMod.of_evalInt (w := 32) ht47 hm_rng.1 (by omega))
    unfold EvalMod at hs; simp only [Width.bits] at hs
    rw [hs]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hand47 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 })
      (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t48) (SymTerm.const 1)) =
      some (((sz.NM : ℤ) - E.mMin) % 2) := by
    rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hsub47, evalVal_of_evalInt (evalInt_const env M₀ 1)]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ite_false,
      Fn2.eval, ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]
    have hmod : ((sz.NM : ℤ) - E.mMin) % 2 ^ 32 = (sz.NM : ℤ) - E.mMin := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have h1 : (1 : ℤ) % 2 ^ 32 = 1 := by norm_num
    rw [h1, show ((1 : ℤ).toNat) = 1 from rfl, Nat.and_one_is_mod]
    have hcast : ((((sz.NM : ℤ) - E.mMin).toNat % 2 : ℕ) : ℤ) = ((sz.NM : ℤ) - E.mMin) % 2 := by omega
    rw [hcast]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht114 : evalInt env M₀ t114 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) := by
    simpa [t114, Cmp.eval] using evalInt_setp_eq_mod (bas := .b) (w := .w32)
      (EvalMod.of_evalInt (w := 32) hand47 (by omega) (by omega))
      (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega))
      (by omega) (by simp only [Width.bits]; omega) (by omega) (by simp only [Width.bits]; omega)
  have ht105 : evalInt env M₀ t105 = some (E.mMin + 1) := by
    have ha := EvalMod.add (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht14 hm_rng.1 (by omega))
      (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega))
    unfold EvalMod at ha; simp only [Width.bits] at ha
    rw [t105, ha]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hnot18 := evalInt_pnot_ite ht18
  have ht109 : evalInt env M₀ t109 = some (E.mMin + ((sz.NM : ℤ) - E.mMin) % 2) := by
    dsimp only [t109]
    by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
    · rw [if_neg (by omega)] at hnot18
      rw [evalInt_selp_false hnot18 ht105, hodd]
    · rw [if_pos hodd] at hnot18
      have hev : ((sz.NM : ℤ) - E.mMin) % 2 = 0 := by omega
      rw [evalInt_selp_true hnot18 ht14, hev, add_zero]
  exact ⟨ht18, ht114, ht109⟩

private theorem holdsIn_t106_thread {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat} (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid)
    (loop : Option LoopSummary) (iter : Nat) (boxElems : Option Nat) (boxElem : Nat)
    (h106 : HoldsIn (cutIterBoxEnv cuts L cid t loop iter boxElems boxElem) M₀ t106) :
    HoldsIn (cutThreadEnv cuts L cid t) M₀ t106 := by
  set env := cutIterBoxEnv cuts L cid t loop iter boxElems boxElem
  set env0 := cutThreadEnv cuts L cid t
  have henv0 : cutIterBoxEnv cuts L cid t none 0 none 0 = env0 := by
    funext v; simp [env0, cutIterBoxEnv, cutIterEnv, boxEnvAt, LoopSummary.envAt]
  have E := eval_lpt_core (t := t) C S loop iter boxElems boxElem
  set E0 := eval_lpt_core (t := t) C S none 0 none 0
  have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
  have h3a : SymTerm.evalVal env M₀ t3 = some (.int 1) := evalVal_of_evalInt E.ht3
  have h5a : SymTerm.evalVal env M₀ t5 = some (.int (sz.NM : ℤ)) := evalVal_of_evalInt E.ht5
  have h14a : SymTerm.evalVal env M₀ t14 = some (.int E0.mMin) := by rw [← hm_eq]; exact evalVal_of_evalInt E.ht14
  have h3b : SymTerm.evalVal env0 M₀ t3 = some (.int 1) := by rw [← henv0]; exact evalVal_of_evalInt E0.ht3
  have h5b : SymTerm.evalVal env0 M₀ t5 = some (.int (sz.NM : ℤ)) := by rw [← henv0]; exact evalVal_of_evalInt E0.ht5
  have h14b : SymTerm.evalVal env0 M₀ t14 = some (.int E0.mMin) := by rw [← henv0]; exact evalVal_of_evalInt E0.ht14
  have hfn2 : ∀ (f : Fn2) (a b : Option (Val 𝕜)),
      (f = .pbin .and ∨ ∃ c ty, f = .setp c ty) →
      (a.bind fun x => b.bind fun y => Fn2.evalVal env M₀ f x y) =
      (a.bind fun x => b.bind fun y => Fn2.evalVal env0 M₀ f x y) := by
    intro f a b hf
    cases a with | none => rfl | some x => cases b with | none => rfl | some y =>
    rcases hf with rfl | ⟨c, ty, rfl⟩ <;> cases x <;> cases y <;> rfl
  have h15 : SymTerm.evalVal env M₀ t15 = SymTerm.evalVal env0 M₀ t15 := by
    simp only [t15, SymTerm.evalVal, h5a, h14a, h5b, h14b, Option.bind_eq_bind, Option.bind_some]; rfl
  have h16 : SymTerm.evalVal env M₀ t16 = SymTerm.evalVal env0 M₀ t16 := by
    simp only [t16, SymTerm.evalVal, h3a, h3b, h15, Option.bind_eq_bind]
    exact hfn2 _ _ _ (Or.inl rfl)
  have h105 : SymTerm.evalVal env M₀ t105 = SymTerm.evalVal env0 M₀ t105 := by
    simp only [t105, SymTerm.evalVal, h14a, h14b, Option.bind_eq_bind, Option.bind_some]; rfl
  have heq_eq : SymTerm.evalVal env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t5 t105) =
      SymTerm.evalVal env0 M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t5 t105) := by
    simp only [SymTerm.evalVal, h5a, h5b, h105, Option.bind_eq_bind]
    exact hfn2 _ _ _ (Or.inr ⟨_, _, rfl⟩)
  have hnot_eq : SymTerm.evalVal env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t5 t105)) =
      SymTerm.evalVal env0 M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t5 t105)) := by
    change (SymTerm.evalVal env M₀ _).bind _ = (SymTerm.evalVal env0 M₀ _).bind _
    rw [heq_eq]
  have heq : SymTerm.evalVal env M₀ t106 = SymTerm.evalVal env0 M₀ t106 := by
    change (SymTerm.evalVal env M₀ t16).bind (fun x => (SymTerm.evalVal env M₀ _).bind fun y => Fn2.evalVal env M₀ (Fn2.pbin PBin.and) x y) =
      (SymTerm.evalVal env0 M₀ t16).bind (fun x => (SymTerm.evalVal env0 M₀ _).bind fun y => Fn2.evalVal env0 M₀ (Fn2.pbin PBin.and) x y)
    rw [h16, hnot_eq]
    exact hfn2 _ _ _ (Or.inl rfl)
  unfold HoldsIn at h106 ⊢
  rwa [← heq]

private theorem writes_land_dq :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.IterCutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes.take 9, summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw cid t hgrid
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have S := extract_lpt_sched C hL hgrid hcuts
  have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos; have hG_pos := S.hG_pos
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hsk_pos := C.hseqk_pos; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng
  have hH_pos : 1 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) := by
    have : 0 < sz.Hk * sz.G := Nat.mul_pos hHk_pos hG_pos; omega
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  have hNM_BH_le : (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) ≤ 2 ^ 31 := by exact_mod_cast C.hNM_B_H_le
  dsimp only [summary, List.take] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[0]: outside-loop dQaccum lo (site 2100)
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 4096) box
    have h16 : HoldsIn env M₀ t16 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).1
    have hm_lt : E.mMin < (sz.NM : ℤ) := E.ht16_imp h16
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht32 := E.ht32; have ht14 := E.ht14; have ht39 := E.ht39; have ht40 := E.ht40; have ht48 := E.ht48
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
    have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
    have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
    have hd8192 : (box : ℤ) / 8192 = 0 := by omega
    have hidx : ({ view := 0, indices := [t40, t41, t51, t56] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + E.mMin * 64,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 8 * 8 + (box : ℤ) / 4096 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hd8192]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 64 .w64)) t38) t39) =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + E.mMin * 8192 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 64 .w64)) t38) t39)
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + E.mMin * 8192 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := E.mMin) (k := (box : ℤ)) hb_rng hh_rng ⟨hm_rng.1, hm_lt⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[1]: outside-loop dQaccum hi (site 2114)
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 4096) box
    have h16 : HoldsIn env M₀ t16 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).1
    have hm_lt : E.mMin < (sz.NM : ℤ) := E.ht16_imp h16
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht32 := E.ht32; have ht14 := E.ht14; have ht39 := E.ht39; have ht40 := E.ht40; have ht48 := E.ht48
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
    have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
    have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
    have hd8192 : (4096 + (box : ℤ)) / 8192 = 0 := by omega
    have hidx : ({ view := 0, indices := [t40, t41, t87, t92] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + E.mMin * 64,
          (4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hd8192]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t80 =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + E.mMin * 8192 + (4096 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t80
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + E.mMin * 8192 + (4096 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := E.mMin) (k := 4096 + (box : ℤ)) hb_rng hh_rng ⟨hm_rng.1, hm_lt⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[2]: dq_semaphore outside-loop (site 2128, view 5, t101 + t102)
    refine ⟨trivial, ?_⟩
    intro iter _hit box _hbox _hgd layout hlay
    set env := cutIterBoxEnv cuts L cid t none iter none box
    set env0 := cutIter0Env cuts L cid t 0
    have E := eval_lpt_core (t := t) C S none iter none box
    have E0 := eval_lpt_core_iter0 (t := t) C S 0
    have hp8 : evalInt env0 M₀ (.var (.param 8 .w32)) = some (sz.Hk : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env0 M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have ht5_0 : evalInt env0 M₀ t5 = some (sz.NM : ℤ) := E0.ht5
    have ht466 : evalInt env0 M₀ t1577 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    have ht470 : evalInt env0 M₀ t1581 = some (((sz.NM : ℤ) - 1) * (sz.Hk : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z101, hz101_0, hz101_nn, hz101_lt⟩ := extract_cut_s64_lt (tc := t101) (ts := t1594) rfl ht466
      (hcuts _ (List.getElem_mem (show 10 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 11 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    obtain ⟨z102, hz102_0, hz102_nn, hz102_le⟩ := extract_cut_s32_le (tc := t102) (ts := t1595) rfl ht470
      (hcuts _ (List.getElem_mem (show 12 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 13 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    have ht1_e : evalInt env M₀ t1 = some (cid.x : ℤ) := E.ht1
    have ht1_0 : evalInt env0 M₀ t1 = some (cid.x : ℤ) := E0.ht1
    have hz101 : evalInt env M₀ t101 = some z101 := by
      rw [← hz101_0, t101]; simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht1_e, evalVal_of_evalInt ht1_0]; rfl
    have hz102 : evalInt env M₀ t102 = some z102 := by
      rw [← hz102_0, t102]; simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht1_e, evalVal_of_evalInt ht1_0]; rfl
    have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1000]
    have hz_sum_lt : z102 + z101 < (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by rw [C.hG_eq1, mul_one]; nlinarith
    have hidx : ({ view := 5, indices := [SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          t101 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) t102)] } : ViewElem).indicesAt env M₀ =
        some [z101 + z102] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t104 = some ((paramInt L 1000 .w64 + (z101 + z102) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t104 (paramInt L 1000 .w64 + (z101 + z102) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_semaphore_write_target C layout hlay (k := z101 + z102) (by omega) (by omega) rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[3]: loop dQaccum tile0 lo (site 2172)
    obtain ⟨htc, h106_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2250, entry := t106 }
    set E := eval_lpt_core (t := t) C S loop0 iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t loop0 iter (some 4096) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h106_env : HoldsIn env M₀ t106 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    have h106_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t106 :=
      holdsIn_t106_thread C S loop0 iter (some 4096) box h106_env
    have hge2_0 := h106_ge2 h106_th
    obtain ⟨hit_half, hm_lt⟩ := hit_lt iter h106_th hit
    rw [← hm_eq] at hge2_0 hit_half hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loop0 iter (some 4096) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loop0 iter (some 4096) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨_, ht114, ht109⟩ := eval_t18_t114_t109 (t := t) C S loop0 iter (some 4096) box (by rw [hm_def]; exact hge2_0)
    rw [hm_def] at ht114 ht109
    change evalInt env M₀ _ = _ at ht114 ht109
    set m0 : ℤ := E.mMin + ((sz.NM : ℤ) - E.mMin) % 2
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht32 := E.ht32; have ht39 := E.ht39; have ht40 := E.ht40; have ht48 := E.ht48
    have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0]
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
    have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
    have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
    have ht108_ev : evalInt env M₀ t108 = some (if 1 ≤ (iter : ℤ) then 1 else 0) := by
      rw [t108, evalInt, SymTerm.evalVal, evalVal_of_evalInt hit_ev, evalVal_of_evalInt (evalInt_const env M₀ 1)]
      simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
        Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
    have ht115_ev : evalInt env M₀ t115 = some (iter : ℤ) := by
      by_cases h1 : 1 ≤ (iter : ℤ)
      · rw [if_pos h1] at ht108_ev; exact evalInt_selp_true ht108_ev hit_ev
      · rw [if_neg h1] at ht108_ev; rw [t115, evalInt_selp_false ht108_ev (evalInt_const env M₀ 0)]; congr 1; omega
    have ht111_ev : evalInt env M₀ t111 = some (m0 + 2 * (iter : ℤ)) := by
      by_cases h1 : 1 ≤ (iter : ℤ)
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
            some (m0 + 2 * (iter : ℤ)) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 })
              (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t109 t110) (SymTerm.const 2)) =
              some (m0 + ((iter : ℤ) - 1) * 2 + 2) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_true ht108_ev hbr
      · rw [if_neg h1] at ht108_ev
        rw [t111, evalInt_selp_false ht108_ev ht109]; congr 1; omega
    have hd8192 : (box : ℤ) / 8192 = 0 := by omega
    have ht119_ev : evalInt env M₀ t119 =
        some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht114
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t45
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t117 (SymTerm.const 64))) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t45
              (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t117 (SymTerm.const 64))) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                (1 + (iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_true ht114 hbr
      · rw [if_neg hodd] at ht114
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t45 t118) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t45 t118) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                ((iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_false ht114 hbr
    have hidx : ({ view := 0, indices := [t40, t41, t119, t56] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 8 * 8 + (box : ℤ) / 4096 % 2 * 64] := by
      structural_eval_indices <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t113 =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ)) * 8192 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t113
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ)) * 8192 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := m0 + 2 * (iter : ℤ)) (k := (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[4]: loop dQaccum tile0 hi (site 2184)
    obtain ⟨htc, h106_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2250, entry := t106 }
    set E := eval_lpt_core (t := t) C S loop0 iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t loop0 iter (some 4096) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h106_env : HoldsIn env M₀ t106 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    have h106_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t106 :=
      holdsIn_t106_thread C S loop0 iter (some 4096) box h106_env
    have hge2_0 := h106_ge2 h106_th
    obtain ⟨hit_half, hm_lt⟩ := hit_lt iter h106_th hit
    rw [← hm_eq] at hge2_0 hit_half hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loop0 iter (some 4096) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loop0 iter (some 4096) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨_, ht114, ht109⟩ := eval_t18_t114_t109 (t := t) C S loop0 iter (some 4096) box (by rw [hm_def]; exact hge2_0)
    rw [hm_def] at ht114 ht109
    change evalInt env M₀ _ = _ at ht114 ht109
    set m0 : ℤ := E.mMin + ((sz.NM : ℤ) - E.mMin) % 2
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht32 := E.ht32; have ht39 := E.ht39; have ht40 := E.ht40; have ht48 := E.ht48
    have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0]
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
    have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
    have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
    have hsel_i : evalInt env M₀ (SymTerm.app3 Fn3.selp t114 t140 t141) =
        some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht114
        have h140 : evalInt env M₀ t140 =
            some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
          have : evalInt env M₀ t140 =
              some (((12288 + (box : ℤ)) / 2 % 2 * 8 + (12288 + (box : ℤ)) / 16 % 8 + (12288 + (box : ℤ)) / 128 % 4 * 16) +
                ((iter : ℤ) * 2 + E.mMin + (12288 + (box : ℤ)) / 8192) * 64) := by structural_eval_dag
          rw [this]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_true ht114 h140
      · rw [if_neg hodd] at ht114
        have h141 : evalInt env M₀ t141 =
            some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
          have : evalInt env M₀ t141 =
              some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) +
                ((iter : ℤ) * 2 + E.mMin + (4096 + (box : ℤ)) / 8192) * 64) := by structural_eval_dag
          rw [this]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_false ht114 h141
    have hsel_d : evalInt env M₀ (SymTerm.app3 Fn3.selp t114 t146 t92) =
        some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht114
        have h146 : evalInt env M₀ t146 =
            some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
          have : evalInt env M₀ t146 =
              some ((12288 + (box : ℤ)) % 2 + (12288 + (box : ℤ)) / 4 % 4 * 2 + (12288 + (box : ℤ)) / 512 % 8 * 8 + (12288 + (box : ℤ)) / 4096 % 2 * 64) := by
            structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_true ht114 h146
      · rw [if_neg hodd] at ht114
        have h92 : evalInt env M₀ t92 =
            some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
          structural_eval_dag
        exact evalInt_selp_false ht114 h92
    have hidx : ({ view := 0, indices := [t40, t41, SymTerm.app3 Fn3.selp t114 t140 t141, SymTerm.app3 Fn3.selp t114 t146 t92] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64,
          (4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, ht39, ht40, hsel_i, hsel_d,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t132 t39) =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ)) * 8192 + (4096 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t132 t39)
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ)) * 8192 + (4096 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := m0 + 2 * (iter : ℤ)) (k := 4096 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[5]: dq_semaphore loop tile0 (site 2198, view 5, t101 + t153)
    obtain ⟨htc, h106_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box _hbox hgd layout hlay
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2250, entry := t106 }
    have h106_env : HoldsIn (cutIterBoxEnv cuts L cid t loop0 iter none box) M₀ t106 :=
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    have h106_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t106 :=
      holdsIn_t106_thread C S loop0 iter none box h106_env
    obtain ⟨hit_half, _⟩ := hit_lt iter h106_th hit
    have hm0_nn := (eval_lpt_core (t := t) C S none 0 none 0).hmMin_rng.1
    have hiter64 : iter < 2 ^ 64 := by omega
    have henv_eq : cutIterBoxEnv cuts L cid t loop0 iter none box = cutIter0Env cuts L cid t iter := by
      funext v; cases v with
      | iter d => cases d <;> rfl
      | _ => rfl
    set env := cutIter0Env cuts L cid t iter
    have E := eval_lpt_core_iter0 (t := t) C S iter
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some (sz.Hk : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1000]
    have ht5 : evalInt env M₀ t5 = some (sz.NM : ℤ) := E.ht5
    have ht466 : evalInt env M₀ t1577 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    have ht475 : evalInt env M₀ t1586 = some (((sz.NM : ℤ) - 2) * (sz.Hk : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z101, hz101, hz101_0, hz101_lt⟩ := extract_cut_s64_lt (tc := t101) (ts := t1594) rfl ht466
      (hcuts _ (List.getElem_mem (show 10 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 11 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    obtain ⟨z153, hz153, hz153_0, hz153_le⟩ := extract_cut_s32_le (tc := t153) (ts := t1596) rfl ht475
      (hcuts _ (List.getElem_mem (show 14 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 15 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    have hz_sum_lt : z153 + z101 < (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by rw [C.hG_eq1, mul_one]; nlinarith
    have hidx : ({ view := 5, indices := [SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          t101 (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) t153)] } : ViewElem).indicesAt env M₀ =
        some [z101 + z153] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t155 = some ((paramInt L 1000 .w64 + (z101 + z153) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t155 (paramInt L 1000 .w64 + (z101 + z153) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_semaphore_write_target C layout hlay (k := z101 + z153) (by omega) (by omega) rfl
    rw [henv_eq]
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[6]: loop dQaccum tile1 lo (site 2227)
    obtain ⟨htc, h106_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2250, entry := t106 }
    set E := eval_lpt_core (t := t) C S loop0 iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t loop0 iter (some 4096) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h106_env : HoldsIn env M₀ t106 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    have h106_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t106 :=
      holdsIn_t106_thread C S loop0 iter (some 4096) box h106_env
    have hge2_0 := h106_ge2 h106_th
    obtain ⟨hit_half, hm_lt⟩ := hit_lt iter h106_th hit
    rw [← hm_eq] at hge2_0 hit_half hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loop0 iter (some 4096) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loop0 iter (some 4096) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨_, ht114, ht109⟩ := eval_t18_t114_t109 (t := t) C S loop0 iter (some 4096) box (by rw [hm_def]; exact hge2_0)
    rw [hm_def] at ht114 ht109
    change evalInt env M₀ _ = _ at ht114 ht109
    set m0 : ℤ := E.mMin + ((sz.NM : ℤ) - E.mMin) % 2
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht32 := E.ht32; have ht39 := E.ht39; have ht40 := E.ht40; have ht48 := E.ht48
    have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0]
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
    have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
    have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
    have hd8192 : (box : ℤ) / 8192 = 0 := by omega
    have ht158_ev : evalInt env M₀ t158 =
        some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht114
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t45
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t156 (SymTerm.const 64))) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t45
              (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t156 (SymTerm.const 64))) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                (2 + (iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_true ht114 hbr
      · rw [if_neg hodd] at ht114
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t45
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t157 (SymTerm.const 64))) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t45
              (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t157 (SymTerm.const 64))) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                (1 + (iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_false ht114 hbr
    have hidx : ({ view := 0, indices := [t40, t41, t158, t56] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 8 * 8 + (box : ℤ) / 4096 % 2 * 64] := by
      structural_eval_indices <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t132 (SymTerm.const 16384)) t39) =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ) + 1) * 8192 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t132 (SymTerm.const 16384)) t39)
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ) + 1) * 8192 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := m0 + 2 * (iter : ℤ) + 1) (k := (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[7]: loop dQaccum tile1 hi (site 2237)
    obtain ⟨htc, h106_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2250, entry := t106 }
    set E := eval_lpt_core (t := t) C S loop0 iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t loop0 iter (some 4096) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h106_env : HoldsIn env M₀ t106 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    have h106_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t106 :=
      holdsIn_t106_thread C S loop0 iter (some 4096) box h106_env
    have hge2_0 := h106_ge2 h106_th
    obtain ⟨hit_half, hm_lt⟩ := hit_lt iter h106_th hit
    rw [← hm_eq] at hge2_0 hit_half hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loop0 iter (some 4096) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loop0 iter (some 4096) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨_, ht114, ht109⟩ := eval_t18_t114_t109 (t := t) C S loop0 iter (some 4096) box (by rw [hm_def]; exact hge2_0)
    rw [hm_def] at ht114 ht109
    change evalInt env M₀ _ = _ at ht114 ht109
    set m0 : ℤ := E.mMin + ((sz.NM : ℤ) - E.mMin) % 2
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht32 := E.ht32; have ht39 := E.ht39; have ht40 := E.ht40; have ht48 := E.ht48
    have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0]
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
    have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
    have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
    have hsel_i : evalInt env M₀ (SymTerm.app3 Fn3.selp t114
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t167 t168) t169) t140) =
        some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht114
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t167 t168) t169) =
            some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
              (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t167 t168) t169) =
              some (((20480 + (box : ℤ)) / 2 % 2 * 8 + (20480 + (box : ℤ)) / 16 % 8 + (20480 + (box : ℤ)) / 128 % 4 * 16) +
                ((iter : ℤ) * 2 + E.mMin + (20480 + (box : ℤ)) / 8192) * 64) := by structural_eval_dag
          rw [this]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_true ht114 hbr
      · rw [if_neg hodd] at ht114
        have h140 : evalInt env M₀ t140 =
            some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
          have : evalInt env M₀ t140 =
              some (((12288 + (box : ℤ)) / 2 % 2 * 8 + (12288 + (box : ℤ)) / 16 % 8 + (12288 + (box : ℤ)) / 128 % 4 * 16) +
                ((iter : ℤ) * 2 + E.mMin + (12288 + (box : ℤ)) / 8192) * 64) := by structural_eval_dag
          rw [this]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_false ht114 h140
    have hsel_d : evalInt env M₀ (SymTerm.app3 Fn3.selp t114
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t172 t173) t146) =
        some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht114
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t172 t173) =
            some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t172 t173) =
              some ((20480 + (box : ℤ)) % 2 + (20480 + (box : ℤ)) / 4 % 4 * 2 + (20480 + (box : ℤ)) / 512 % 8 * 8 + (20480 + (box : ℤ)) / 4096 % 2 * 64) := by
            structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_true ht114 hbr
      · rw [if_neg hodd] at ht114
        have h146 : evalInt env M₀ t146 =
            some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
          have : evalInt env M₀ t146 =
              some ((12288 + (box : ℤ)) % 2 + (12288 + (box : ℤ)) / 4 % 4 * 2 + (12288 + (box : ℤ)) / 512 % 8 * 8 + (12288 + (box : ℤ)) / 4096 % 2 * 64) := by
            structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht114 h146
    have hidx : ({ view := 0, indices := [t40, t41,
          SymTerm.app3 Fn3.selp t114 (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t167 t168) t169) t140,
          SymTerm.app3 Fn3.selp t114 (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t172 t173) t146] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64,
          (4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, ht39, ht40, hsel_i, hsel_d,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t132 (SymTerm.const 32768)) t39) =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ) + 1) * 8192 + (4096 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t132 (SymTerm.const 32768)) t39)
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ) + 1) * 8192 + (4096 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := m0 + 2 * (iter : ℤ) + 1) (k := 4096 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[8]: dq_semaphore loop tile1 (site 2251, view 5, t101 + t180)
    obtain ⟨htc, h106_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box _hbox hgd layout hlay
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2250, entry := t106 }
    have h106_env : HoldsIn (cutIterBoxEnv cuts L cid t loop0 iter none box) M₀ t106 :=
      (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    have h106_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t106 :=
      holdsIn_t106_thread C S loop0 iter none box h106_env
    obtain ⟨hit_half, _⟩ := hit_lt iter h106_th hit
    have hm0_nn := (eval_lpt_core (t := t) C S none 0 none 0).hmMin_rng.1
    have hiter64 : iter < 2 ^ 64 := by omega
    have henv_eq : cutIterBoxEnv cuts L cid t loop0 iter none box = cutIter0Env cuts L cid t iter := by
      funext v; cases v with
      | iter d => cases d <;> rfl
      | _ => rfl
    set env := cutIter0Env cuts L cid t iter
    have E := eval_lpt_core_iter0 (t := t) C S iter
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some (sz.Hk : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1000]
    have ht5 : evalInt env M₀ t5 = some (sz.NM : ℤ) := E.ht5
    have ht466 : evalInt env M₀ t1577 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    have ht470 : evalInt env M₀ t1581 = some (((sz.NM : ℤ) - 1) * (sz.Hk : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z101, hz101, hz101_0, hz101_lt⟩ := extract_cut_s64_lt (tc := t101) (ts := t1594) rfl ht466
      (hcuts _ (List.getElem_mem (show 10 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 11 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    obtain ⟨z180, hz180, hz180_0, hz180_le⟩ := extract_cut_s32_le (tc := t180) (ts := t1597) rfl ht470
      (hcuts _ (List.getElem_mem (show 16 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 17 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    have hz_sum_lt : z180 + z101 < (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by rw [C.hG_eq1, mul_one]; nlinarith
    have hidx : ({ view := 5, indices := [SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) t180) t101] } : ViewElem).indicesAt env M₀ =
        some [z180 + z101] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t182 = some ((paramInt L 1000 .w64 + (z180 + z101) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t182 (paramInt L 1000 .w64 + (z180 + z101) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_semaphore_write_target C layout hlay (k := z180 + z101) (by omega) hz_sum_lt rfl
    rw [henv_eq]
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  exact False.elim (List.not_mem_nil hw)


private theorem nat_and_536870896 (x : ℕ) (hx : x < 256) :
    (x &&& 536870896 : ℕ) = (x / 16) * 16 := by
  have h : ∀ y : Fin 256, (y.val &&& 536870896 : ℕ) = (y.val / 16) * 16 := by decide
  exact h ⟨x, hx⟩

private theorem sz_grp_tid_ge128 {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {cid : Dim3} {t : ℕ}
    (ht_lt : t < 384) {iter box : ℕ} {grp : SymTerm}
    (hgrp : grp = t199 ∨ grp = t514 ∨ grp = t691 ∨ grp = t888 ∨ grp = t1105)
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t none iter none box) M₀ grp) :
    128 ≤ t := by
  set env := cutIterBoxEnv cuts L cid t none iter none box
  have h175 : HoldsIn env M₀ t195 := by
    rcases hgrp with rfl | rfl | rfl | rfl | rfl
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).1
    · exact (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).1
  have hnot23 : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot t27) := (holdsIn_pbin_and_elim h175).2
  have htid : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv]
  have ht19 : evalInt env M₀ t23 = some ((t : ℤ) / 32) := by
    have : evalInt env M₀ t23 = some (((t : ℤ) % 2 ^ 32) / 2 ^ 5) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht22 : evalInt env M₀ t26 = some (((t : ℤ) / 32) * 32) := by
    have : evalInt env M₀ t26 = some ((((t : ℤ) / 32) * 2 ^ 5) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; omega
  have hshr : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) t26 (.const 7)) =
      some ((t : ℤ) / 128) := by
    have h := evalInt_shr_u_exact (w := .w32) (k := 7) (by decide) ht22 (by omega) (by simp only [Width.bits]; omega)
    simp only [Nat.cast_ofNat] at h; rw [h]; congr 1; omega
  have ht23 : evalInt env M₀ t27 = some (if (t : ℤ) / 128 = 0 then 1 else 0) := by
    have hm := EvalMod.of_evalInt (w := 32) hshr (by omega) (by omega)
    simpa [t27, Cmp.eval] using evalInt_setp_s_range (c := .eq) (w := .w32) hm
      (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega))
      (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
  have hv := evalInt_pnot_ite ht23
  rw [holdsIn_ite_iff hv] at hnot23
  omega

private theorem sz_tid_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {cid : Dim3} {t iter box : ℕ}
    (ht_lo : 128 ≤ t) (ht_hi : t < 384) :
    let env := cutIterBoxEnv cuts L cid t none iter none box
    let r0 : ℤ := ((t : ℤ) - 128) / 16
    let col : ℤ := ((t : ℤ) - 128) % 16 * 8
    evalInt env M₀ t185 = some ((t : ℤ) - 128) ∧
    evalInt env M₀ t186 = some ((t : ℤ) - 128) ∧
    evalInt env M₀ t187 = some (r0 * 16) ∧
    evalInt env M₀ t188 = some col ∧
    evalInt env M₀ t189 = some r0 ∧
    evalInt env M₀ t201 = some col ∧
    evalInt env M₀ t251 = some col ∧
    evalInt env M₀ t209 = some r0 ∧
    evalInt env M₀ t213 = some col ∧
    evalInt env M₀ t238 = some (col + 4) := by
  intro env r0 col
  have htid : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv]
  have ht166 : evalInt env M₀ t185 = some ((t : ℤ) - 128) := by
    have : evalInt env M₀ t185 = some (((t : ℤ) + 4294967168) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht167 : evalInt env M₀ t186 = some ((t : ℤ) - 128) := by
    have hs1 : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t185 (.const 31)) = some 0 := by
      have h := evalInt_shr_s (w := .w32) (k := 31) (by decide)
        (EvalMod.of_evalInt (w := 32) ht166 (by omega) (by omega))
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
      unfold EvalMod at h
      simp only [Nat.cast_ofNat] at h; rw [h]; congr 1; simp only [Width.bits]; omega
    have hs2 : evalInt env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 })
        (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) t185 (.const 31)) (.const 28)) = some 0 := by
      have h := evalInt_shr_u_exact (w := .w32) (k := 28) (by decide) hs1 (by omega) (by simp only [Width.bits]; omega)
      simp only [Nat.cast_ofNat] at h; rw [h]; congr 1
    have : evalInt env M₀ t186 = some (((t : ℤ) - 128 + 0) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht168 : evalInt env M₀ t187 = some (r0 * 16) := by
    rw [t187, evalInt, SymTerm.evalVal, evalVal_of_evalInt ht167, evalVal_of_evalInt (evalInt_const env M₀ 536870896)]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, IBin.eval,
      bitsOf, Width.bits, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
    have hmod1 : ((t : ℤ) - 128) % 2 ^ 32 = ((t - 128 : ℕ) : ℤ) := by omega
    have hmod2 : (536870896 : ℤ) % 2 ^ 32 = (536870896 : ℕ) := rfl
    rw [hmod1, hmod2, Int.toNat_natCast, Int.toNat_natCast]
    have hand := nat_and_536870896 (t - 128) (by omega)
    rw [hand]; dsimp only [r0]; omega
  have ht169 : evalInt env M₀ t188 = some col := by
    have : evalInt env M₀ t188 = some (((((t : ℤ) - 128) - r0 * 16) % 2 ^ 32 * 2 ^ 3) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; dsimp only [r0, col]; omega
  have ht170 : evalInt env M₀ t189 = some r0 := by structural_eval_dag
  have hcol_rng : 0 ≤ col ∧ col < 128 := by dsimp only [col]; omega
  have hr0_rng : 0 ≤ r0 ∧ r0 < 16 := by dsimp only [r0]; omega
  have ht181 : evalInt env M₀ t201 = some col := by structural_eval_dag
  have ht229 : evalInt env M₀ t251 = some col := by structural_eval_dag
  have ht187 : evalInt env M₀ t209 = some r0 := by
    have hdiv : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.s, width := Width.w32 }) t185 (.const 16)) = some r0 := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht166, evalVal_of_evalInt (evalInt_const env M₀ 16)]
      simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, ITy.read, IBin.eval,
        Width.bits, toSigned_w32_of_lt (by omega : (t : ℤ) - 128 < 2 ^ 31),
        toSigned_w32_of_lt (by omega : (16 : ℤ) < 2 ^ 31),
        show (16 : ℤ) ≠ 0 by omega, show (16 : ℤ) ≠ -1 by omega, and_false, or_self,
        ite_true, ite_false, Option.map_some, Option.some.injEq]
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
      dsimp only [r0]; omega
    exact evalInt_cvt_s32_s64_of_lt hdiv (by omega) (by omega)
  have ht191 : evalInt env M₀ t213 = some col := by
    have : evalInt env M₀ t213 = some (((((t : ℤ) * 8) - 1024) - (r0 * 16) * 8) % 2 ^ 64) := by structural_eval_dag
    rw [this]; congr 1; dsimp only [r0, col]; omega
  have ht215 : evalInt env M₀ t238 = some (col + 4) := by
    have : evalInt env M₀ t238 = some (((((t : ℤ) * 8) - 1020) - (r0 * 16) * 8) % 2 ^ 64) := by structural_eval_dag
    rw [this]; congr 1; dsimp only [r0, col]; omega
  exact ⟨ht166, ht167, ht168, ht169, ht170, ht181, ht229, ht187, ht191, ht215⟩

private theorem sz_guard_bounds {L : Launch 𝕜} {M₀ : Mem 𝕜} {env : Var → Option (Val 𝕜)}
    {col colBound row rowBound : ℤ} {gCol gRow : SymTerm}
    (hcol_rng : 0 ≤ col ∧ col < 2 ^ 31) (hcb_rng : 0 ≤ colBound ∧ colBound < 2 ^ 31)
    (hrow_rng : 0 ≤ row ∧ row < 2 ^ 31) (hrb_rng : 0 ≤ rowBound ∧ rowBound < 2 ^ 31)
    (hgCol : evalInt env M₀ gCol = some (if col ≥ colBound then 1 else 0))
    (hgRow : evalInt env M₀ gRow = some (if row ≥ rowBound then 1 else 0))
    (hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) gCol gRow))) :
    col < colBound ∧ row < rowBound := by
  have hor := evalInt_pbin_or_ite hgCol hgRow
  have hv := evalInt_pnot_ite hor
  rw [holdsIn_ite_iff hv] at hnot
  omega

private theorem sz_finish {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {env : Var → Option (Val 𝕜)}
    (C : BwdCtx L M₀ sz) (isV isHi : Bool)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {b j g col : ℤ} {rowIdx addr0 addr : SymTerm}
    (hb : 0 ≤ b ∧ b < sz.B) (hj : 0 ≤ j ∧ j < sz.seqlen_k ⟨0, C.hB_pos⟩)
    (hg : 0 ≤ g ∧ g < sz.Hk) (hcol : 0 ≤ col ∧ col < if isV then sz.Dv else sz.D) (hcol8 : col % 8 = 0)
    (hb_ev : evalInt env M₀ t40 = some b)
    (hj_ev : evalInt env M₀ rowIdx = some j)
    (hg_ev : evalInt env M₀ t41 = some g)
    (hlo_ev : evalInt env M₀ t213 = some col)
    (hhi_ev : evalInt env M₀ t238 = some (col + 4))
    (haddr0 : EvalMod 64 env M₀ addr0
      (paramInt L (if isV then 1136 else 1088) .w64 +
        (b * paramInt L (if isV then 1176 else 1128) .w64 +
         j * paramInt L (if isV then 1160 else 1112) .w64 +
         g * paramInt L (if isV then 1168 else 1120) .w64 + col) * 2))
    (haddr_def : addr = if isHi then SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.b, width := Width.w64 }) addr0 (.const 8) else addr0) :
    ∃ view, layout.outputs[if isV then 4 else 3]? = some view ∧
      ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape), view.f_layout = some f_layout ∧
      ∃ idx, ({ view := if isV then 4 else 3, indices := [t40, rowIdx, t41, if isHi then t238 else t213] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 4 ∧ (widthOfBytes 8).isSome = true ∧
      ((∀ k : ℕ, k < 4 → view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 4 * w_t.bytes = 8 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
          (4 = 1 ∨ (p - k * w_t.bytes) % 8 = 0)) ∨
      (view.hasBuffer binding params L ∧ ∀ k : ℕ, k < 4 → ¬ view.shape.InShape (bumpLast idx k) ∧
        ∃ p w_t, view.BufferCell params binding L p w_t ∧ 4 * w_t.bytes = 8 ∧
          start = (p - k * w_t.bytes) % 2 ^ 64 ∧ (4 = 1 ∨ (p - k * w_t.bytes) % 8 = 0) ∧
          ∀ (k' : ℕ) (o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))),
            layout.outputs[k']? = some o →
            ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
              p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p)) := by
  have hD8 := C.hD_mod8; have hDv8 := C.hDv_mod8
  cases isHi
  · simp only [Bool.false_eq_true, ite_false] at haddr_def ⊢
    subst haddr_def
    have hidx : ({ view := if isV then 4 else 3, indices := [t40, rowIdx, t41, t213] } : ViewElem).indicesAt env M₀ =
        some [b, j, g, col] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, hb_ev, hj_ev, hg_ev, hlo_ev,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    obtain ⟨view, hv, fl, hfl, hres⟩ := store_zero_write_target C isV layout hlay hb hj hg hcol (by omega) rfl
    exact ⟨view, hv, fl, hfl, [b, j, g, col], hidx, _, haddr0, by decide, rfl, Or.inl hres⟩
  · simp only [ite_true] at haddr_def ⊢
    subst haddr_def
    have hidx : ({ view := if isV then 4 else 3, indices := [t40, rowIdx, t41, t238] } : ViewElem).indicesAt env M₀ =
        some [b, j, g, col + 4] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, hb_ev, hj_ev, hg_ev, hhi_ev,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have haddr1 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.b, width := Width.w64 }) addr0 (.const 8)) =
        some ((paramInt L (if isV then 1136 else 1088) .w64 +
          (b * paramInt L (if isV then 1176 else 1128) .w64 +
           j * paramInt L (if isV then 1160 else 1112) .w64 +
           g * paramInt L (if isV then 1168 else 1120) .w64 + (col + 4)) * 2) % 2 ^ 64) := by
      have hadd := EvalMod.add (t := { basic := .b, width := .w64 }) haddr0 (EvalMod.const 64 env M₀ (z := 8) (by omega) (by omega))
      unfold EvalMod at hadd; rw [hadd]; congr 2; ring
    have hcol_hi : 0 ≤ col + 4 ∧ col + 4 < if isV then sz.Dv else sz.D := by
      cases isV <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hcol ⊢ <;> omega
    obtain ⟨view, hv, fl, hfl, hres⟩ := store_zero_write_target C isV layout hlay hb hj hg hcol_hi (by omega) rfl
    exact ⟨view, hv, fl, hfl, [b, j, g, col + 4], hidx, _, haddr1, by decide, rfl, Or.inl hres⟩

private theorem writes_land_sz :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.IterCutValSatisfies L M₀ cuts →
      ∀ w ∈ (summary.writes.drop 9).take 160,
        summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw
  have hshape : ∀ w' ∈ (summary.writes.drop 9).take 160,
      w'.bytes = 8 ∧ w'.span = 4 ∧ w'.loop = none ∧ w'.boxElems = none ∧
      ∃ grp, (grp = t199 ∨ grp = t514 ∨ grp = t691 ∨ grp = t888 ∨ grp = t1105) ∧
      ∃ isHi : Bool,
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t194 grp ∧ w'.addr = (if isHi then t237 else t205) ∧ w'.elem = { view := 3, indices := [t40, t210, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t254 grp ∧ w'.addr = (if isHi then t274 else t258) ∧ w'.elem = { view := 3, indices := [t40, t259, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t285 grp ∧ w'.addr = (if isHi then t305 else t289) ∧ w'.elem = { view := 3, indices := [t40, t290, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t316 grp ∧ w'.addr = (if isHi then t336 else t320) ∧ w'.elem = { view := 3, indices := [t40, t321, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t347 grp ∧ w'.addr = (if isHi then t367 else t351) ∧ w'.elem = { view := 3, indices := [t40, t352, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t378 grp ∧ w'.addr = (if isHi then t398 else t382) ∧ w'.elem = { view := 3, indices := [t40, t383, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t409 grp ∧ w'.addr = (if isHi then t429 else t413) ∧ w'.elem = { view := 3, indices := [t40, t414, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t440 grp ∧ w'.addr = (if isHi then t460 else t444) ∧ w'.elem = { view := 3, indices := [t40, t445, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t471 grp ∧ w'.addr = (if isHi then t476 else t475) ∧ w'.elem = { view := 4, indices := [t40, t210, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t477 grp ∧ w'.addr = (if isHi then t481 else t480) ∧ w'.elem = { view := 4, indices := [t40, t259, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t482 grp ∧ w'.addr = (if isHi then t486 else t485) ∧ w'.elem = { view := 4, indices := [t40, t290, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t487 grp ∧ w'.addr = (if isHi then t491 else t490) ∧ w'.elem = { view := 4, indices := [t40, t321, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t492 grp ∧ w'.addr = (if isHi then t496 else t495) ∧ w'.elem = { view := 4, indices := [t40, t352, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t497 grp ∧ w'.addr = (if isHi then t501 else t500) ∧ w'.elem = { view := 4, indices := [t40, t383, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t502 grp ∧ w'.addr = (if isHi then t506 else t505) ∧ w'.elem = { view := 4, indices := [t40, t414, t41, if isHi then t238 else t213] }) ∨
        (w'.guard = SymTerm.app2 (Fn2.pbin PBin.and) t507 grp ∧ w'.addr = (if isHi then t511 else t510) ∧ w'.elem = { view := 4, indices := [t40, t445, t41, if isHi then t238 else t213] }) := by
    intro w' hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
    clear hw'
    revert hi
    match i with
    | 0 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inl (⟨rfl, rfl, rfl⟩)⟩
    | 1 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inl (⟨rfl, rfl, rfl⟩)⟩
    | 2 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))⟩
    | 3 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))⟩
    | 4 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))⟩
    | 5 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))⟩
    | 6 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))⟩
    | 7 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))⟩
    | 8 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))⟩
    | 9 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))⟩
    | 10 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))⟩
    | 11 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))⟩
    | 12 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))⟩
    | 13 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))⟩
    | 14 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))⟩
    | 15 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))⟩
    | 16 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))⟩
    | 17 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))⟩
    | 18 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))⟩
    | 19 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))⟩
    | 20 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))⟩
    | 21 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))⟩
    | 22 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))⟩
    | 23 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))⟩
    | 24 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))⟩
    | 25 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))⟩
    | 26 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))⟩
    | 27 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))⟩
    | 28 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 29 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 30 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 31 => intro _; exact ⟨rfl, rfl, rfl, rfl, t199, Or.inl rfl, true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 32 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inl (⟨rfl, rfl, rfl⟩)⟩
    | 33 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inl (⟨rfl, rfl, rfl⟩)⟩
    | 34 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))⟩
    | 35 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))⟩
    | 36 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))⟩
    | 37 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))⟩
    | 38 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))⟩
    | 39 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))⟩
    | 40 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))⟩
    | 41 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))⟩
    | 42 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))⟩
    | 43 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))⟩
    | 44 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))⟩
    | 45 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))⟩
    | 46 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))⟩
    | 47 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))⟩
    | 48 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))⟩
    | 49 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))⟩
    | 50 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))⟩
    | 51 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))⟩
    | 52 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))⟩
    | 53 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))⟩
    | 54 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))⟩
    | 55 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))⟩
    | 56 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))⟩
    | 57 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))⟩
    | 58 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))⟩
    | 59 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))⟩
    | 60 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 61 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 62 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 63 => intro _; exact ⟨rfl, rfl, rfl, rfl, t514, Or.inr (Or.inl rfl), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 64 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inl (⟨rfl, rfl, rfl⟩)⟩
    | 65 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inl (⟨rfl, rfl, rfl⟩)⟩
    | 66 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))⟩
    | 67 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))⟩
    | 68 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))⟩
    | 69 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))⟩
    | 70 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))⟩
    | 71 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))⟩
    | 72 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))⟩
    | 73 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))⟩
    | 74 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))⟩
    | 75 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))⟩
    | 76 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))⟩
    | 77 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))⟩
    | 78 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))⟩
    | 79 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))⟩
    | 80 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))⟩
    | 81 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))⟩
    | 82 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))⟩
    | 83 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))⟩
    | 84 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))⟩
    | 85 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))⟩
    | 86 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))⟩
    | 87 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))⟩
    | 88 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))⟩
    | 89 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))⟩
    | 90 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))⟩
    | 91 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))⟩
    | 92 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 93 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 94 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 95 => intro _; exact ⟨rfl, rfl, rfl, rfl, t691, Or.inr (Or.inr (Or.inl rfl)), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 96 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inl (⟨rfl, rfl, rfl⟩)⟩
    | 97 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inl (⟨rfl, rfl, rfl⟩)⟩
    | 98 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))⟩
    | 99 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))⟩
    | 100 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))⟩
    | 101 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))⟩
    | 102 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))⟩
    | 103 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))⟩
    | 104 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))⟩
    | 105 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))⟩
    | 106 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))⟩
    | 107 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))⟩
    | 108 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))⟩
    | 109 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))⟩
    | 110 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))⟩
    | 111 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))⟩
    | 112 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))⟩
    | 113 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))⟩
    | 114 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))⟩
    | 115 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))⟩
    | 116 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))⟩
    | 117 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))⟩
    | 118 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))⟩
    | 119 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))⟩
    | 120 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))⟩
    | 121 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))⟩
    | 122 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))⟩
    | 123 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))⟩
    | 124 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 125 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 126 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 127 => intro _; exact ⟨rfl, rfl, rfl, rfl, t888, Or.inr (Or.inr (Or.inr (Or.inl rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 128 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inl (⟨rfl, rfl, rfl⟩)⟩
    | 129 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inl (⟨rfl, rfl, rfl⟩)⟩
    | 130 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))⟩
    | 131 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))⟩
    | 132 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))⟩
    | 133 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))⟩
    | 134 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))⟩
    | 135 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))⟩
    | 136 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))⟩
    | 137 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))⟩
    | 138 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))⟩
    | 139 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))⟩
    | 140 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))⟩
    | 141 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))⟩
    | 142 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))⟩
    | 143 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))⟩
    | 144 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))⟩
    | 145 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))⟩
    | 146 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))⟩
    | 147 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))⟩
    | 148 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))⟩
    | 149 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))⟩
    | 150 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))⟩
    | 151 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))⟩
    | 152 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))⟩
    | 153 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))⟩
    | 154 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))⟩
    | 155 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))))))))⟩
    | 156 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 157 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 158 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | 159 => intro _; exact ⟨rfl, rfl, rfl, rfl, t1105, Or.inr (Or.inr (Or.inr (Or.inr rfl))), true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl⟩)))))))))))))))⟩
    | _ + 160 => intro hi; have hlen : (List.take 160 (List.drop 9 summary.writes)).length = 160 := rfl; omega
  intro cid t hgrid
  have hsh := hshape w hw
  rcases hsh with ⟨hbytes, hspan, hloop, hbox, grp, hgrp, isHi, hcases⟩
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have S := extract_lpt_sched C hL hgrid hcuts
  have hsk_pos := C.hseqk_pos; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hD_le := C.hD_le; have hDv_le := C.hDv_le
  have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  have ht_lt : t < 384 := by have := hgrid.2.2.2; rw [show summary.ntid = 384 from rfl] at this; omega
  rcases w with ⟨site, guard, addr, bytes, span, elem, loop, boxElems, atomic, wCta, wThr, wInst, wDom⟩
  dsimp only at hbytes hspan hloop hbox hcases
  subst hbytes; subst hspan; subst hloop; subst hbox
  refine ⟨trivial, ?_⟩
  intro iter _hit box _hbox hgd layout hlay
  set env := cutIterBoxEnv cuts L cid t none iter none box
  have hgrp_gd : HoldsIn env M₀ grp := by
    rcases hcases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
                       ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
    exact (holdsIn_pbin_and_elim hgd).2
  have ht_lo : 128 ≤ t := sz_grp_tid_ge128 ht_lt hgrp hgrp_gd
  obtain ⟨ht166, ht167, ht168, ht169, ht170, ht181, ht229, ht187, ht191, ht215⟩ := sz_tid_eval (L := L) (M₀ := M₀) (cuts := cuts) (cid := cid) (iter := iter) (box := box) ht_lo ht_lt
  set r0 : ℤ := ((t : ℤ) - 128) / 16
  set col : ℤ := ((t : ℤ) - 128) % 16 * 8
  have hr0_rng : 0 ≤ r0 ∧ r0 < 16 := by dsimp only [r0]; omega
  have hcol_rng : 0 ≤ col ∧ col < 128 := by dsimp only [col]; omega
  have hcol8 : col % 8 = 0 := by dsimp only [col]; omega
  have E := eval_lpt_core (t := t) C S none iter none box
  have ht2 := E.ht2; have ht194 := E.ht194; have ht32 := E.ht32; have ht207 := E.ht207; have ht208 := E.ht208; have hnb_eq := S.hnb_eq; have hnbRaw_rng := S.hnbRaw_rng
  have hp1088 : evalInt env M₀ (.var (.param 1088 .w64)) = some (paramInt L 1088 .w64) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1088]
  have hp1096 : evalInt env M₀ (.var (.param 1096 .w32)) = some (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1096, C.hp1096_eq]
  have hp1100 : evalInt env M₀ (.var (.param 1100 .w32)) = some (sz.D : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1100, C.hp1100_eq]
  have hp1112 : evalInt env M₀ (.var (.param 1112 .w64)) = some (paramInt L 1112 .w64) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1112]
  have hp1120 : evalInt env M₀ (.var (.param 1120 .w64)) = some (paramInt L 1120 .w64) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1120]
  have hp1128 : evalInt env M₀ (.var (.param 1128 .w64)) = some (paramInt L 1128 .w64) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1128]
  have hp1136 : evalInt env M₀ (.var (.param 1136 .w64)) = some (paramInt L 1136 .w64) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1136]
  have hp1148 : evalInt env M₀ (.var (.param 1148 .w32)) = some (sz.Dv : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1148, C.hp1148_eq]
  have hp1160 : evalInt env M₀ (.var (.param 1160 .w64)) = some (paramInt L 1160 .w64) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1160]
  have hp1168 : evalInt env M₀ (.var (.param 1168 .w64)) = some (paramInt L 1168 .w64) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1168]
  have hp1176 : evalInt env M₀ (.var (.param 1176 .w64)) = some (paramInt L 1176 .w64) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1176]
  have ht2 := E.ht2; have ht194 := E.ht194; have ht32 := E.ht32; have ht33 := E.ht33
  have ht171 : evalInt env M₀ t191 = some (S.nb * 128) := by structural_eval_dag
  have ht172 : evalInt env M₀ t192 = some ((sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128) := by
    have : evalInt env M₀ t192 = some (((sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht183 : evalInt env M₀ t203 = some (S.nb * 128 + r0) := by
    have : evalInt env M₀ t203 = some ((S.nb * 128 + r0) % 2 ^ 64) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht182 : EvalMod 64 env M₀ t202 (paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) := by
    structural_eval_dag
  have ht465 : EvalMod 64 env M₀ t473 (paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) := by
    structural_eval_dag
  have hgCol_K0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 }) t188 (.var (.param 1100 .w32))) =
      some (if col ≥ (sz.D : ℤ) then 1 else 0) := by
    have hm1 := EvalMod.of_evalInt (w := 32) ht169 (by omega) (by omega)
    have hm2 := EvalMod.of_evalInt (w := 32) hp1100 (by omega) (by omega)
    simpa [Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
      (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
  have hgCol_K : evalInt env M₀ t252 = some (if col ≥ (sz.D : ℤ) then 1 else 0) := by
    have hm1 := EvalMod.of_evalInt (w := 32) ht229 (by omega) (by omega)
    have hm2 := EvalMod.of_evalInt (w := 32) hp1100 (by omega) (by omega)
    simpa [t252, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
      (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
  have hgCol_V : evalInt env M₀ t470 = some (if col ≥ (sz.Dv : ℤ) then 1 else 0) := by
    have hm1 := EvalMod.of_evalInt (w := 32) ht229 (by omega) (by omega)
    have hm2 := EvalMod.of_evalInt (w := 32) hp1148 (by omega) (by omega)
    simpa [t470, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
      (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  (have hbaseG := (holdsIn_pbin_and_elim hgd).1)
  · -- Case 0: isV=false, rOff=0
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t188) (SymTerm.var (Var.param 1100 (Width.w32)))) t193)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t188) (SymTerm.var (Var.param 1100 (Width.w32)))) = some (if col ≥ (sz.D : ℤ) then 1 else 0) := hgCol_K0
    have hgRow : evalInt env M₀ t193 = some (if r0 + 0 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hm1 := EvalMod.of_evalInt (w := 32) ht170 (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t193, Cmp.eval, add_zero] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t210 = some (S.nb * 128 + r0 + 0) := by
      have hm : EvalMod 64 env M₀ t210 (S.nb * 128 + r0 + 0) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t205
        (paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 0) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t205
          (paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 0) * paramInt L 1112 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 0) * paramInt L 1112 .w64) * 2 =
        paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 0) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C false isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 1: isV=false, rOff=16
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t252) t253)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t252 = some (if col ≥ (sz.D : ℤ) then 1 else 0) := hgCol_K
    have hgRow : evalInt env M₀ t253 = some (if r0 + 16 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 16)) = some (r0 + 16) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 16)) = some ((r0 + 16) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t253, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t259 = some (S.nb * 128 + r0 + 16) := by
      have hm : EvalMod 64 env M₀ t259 (S.nb * 128 + r0 + 16) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t258
        (paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 16) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t258
          (paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 16) * paramInt L 1112 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 16) * paramInt L 1112 .w64) * 2 =
        paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 16) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C false isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 2: isV=false, rOff=32
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t252) t284)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t252 = some (if col ≥ (sz.D : ℤ) then 1 else 0) := hgCol_K
    have hgRow : evalInt env M₀ t284 = some (if r0 + 32 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 32)) = some (r0 + 32) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 32)) = some ((r0 + 32) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t284, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t290 = some (S.nb * 128 + r0 + 32) := by
      have hm : EvalMod 64 env M₀ t290 (S.nb * 128 + r0 + 32) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t289
        (paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 32) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t289
          (paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 32) * paramInt L 1112 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 32) * paramInt L 1112 .w64) * 2 =
        paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 32) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C false isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 3: isV=false, rOff=48
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t252) t315)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t252 = some (if col ≥ (sz.D : ℤ) then 1 else 0) := hgCol_K
    have hgRow : evalInt env M₀ t315 = some (if r0 + 48 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 48)) = some (r0 + 48) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 48)) = some ((r0 + 48) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t315, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t321 = some (S.nb * 128 + r0 + 48) := by
      have hm : EvalMod 64 env M₀ t321 (S.nb * 128 + r0 + 48) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t320
        (paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 48) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t320
          (paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 48) * paramInt L 1112 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 48) * paramInt L 1112 .w64) * 2 =
        paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 48) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C false isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 4: isV=false, rOff=64
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t252) t346)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t252 = some (if col ≥ (sz.D : ℤ) then 1 else 0) := hgCol_K
    have hgRow : evalInt env M₀ t346 = some (if r0 + 64 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 64)) = some (r0 + 64) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 64)) = some ((r0 + 64) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t346, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t352 = some (S.nb * 128 + r0 + 64) := by
      have hm : EvalMod 64 env M₀ t352 (S.nb * 128 + r0 + 64) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t351
        (paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 64) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t351
          (paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 64) * paramInt L 1112 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 64) * paramInt L 1112 .w64) * 2 =
        paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 64) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C false isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 5: isV=false, rOff=80
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t252) t377)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t252 = some (if col ≥ (sz.D : ℤ) then 1 else 0) := hgCol_K
    have hgRow : evalInt env M₀ t377 = some (if r0 + 80 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 80)) = some (r0 + 80) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 80)) = some ((r0 + 80) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t377, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t383 = some (S.nb * 128 + r0 + 80) := by
      have hm : EvalMod 64 env M₀ t383 (S.nb * 128 + r0 + 80) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t382
        (paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 80) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t382
          (paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 80) * paramInt L 1112 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 80) * paramInt L 1112 .w64) * 2 =
        paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 80) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C false isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 6: isV=false, rOff=96
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t252) t408)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t252 = some (if col ≥ (sz.D : ℤ) then 1 else 0) := hgCol_K
    have hgRow : evalInt env M₀ t408 = some (if r0 + 96 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 96)) = some (r0 + 96) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 96)) = some ((r0 + 96) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t408, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t414 = some (S.nb * 128 + r0 + 96) := by
      have hm : EvalMod 64 env M₀ t414 (S.nb * 128 + r0 + 96) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t413
        (paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 96) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t413
          (paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 96) * paramInt L 1112 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 96) * paramInt L 1112 .w64) * 2 =
        paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 96) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C false isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 7: isV=false, rOff=112
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t252) t439)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t252 = some (if col ≥ (sz.D : ℤ) then 1 else 0) := hgCol_K
    have hgRow : evalInt env M₀ t439 = some (if r0 + 112 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 112)) = some (r0 + 112) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 112)) = some ((r0 + 112) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t439, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t445 = some (S.nb * 128 + r0 + 112) := by
      have hm : EvalMod 64 env M₀ t445 (S.nb * 128 + r0 + 112) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t444
        (paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 112) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t444
          (paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 112) * paramInt L 1112 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1088 .w64 + ((paramInt L 1120 .w64 * S.h + col + paramInt L 1128 .w64 * S.b) + (S.nb * 128 + r0 + 112) * paramInt L 1112 .w64) * 2 =
        paramInt L 1088 .w64 + (S.b * paramInt L 1128 .w64 + (S.nb * 128 + r0 + 112) * paramInt L 1112 .w64 + S.h * paramInt L 1120 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C false isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 8: isV=true, rOff=0
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t470) t193)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t470 = some (if col ≥ (sz.Dv : ℤ) then 1 else 0) := hgCol_V
    have hgRow : evalInt env M₀ t193 = some (if r0 + 0 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hm1 := EvalMod.of_evalInt (w := 32) ht170 (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t193, Cmp.eval, add_zero] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t210 = some (S.nb * 128 + r0 + 0) := by
      have hm : EvalMod 64 env M₀ t210 (S.nb * 128 + r0 + 0) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t475
        (paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 0) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t475
          (paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 0) * paramInt L 1160 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 0) * paramInt L 1160 .w64) * 2 =
        paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 0) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C true isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 9: isV=true, rOff=16
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t470) t253)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t470 = some (if col ≥ (sz.Dv : ℤ) then 1 else 0) := hgCol_V
    have hgRow : evalInt env M₀ t253 = some (if r0 + 16 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 16)) = some (r0 + 16) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 16)) = some ((r0 + 16) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t253, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t259 = some (S.nb * 128 + r0 + 16) := by
      have hm : EvalMod 64 env M₀ t259 (S.nb * 128 + r0 + 16) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t480
        (paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 16) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t480
          (paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 16) * paramInt L 1160 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 16) * paramInt L 1160 .w64) * 2 =
        paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 16) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C true isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 10: isV=true, rOff=32
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t470) t284)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t470 = some (if col ≥ (sz.Dv : ℤ) then 1 else 0) := hgCol_V
    have hgRow : evalInt env M₀ t284 = some (if r0 + 32 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 32)) = some (r0 + 32) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 32)) = some ((r0 + 32) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t284, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t290 = some (S.nb * 128 + r0 + 32) := by
      have hm : EvalMod 64 env M₀ t290 (S.nb * 128 + r0 + 32) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t485
        (paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 32) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t485
          (paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 32) * paramInt L 1160 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 32) * paramInt L 1160 .w64) * 2 =
        paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 32) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C true isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 11: isV=true, rOff=48
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t470) t315)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t470 = some (if col ≥ (sz.Dv : ℤ) then 1 else 0) := hgCol_V
    have hgRow : evalInt env M₀ t315 = some (if r0 + 48 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 48)) = some (r0 + 48) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 48)) = some ((r0 + 48) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t315, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t321 = some (S.nb * 128 + r0 + 48) := by
      have hm : EvalMod 64 env M₀ t321 (S.nb * 128 + r0 + 48) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t490
        (paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 48) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t490
          (paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 48) * paramInt L 1160 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 48) * paramInt L 1160 .w64) * 2 =
        paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 48) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C true isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 12: isV=true, rOff=64
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t470) t346)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t470 = some (if col ≥ (sz.Dv : ℤ) then 1 else 0) := hgCol_V
    have hgRow : evalInt env M₀ t346 = some (if r0 + 64 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 64)) = some (r0 + 64) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 64)) = some ((r0 + 64) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t346, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t352 = some (S.nb * 128 + r0 + 64) := by
      have hm : EvalMod 64 env M₀ t352 (S.nb * 128 + r0 + 64) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t495
        (paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 64) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t495
          (paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 64) * paramInt L 1160 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 64) * paramInt L 1160 .w64) * 2 =
        paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 64) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C true isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 13: isV=true, rOff=80
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t470) t377)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t470 = some (if col ≥ (sz.Dv : ℤ) then 1 else 0) := hgCol_V
    have hgRow : evalInt env M₀ t377 = some (if r0 + 80 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 80)) = some (r0 + 80) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 80)) = some ((r0 + 80) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t377, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t383 = some (S.nb * 128 + r0 + 80) := by
      have hm : EvalMod 64 env M₀ t383 (S.nb * 128 + r0 + 80) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t500
        (paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 80) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t500
          (paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 80) * paramInt L 1160 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 80) * paramInt L 1160 .w64) * 2 =
        paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 80) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C true isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 14: isV=true, rOff=96
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t470) t408)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t470 = some (if col ≥ (sz.Dv : ℤ) then 1 else 0) := hgCol_V
    have hgRow : evalInt env M₀ t408 = some (if r0 + 96 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 96)) = some (r0 + 96) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 96)) = some ((r0 + 96) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t408, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t414 = some (S.nb * 128 + r0 + 96) := by
      have hm : EvalMod 64 env M₀ t414 (S.nb * 128 + r0 + 96) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t505
        (paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 96) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t505
          (paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 96) * paramInt L 1160 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 96) * paramInt L 1160 .w64) * 2 =
        paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 96) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C true isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)
  · -- Case 15: isV=true, rOff=112
    have hnot : HoldsIn env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.pbin PBin.or) (t470) t439)) := (holdsIn_pbin_and_elim hbaseG).2
    have hgCol : evalInt env M₀ t470 = some (if col ≥ (sz.Dv : ℤ) then 1 else 0) := hgCol_V
    have hgRow : evalInt env M₀ t439 = some (if r0 + 112 ≥ (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) - S.nb * 128 then 1 else 0) := by
      have hradd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 112)) = some (r0 + 112) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t189 (.const 112)) = some ((r0 + 112) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hm1 := EvalMod.of_evalInt (w := 32) hradd (by omega) (by omega)
      have hm2 := EvalMod.of_evalInt (w := 32) ht172 (by omega) (by omega)
      simpa [t439, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32) hm1 hm2
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    obtain ⟨hcol_lt, hrow_lt⟩ := sz_guard_bounds (L := L) (M₀ := M₀) (by omega) (by omega) (by omega) (by omega) hgCol hgRow hnot
    have hrowIdx : evalInt env M₀ t445 = some (S.nb * 128 + r0 + 112) := by
      have hm : EvalMod 64 env M₀ t445 (S.nb * 128 + r0 + 112) := by
        structural_eval_dag; try (rw [hnb_eq]; ring)
      unfold EvalMod at hm; rw [hm]; congr 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have haddr0 : EvalMod 64 env M₀ t510
        (paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 112) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2) := by
      have hraw : EvalMod 64 env M₀ t510
          (paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 112) * paramInt L 1160 .w64) * 2) := by
        structural_eval_dag
      simpa only [show paramInt L 1136 .w64 + ((paramInt L 1168 .w64 * S.h + col + paramInt L 1176 .w64 * S.b) + (S.nb * 128 + r0 + 112) * paramInt L 1160 .w64) * 2 =
        paramInt L 1136 .w64 + (S.b * paramInt L 1176 .w64 + (S.nb * 128 + r0 + 112) * paramInt L 1160 .w64 + S.h * paramInt L 1168 .w64 + col) * 2 by ring] using hraw
    exact sz_finish C true isHi layout hlay hb_rng ⟨by omega, by omega⟩ hh_rng
      (by simp only [Bool.false_eq_true, ite_true, ite_false]; omega) (by omega)
      E.ht39 hrowIdx E.ht40 ht191 ht215 haddr0 (by cases isHi <;> rfl)

private theorem writes_land_tma :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.IterCutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes.drop 169,
        summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have hsk_le := C.hseqk_le; have hNN := C.hNN_eq; have hD_le := C.hD_le; have hDv_le := C.hDv_le
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  dsimp only [summary, List.drop] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[166]: TMA dV lo (site 1695)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf, _, _, _, _, _⟩ := C.htmdV
    have E := eval_lpt_core (t := t) C S none iter (some 8192) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    have ht2 := E.ht2; have ht194 := E.ht194; have ht32 := E.ht32; have ht33 := E.ht33
    have htb := htf.eval_base (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs1 := htf.eval_stride1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs2 := htf.eval_stride2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs3 := htf.eval_stride3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hgd' := (holdsIn_pbin_and_elim hgd).2
    have hgd1 := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd').1).1
    have hd_lt : (box : ℤ) % 64 < (sz.Dv : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.1).2
      have hd_ev : evalInt env M₀ t1299 = some ((box : ℤ) % 64) := by structural_eval_dag
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t1299 (.var (.tmapDim 1408 0))) =
          some (if (box : ℤ) % 64 < (sz.Dv : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hd_ev, evalVal_of_evalInt hd0]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hrow_lt : S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.2).2
      have hrow_ev : evalInt env M₀ t1303 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by
        have : evalInt env M₀ t1303 = some ((S.nb * 128 + (box : ℤ) / 64 % 128) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t1303 (.var (.tmapDim 1408 1))) =
          some (if S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hrow_ev, evalVal_of_evalInt hd1]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have ht1175 : evalInt env M₀ t1319 = some S.h := by
      have : evalInt env M₀ t1319 = some (S.h + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have ht1178 : evalInt env M₀ t1322 = some S.b := by
      have : evalInt env M₀ t1322 = some (S.b + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 4, indices := [t1322, t1317, t1319, t1315] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.nb * 128 + (box : ℤ) / 64 % 128, S.h, (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t1321 t1323) =
        some (((m.base : ℤ) + (box : ℤ) % 64 * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t1321 t1323)
          ((m.base : ℤ) + (box : ℤ) % 64 * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_write_target C true layout hlay htf
      (b := S.b) (j := S.nb * 128 + (box : ℤ) / 64 % 128) (g := S.h) (d := (box : ℤ) % 64)
      hb_rng ⟨by omega, by omega⟩ hh_rng ⟨by omega, by simp only [ite_true]; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[167]: TMA dV hi (site 1698)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf, _, _, _, _, _⟩ := C.htmdV
    have E := eval_lpt_core (t := t) C S none iter (some 8192) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    have ht2 := E.ht2; have ht194 := E.ht194; have ht32 := E.ht32; have ht33 := E.ht33
    have htb := htf.eval_base (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs1 := htf.eval_stride1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs2 := htf.eval_stride2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs3 := htf.eval_stride3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hgd' := (holdsIn_pbin_and_elim hgd).2
    have hgd1 := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd').1).1
    have hd_lt : 64 + (box : ℤ) % 64 < (sz.Dv : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.1).2
      have hd_ev : evalInt env M₀ t1340 = some (64 + (box : ℤ) % 64) := by
        have : evalInt env M₀ t1340 = some ((64 + (box : ℤ) % 64) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t1340 (.var (.tmapDim 1408 0))) =
          some (if 64 + (box : ℤ) % 64 < (sz.Dv : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hd_ev, evalVal_of_evalInt hd0]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hrow_lt : S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.2).2
      have hrow_ev : evalInt env M₀ t1303 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by
        have : evalInt env M₀ t1303 = some ((S.nb * 128 + (box : ℤ) / 64 % 128) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t1303 (.var (.tmapDim 1408 1))) =
          some (if S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hrow_ev, evalVal_of_evalInt hd1]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have ht1175 : evalInt env M₀ t1319 = some S.h := by
      have : evalInt env M₀ t1319 = some (S.h + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have ht1178 : evalInt env M₀ t1322 = some S.b := by
      have : evalInt env M₀ t1322 = some (S.b + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 4, indices := [t1322, t1317, t1319, t1343] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.nb * 128 + (box : ℤ) / 64 % 128, S.h, 64 + (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t1345 t1323) =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t1345 t1323)
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_write_target C true layout hlay htf
      (b := S.b) (j := S.nb * 128 + (box : ℤ) / 64 % 128) (g := S.h) (d := 64 + (box : ℤ) % 64)
      hb_rng ⟨by omega, by omega⟩ hh_rng ⟨by omega, by simp only [ite_true]; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[168]: TMA dK lo (site 1701)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf, _, _, _, _, _⟩ := C.htmdK
    have E := eval_lpt_core (t := t) C S none iter (some 8192) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    have ht2 := E.ht2; have ht194 := E.ht194; have ht32 := E.ht32; have ht33 := E.ht33
    have htb := htf.eval_base (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs1 := htf.eval_stride1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs2 := htf.eval_stride2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs3 := htf.eval_stride3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hgd' := (holdsIn_pbin_and_elim hgd).2
    have hgd1 := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd').1).1
    have hd_lt : (box : ℤ) % 64 < (sz.D : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.1).2
      have hd_ev : evalInt env M₀ t1299 = some ((box : ℤ) % 64) := by structural_eval_dag
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t1299 (.var (.tmapDim 1216 0))) =
          some (if (box : ℤ) % 64 < (sz.D : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hd_ev, evalVal_of_evalInt hd0]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hrow_lt : S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.2).2
      have hrow_ev : evalInt env M₀ t1303 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by
        have : evalInt env M₀ t1303 = some ((S.nb * 128 + (box : ℤ) / 64 % 128) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t1303 (.var (.tmapDim 1216 1))) =
          some (if S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hrow_ev, evalVal_of_evalInt hd1]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have ht1175 : evalInt env M₀ t1319 = some S.h := by
      have : evalInt env M₀ t1319 = some (S.h + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have ht1178 : evalInt env M₀ t1322 = some S.b := by
      have : evalInt env M₀ t1322 = some (S.b + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 3, indices := [t1322, t1317, t1319, t1315] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.nb * 128 + (box : ℤ) / 64 % 128, S.h, (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t1359 t1360) =
        some (((m.base : ℤ) + (box : ℤ) % 64 * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t1359 t1360)
          ((m.base : ℤ) + (box : ℤ) % 64 * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_write_target C false layout hlay htf
      (b := S.b) (j := S.nb * 128 + (box : ℤ) / 64 % 128) (g := S.h) (d := (box : ℤ) % 64)
      hb_rng ⟨by omega, by omega⟩ hh_rng ⟨by omega, by simp only [Bool.false_eq_true, ite_false]; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[169]: TMA dK hi (site 1703)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    obtain ⟨m, s0, s1, s2, htf, _, _, _, _, _⟩ := C.htmdK
    have E := eval_lpt_core (t := t) C S none iter (some 8192) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    have ht2 := E.ht2; have ht194 := E.ht194; have ht32 := E.ht32; have ht33 := E.ht33
    have htb := htf.eval_base (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd0 := htf.eval_dim0 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd1 := htf.eval_dim1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd2 := htf.eval_dim2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hd3 := htf.eval_dim3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs1 := htf.eval_stride1 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs2 := htf.eval_stride2 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have hs3 := htf.eval_stride3 (env := env) (M₀ := M₀) (by simp [env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv])
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hgd' := (holdsIn_pbin_and_elim hgd).2
    have hgd1 := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd').1).1
    have hd_lt : 64 + (box : ℤ) % 64 < (sz.D : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.1).2
      have hd_ev : evalInt env M₀ t1340 = some (64 + (box : ℤ) % 64) := by
        have : evalInt env M₀ t1340 = some ((64 + (box : ℤ) % 64) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t1340 (.var (.tmapDim 1216 0))) =
          some (if 64 + (box : ℤ) % 64 < (sz.D : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hd_ev, evalVal_of_evalInt hd0]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hrow_lt : S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.2).2
      have hrow_ev : evalInt env M₀ t1303 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by
        have : evalInt env M₀ t1303 = some ((S.nb * 128 + (box : ℤ) / 64 % 128) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t1303 (.var (.tmapDim 1216 1))) =
          some (if S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hrow_ev, evalVal_of_evalInt hd1]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have ht1175 : evalInt env M₀ t1319 = some S.h := by
      have : evalInt env M₀ t1319 = some (S.h + (box : ℤ) / 64 / 128 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have ht1178 : evalInt env M₀ t1322 = some S.b := by
      have : evalInt env M₀ t1322 = some (S.b + (box : ℤ) / 64 / 128 / 1 % 1) := by structural_eval_dag
      rw [this]; simp only [Int.emod_one, add_zero]
    have hidx : ({ view := 3, indices := [t1322, t1317, t1319, t1343] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.nb * 128 + (box : ℤ) / 64 % 128, S.h, 64 + (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t1362 t1360) =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t1362 t1360)
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) := by structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_write_target C false layout hlay htf
      (b := S.b) (j := S.nb * 128 + (box : ℤ) / 64 % 128) (g := S.h) (d := 64 + (box : ℤ) % 64)
      hb_rng ⟨by omega, by omega⟩ hh_rng ⟨by omega, by simp only [Bool.false_eq_true, ite_false]; omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  · cases hw


theorem writes_land : summary.IterBoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw
  have hsplit : summary.writes = summary.writes.take 9 ++ (summary.writes.drop 9).take 160 ++ summary.writes.drop 169 := by
    rw [List.append_assoc, ← List.drop_drop (i := 160) (j := 9), List.take_append_drop, List.take_append_drop]
  rw [hsplit, List.mem_append, List.mem_append] at hw
  rcases hw with (h | h) | h
  · exact writes_land_dq L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w h
  · exact writes_land_sz L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w h
  · exact writes_land_tma L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w h

end StructuralProofs

end FA_3.FlashAttnBwdSm90.e671f468a0.Structural
