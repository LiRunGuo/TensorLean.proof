import FA3.FlashAttnBwdSm90.sm90_4a765dea3e.Internal.Structural.Core

/-! Write-event landing proofs for `FA-3/FlashAttnBwdSm90` (`4a765dea3e`, GQA, causal, deterministic). -/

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
  have hsub47 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t47) =
      some ((sz.NM : ℤ) - E.mMin) := by
    have hs := EvalMod.sub (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega))
      (EvalMod.of_evalInt (w := 32) ht47 hm_rng.1 (by omega))
    unfold EvalMod at hs; simp only [Width.bits] at hs
    rw [hs]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hand47 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 })
      (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t47) (SymTerm.const 1)) =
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
    have hidx : ({ view := 0, indices := [t39, t40, t50, t56] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + E.mMin * 64,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 8 * 8 + (box : ℤ) / 4096 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hd8192]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 64 .w64)) t37) t38) =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + E.mMin * 8192 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 64 .w64)) t37) t38)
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
    have hidx : ({ view := 0, indices := [t39, t40, t87, t92] } : ViewElem).indicesAt env M₀ =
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
    have hp8 : evalInt env0 M₀ (.var (.param 8 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env0 M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have ht5_0 : evalInt env0 M₀ t5 = some (sz.NM : ℤ) := E0.ht5
    have ht466 : evalInt env0 M₀ t466 = some ((sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ)) := by structural_eval_dag
    have ht470 : evalInt env0 M₀ t470 = some (((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z101, hz101_0, hz101_nn, hz101_lt⟩ := extract_cut_s64_lt (tc := t101) (ts := t496) rfl ht466
      (hcuts _ (List.getElem_mem (show 10 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 11 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    obtain ⟨z102, hz102_0, hz102_nn, hz102_le⟩ := extract_cut_s32_le (tc := t102) (ts := t497) rfl ht470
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
    have hz_sum_lt : z102 + z101 < (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by nlinarith
    have hidx : ({ view := 5, indices := [SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) t102) t101] } : ViewElem).indicesAt env M₀ =
        some [z102 + z101] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t104 = some ((paramInt L 1000 .w64 + (z102 + z101) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t104 (paramInt L 1000 .w64 + (z102 + z101) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_semaphore_write_target C layout hlay (k := z102 + z101) (by omega) hz_sum_lt rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[3]: loop dQaccum tile0 lo (site 2172)
    obtain ⟨htc, h106_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2139, entry := t106 }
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
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t44
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t117 (SymTerm.const 64))) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t44
              (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t117 (SymTerm.const 64))) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                (1 + (iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_true ht114 hbr
      · rw [if_neg hodd] at ht114
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t44 t118) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t44 t118) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                ((iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_false ht114 hbr
    have hidx : ({ view := 0, indices := [t39, t40, t119, t56] } : ViewElem).indicesAt env M₀ =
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
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2139, entry := t106 }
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
    have hidx : ({ view := 0, indices := [t39, t40, SymTerm.app3 Fn3.selp t114 t140 t141, SymTerm.app3 Fn3.selp t114 t146 t92] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64,
          (4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, ht39, ht40, hsel_i, hsel_d,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t132 t38) =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ)) * 8192 + (4096 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t132 t38)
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
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2139, entry := t106 }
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
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1000]
    have ht5 : evalInt env M₀ t5 = some (sz.NM : ℤ) := E.ht5
    have ht466 : evalInt env M₀ t466 = some ((sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ)) := by structural_eval_dag
    have ht475 : evalInt env M₀ t475 = some (((sz.NM : ℤ) - 2) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z101, hz101, hz101_0, hz101_lt⟩ := extract_cut_s64_lt (tc := t101) (ts := t496) rfl ht466
      (hcuts _ (List.getElem_mem (show 10 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 11 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    obtain ⟨z153, hz153, hz153_0, hz153_le⟩ := extract_cut_s32_le (tc := t153) (ts := t498) rfl ht475
      (hcuts _ (List.getElem_mem (show 14 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 15 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    have hz_sum_lt : z153 + z101 < (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by nlinarith
    have hidx : ({ view := 5, indices := [SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) t153) t101] } : ViewElem).indicesAt env M₀ =
        some [z153 + z101] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t155 = some ((paramInt L 1000 .w64 + (z153 + z101) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t155 (paramInt L 1000 .w64 + (z153 + z101) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_semaphore_write_target C layout hlay (k := z153 + z101) (by omega) hz_sum_lt rfl
    rw [henv_eq]
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[6]: loop dQaccum tile1 lo (site 2227)
    obtain ⟨htc, h106_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2139, entry := t106 }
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
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t44
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t156 (SymTerm.const 64))) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t44
              (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t156 (SymTerm.const 64))) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                (2 + (iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_true ht114 hbr
      · rw [if_neg hodd] at ht114
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t44
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t157 (SymTerm.const 64))) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t44
              (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t157 (SymTerm.const 64))) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                (1 + (iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_false ht114 hbr
    have hidx : ({ view := 0, indices := [t39, t40, t158, t56] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 8 * 8 + (box : ℤ) / 4096 % 2 * 64] := by
      structural_eval_indices <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t132 (SymTerm.const 16384)) t38) =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ) + 1) * 8192 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t132 (SymTerm.const 16384)) t38)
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
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2139, entry := t106 }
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
    have hidx : ({ view := 0, indices := [t39, t40,
          SymTerm.app3 Fn3.selp t114 (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t167 t168) t169) t140,
          SymTerm.app3 Fn3.selp t114 (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t172 t173) t146] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64,
          (4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, ht39, ht40, hsel_i, hsel_d,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t132 (SymTerm.const 32768)) t38) =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ) + 1) * 8192 + (4096 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t132 (SymTerm.const 32768)) t38)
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
    set loop0 : Option LoopSummary := some { depth := 0, trips := t123, tripsHold := t124, site := 2139, entry := t106 }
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
    have hp8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_8, C.hp8_eq]
    have hp992 : evalInt env M₀ (.var (.param 992 .w32)) = some (sz.B : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_992, C.hp992_eq]
    have hp1000 : evalInt env M₀ (.var (.param 1000 .w64)) = some (paramInt L 1000 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1000]
    have ht5 : evalInt env M₀ t5 = some (sz.NM : ℤ) := E.ht5
    have ht466 : evalInt env M₀ t466 = some ((sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ)) := by structural_eval_dag
    have ht470 : evalInt env M₀ t470 = some (((sz.NM : ℤ) - 1) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) := by structural_eval_dag
    obtain ⟨z101, hz101, hz101_0, hz101_lt⟩ := extract_cut_s64_lt (tc := t101) (ts := t496) rfl ht466
      (hcuts _ (List.getElem_mem (show 10 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 11 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    obtain ⟨z180, hz180, hz180_0, hz180_le⟩ := extract_cut_s32_le (tc := t180) (ts := t499) rfl ht470
      (hcuts _ (List.getElem_mem (show 16 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
      (hcuts _ (List.getElem_mem (show 17 < summary.cutFacts.length by decide)) cid t iter hgrid hiter64)
    have hz_sum_lt : z180 + z101 < (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by nlinarith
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

private theorem writes_land_dkv_accum :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.IterCutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes.drop 9, summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw cid t hgrid
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have S := extract_lpt_sched C hL hgrid hcuts
  have hB_pos := C.hB_pos; have hHk_pos := C.hHk_pos; have hG_pos := S.hG_pos
  have hsk_pos := C.hseqk_pos; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng; have hnbRaw_rng := S.hnbRaw_rng
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  have hHk_lt31 : (sz.Hk : ℤ) < 2 ^ 31 := by
    have : sz.Hk * 1 ≤ sz.Hk * sz.G := Nat.mul_le_mul_left sz.Hk hG_pos; omega
  have hNN_BHk_le : (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) ≤ 2 ^ 31 := by exact_mod_cast C.hNN_B_Hk_le
  have hg_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
  have hg_lt : S.h / (sz.G : ℤ) < (sz.Hk : ℤ) := by
    rw [Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < sz.G)]
    have : S.h < (sz.Hk : ℤ) * (sz.G : ℤ) := by exact_mod_cast hh_rng.2
    exact this
  have hg_lt31 : S.h / (sz.G : ℤ) < 2 ^ 31 := by
    have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self (sz.G : ℤ) hh_rng.1; omega
  dsimp only [summary, List.drop] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[9]: dVaccum (site 1557, view 2)
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox _hgd layout hlay
    have hbox_lt : (box : ℤ) < 16384 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 16384) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 16384) box
    have ht2 := E.ht2; have ht8 := E.ht8; have ht39 := E.ht39
    have ht192 := E.ht192; have ht193 := E.ht193; have ht194 := E.ht194; have ht198 := E.ht198; have ht201 := E.ht201
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp1128 : evalInt env M₀ (.var (.param 1128 .w64)) = some (paramInt L 1128 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1128]
    have hp1152 : evalInt env M₀ (.var (.param 1152 .w64)) = some (paramInt L 1152 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1152]
    have hp1160 : evalInt env M₀ (.var (.param 1160 .w64)) = some (paramInt L 1160 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1160]
    have hp1268 : evalInt env M₀ (.var (.param 1268 .w32)) = some (sz.NN : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1268, C.hp1268_eq]
    have hnb_eq := S.hnb_eq
    have hd16384 : (box : ℤ) / 16384 = 0 := by omega
    have hidx : ({ view := 2, indices := [t39, t198, t203, t204] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h / (sz.G : ℤ),
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 8192 % 2 * 64) + S.nb * 128,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 16 * 8] := by
      structural_eval_indices <;> (try simp only [hd16384]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t197 =
        some ((paramInt L 1128 .w64 + (S.b * paramInt L 1160 .w64 + S.h / (sz.G : ℤ) * paramInt L 1152 .w64 + S.nb * 16384 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t197
          (paramInt L 1128 .w64 + (S.b * paramInt L 1160 .w64 + S.h / (sz.G : ℤ) * paramInt L 1152 .w64 + S.nb * 16384 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dv_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (g := S.h / (sz.G : ℤ)) (nBlock := S.nb) (k := (box : ℤ)) hb_rng ⟨hg_nn, hg_lt⟩ hnb_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[10]: dv_semaphore (site 1564, view 7, t225 + t226, param 1192)
    refine ⟨trivial, ?_⟩
    intro iter _hit box _hbox _hgd layout hlay
    set env := cutIterBoxEnv cuts L cid t none iter none box
    set env0 := cutIter0Env cuts L cid t 0
    have E := eval_lpt_core (t := t) C S none iter none box
    have E0 := eval_lpt_core_iter0 (t := t) C S 0
    have hp16 : evalInt env0 M₀ (.var (.param 16 .w32)) = some (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_16, C.hp16_eq]
    have hp1100 : evalInt env0 M₀ (.var (.param 1100 .w32)) = some (sz.Hk : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1100, C.hp1100_eq]
    have hp1200 : evalInt env0 M₀ (.var (.param 1200 .w32)) = some (sz.B : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1200, C.hp1200_eq]
    have ht485 : evalInt env0 M₀ t485 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    have ht490 : evalInt env0 M₀ t490 = some (((sz.NN : ℤ) - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
      have : evalInt env0 M₀ t490 = some ((((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
        structural_eval_dag
      rw [this]; congr 1; rw [show ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 = (sz.NN : ℤ) by omega]
    obtain ⟨z225, hz225_0, hz225_nn, hz225_lt⟩ := extract_cut_s64_lt (tc := t225) (ts := t500) rfl ht485
      (hcuts _ (List.getElem_mem (show 18 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 19 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    obtain ⟨z226, hz226_0, hz226_nn, hz226_le⟩ := extract_cut_s32_le (tc := t226) (ts := t501) rfl ht490
      (hcuts _ (List.getElem_mem (show 20 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 21 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    have ht1_e : evalInt env M₀ t1 = some (cid.x : ℤ) := E.ht1
    have ht1_0 : evalInt env0 M₀ t1 = some (cid.x : ℤ) := E0.ht1
    have hz225 : evalInt env M₀ t225 = some z225 := by
      rw [← hz225_0, t225]; simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht1_e, evalVal_of_evalInt ht1_0]; rfl
    have hz226 : evalInt env M₀ t226 = some z226 := by
      rw [← hz226_0, t226]; simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht1_e, evalVal_of_evalInt ht1_0]; rfl
    have hp1192 : evalInt env M₀ (.var (.param 1192 .w64)) = some (paramInt L 1192 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1192]
    have hz_sum_lt : z226 + z225 < (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) := by nlinarith
    have hidx : ({ view := 7, indices := [t229] } : ViewElem).indicesAt env M₀ = some [z226 + z225] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t228 = some ((paramInt L 1192 .w64 + (z226 + z225) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t228 (paramInt L 1192 .w64 + (z226 + z225) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dv_semaphore_write_target C layout hlay (k := z226 + z225) (by omega) hz_sum_lt rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[11]: dKaccum (site 1596, view 1)
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox _hgd layout hlay
    have hbox_lt : (box : ℤ) < 16384 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 16384) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 16384) box
    have ht2 := E.ht2; have ht8 := E.ht8; have ht39 := E.ht39
    have ht192 := E.ht192; have ht193 := E.ht193; have ht194 := E.ht194; have ht198 := E.ht198; have ht201 := E.ht201
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp1088 : evalInt env M₀ (.var (.param 1088 .w64)) = some (paramInt L 1088 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1088]
    have hp1112 : evalInt env M₀ (.var (.param 1112 .w64)) = some (paramInt L 1112 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1112]
    have hp1120 : evalInt env M₀ (.var (.param 1120 .w64)) = some (paramInt L 1120 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1120]
    have hp1268 : evalInt env M₀ (.var (.param 1268 .w32)) = some (sz.NN : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1268, C.hp1268_eq]
    have hnb_eq := S.hnb_eq
    have hd16384 : (box : ℤ) / 16384 = 0 := by omega
    have hidx : ({ view := 1, indices := [t39, t198, t203, t204] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h / (sz.G : ℤ),
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 8192 % 2 * 64) + S.nb * 128,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 16 * 8] := by
      structural_eval_indices <;> (try simp only [hd16384]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t231 =
        some ((paramInt L 1088 .w64 + (S.b * paramInt L 1120 .w64 + S.h / (sz.G : ℤ) * paramInt L 1112 .w64 + S.nb * 16384 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t231
          (paramInt L 1088 .w64 + (S.b * paramInt L 1120 .w64 + S.h / (sz.G : ℤ) * paramInt L 1112 .w64 + S.nb * 16384 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dk_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (g := S.h / (sz.G : ℤ)) (nBlock := S.nb) (k := (box : ℤ)) hb_rng ⟨hg_nn, hg_lt⟩ hnb_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[12]: dk_semaphore (site 1603, view 6, t225 + t226, param 1184)
    refine ⟨trivial, ?_⟩
    intro iter _hit box _hbox _hgd layout hlay
    set env := cutIterBoxEnv cuts L cid t none iter none box
    set env0 := cutIter0Env cuts L cid t 0
    have E := eval_lpt_core (t := t) C S none iter none box
    have E0 := eval_lpt_core_iter0 (t := t) C S 0
    have hp16 : evalInt env0 M₀ (.var (.param 16 .w32)) = some (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_16, C.hp16_eq]
    have hp1100 : evalInt env0 M₀ (.var (.param 1100 .w32)) = some (sz.Hk : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1100, C.hp1100_eq]
    have hp1200 : evalInt env0 M₀ (.var (.param 1200 .w32)) = some (sz.B : ℤ) := by
      simp [env0, evalInt, SymTerm.evalVal, cutIter0Env, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1200, C.hp1200_eq]
    have ht485 : evalInt env0 M₀ t485 = some ((sz.B : ℤ) * (sz.Hk : ℤ)) := by structural_eval_dag
    have ht490 : evalInt env0 M₀ t490 = some (((sz.NN : ℤ) - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
      have : evalInt env0 M₀ t490 = some ((((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 - 1) * (sz.B : ℤ) * (sz.Hk : ℤ)) := by
        structural_eval_dag
      rw [this]; congr 1; rw [show ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 128 - 1) / 128 = (sz.NN : ℤ) by omega]
    obtain ⟨z225, hz225_0, hz225_nn, hz225_lt⟩ := extract_cut_s64_lt (tc := t225) (ts := t500) rfl ht485
      (hcuts _ (List.getElem_mem (show 18 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 19 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    obtain ⟨z226, hz226_0, hz226_nn, hz226_le⟩ := extract_cut_s32_le (tc := t226) (ts := t501) rfl ht490
      (hcuts _ (List.getElem_mem (show 20 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
      (hcuts _ (List.getElem_mem (show 21 < summary.cutFacts.length by decide)) cid t 0 hgrid (by norm_num))
    have ht1_e : evalInt env M₀ t1 = some (cid.x : ℤ) := E.ht1
    have ht1_0 : evalInt env0 M₀ t1 = some (cid.x : ℤ) := E0.ht1
    have hz225 : evalInt env M₀ t225 = some z225 := by
      rw [← hz225_0, t225]; simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht1_e, evalVal_of_evalInt ht1_0]; rfl
    have hz226 : evalInt env M₀ t226 = some z226 := by
      rw [← hz226_0, t226]; simp only [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht1_e, evalVal_of_evalInt ht1_0]; rfl
    have hp1184 : evalInt env M₀ (.var (.param 1184 .w64)) = some (paramInt L 1184 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1184]
    have hz_sum_lt : z226 + z225 < (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ) := by nlinarith
    have hidx : ({ view := 6, indices := [t229] } : ViewElem).indicesAt env M₀ = some [z226 + z225] := by
      structural_eval_indices <;> nlinarith
    have haddr : evalInt env M₀ t232 = some ((paramInt L 1184 .w64 + (z226 + z225) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t232 (paramInt L 1184 .w64 + (z226 + z225) * 4) := by
        structural_eval_dag; try nlinarith
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dk_semaphore_write_target C layout hlay (k := z226 + z225) (by omega) hz_sum_lt rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, Or.inl hres⟩
  exact False.elim (List.not_mem_nil hw)

theorem writes_land : summary.IterBoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw
  have hsplit : w ∈ summary.writes.take 9 ∨ w ∈ summary.writes.drop 9 := by
    rw [← List.mem_append, List.take_append_drop]; exact hw
  rcases hsplit with h | h
  · exact writes_land_dq L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w h
  · exact writes_land_dkv_accum L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w h

end StructuralProofs

end FA_3.FlashAttnBwdSm90.«4a765dea3e».Structural
