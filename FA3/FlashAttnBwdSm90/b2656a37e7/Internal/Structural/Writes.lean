import FA3.FlashAttnBwdSm90.b2656a37e7.Internal.Structural.Core

/-! Write-event landing proofs for `FA-3/FlashAttnBwdSm90` (`b2656a37e7`). -/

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

private theorem eval_t16_t102_t97 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat} (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid)
    (loop : Option LoopSummary) (iter : Nat) (boxElems : Option Nat) (boxElem : Nat) :
    let env := cutIterBoxEnv cuts L cid t loop iter boxElems boxElem
    let E := eval_lpt_core (t := t) C S loop iter boxElems boxElem
    E.mMin + 2 ≤ (sz.NM : ℤ) →
    evalInt env M₀ t16 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) ∧
    evalInt env M₀ t102 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) ∧
    evalInt env M₀ t97 = some (E.mMin + ((sz.NM : ℤ) - E.mMin) % 2) ∧
    evalInt env M₀ t98 = some ((E.mMin + ((sz.NM : ℤ) - E.mMin) % 2) * 8192) := by
  intro env E hge2
  have h0_le := C.hseqq_le; have hNM := C.hNM_eq; have hm_rng := E.hmMin_rng
  have ht5 := E.ht5; have ht12 := E.ht12; have ht42 := E.ht42
  have hsub12 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t12) =
      some ((sz.NM : ℤ) - E.mMin) := by
    have hs := EvalMod.sub (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega))
      (EvalMod.of_evalInt (w := 32) ht12 hm_rng.1 (by omega))
    unfold EvalMod at hs; simp only [Width.bits] at hs
    rw [hs]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hand12 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 })
      (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t12) (SymTerm.const 1)) =
      some (((sz.NM : ℤ) - E.mMin) % 2) := by
    rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hsub12, evalVal_of_evalInt (evalInt_const env M₀ 1)]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ite_false,
      Fn2.eval, ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]
    have hmod : ((sz.NM : ℤ) - E.mMin) % 2 ^ 32 = (sz.NM : ℤ) - E.mMin := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have h1 : (1 : ℤ) % 2 ^ 32 = 1 := by norm_num
    rw [h1, show ((1 : ℤ).toNat) = 1 from rfl, Nat.and_one_is_mod]
    have hcast : ((((sz.NM : ℤ) - E.mMin).toNat % 2 : ℕ) : ℤ) = ((sz.NM : ℤ) - E.mMin) % 2 := by omega
    rw [hcast]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht15 : evalInt env M₀ t15 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) := by
    simpa [t15, Cmp.eval] using evalInt_setp_eq_mod (bas := .b) (w := .w32)
      (EvalMod.of_evalInt (w := 32) hand12 (by omega) (by omega))
      (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega))
      (by omega) (by simp only [Width.bits]; omega) (by omega) (by simp only [Width.bits]; omega)
  have ht16 : evalInt env M₀ t16 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) := by
    rw [t16, evalInt, SymTerm.evalVal, evalVal_of_evalInt ht15, evalVal_of_evalInt (evalInt_const env M₀ 0)]
    split_ifs <;> simp [Fn2.evalVal, Fn2.isData, Fn2.eval]
  have hsub42 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t42) =
      some ((sz.NM : ℤ) - E.mMin) := by
    have hs := EvalMod.sub (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega))
      (EvalMod.of_evalInt (w := 32) ht42 hm_rng.1 (by omega))
    unfold EvalMod at hs; simp only [Width.bits] at hs
    rw [hs]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hand42 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 })
      (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t42) (SymTerm.const 1)) =
      some (((sz.NM : ℤ) - E.mMin) % 2) := by
    rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hsub42, evalVal_of_evalInt (evalInt_const env M₀ 1)]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ite_false,
      Fn2.eval, ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]
    have hmod : ((sz.NM : ℤ) - E.mMin) % 2 ^ 32 = (sz.NM : ℤ) - E.mMin := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have h1 : (1 : ℤ) % 2 ^ 32 = 1 := by norm_num
    rw [h1, show ((1 : ℤ).toNat) = 1 from rfl, Nat.and_one_is_mod]
    have hcast : ((((sz.NM : ℤ) - E.mMin).toNat % 2 : ℕ) : ℤ) = ((sz.NM : ℤ) - E.mMin) % 2 := by omega
    rw [hcast]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht102 : evalInt env M₀ t102 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) := by
    simpa [t102, Cmp.eval] using evalInt_setp_eq_mod (bas := .b) (w := .w32)
      (EvalMod.of_evalInt (w := 32) hand42 (by omega) (by omega))
      (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega))
      (by omega) (by simp only [Width.bits]; omega) (by omega) (by simp only [Width.bits]; omega)
  have ht93 : evalInt env M₀ t93 = some (E.mMin + 1) := by
    have ha := EvalMod.add (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht12 hm_rng.1 (by omega))
      (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega))
    unfold EvalMod at ha; simp only [Width.bits] at ha
    rw [t93, ha]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hnot16 := evalInt_pnot_ite ht16
  have ht97 : evalInt env M₀ t97 = some (E.mMin + ((sz.NM : ℤ) - E.mMin) % 2) := by
    dsimp only [t97]
    by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
    · rw [if_neg (by omega)] at hnot16
      rw [evalInt_selp_false hnot16 ht93, hodd]
    · rw [if_pos hodd] at hnot16
      have hev : ((sz.NM : ℤ) - E.mMin) % 2 = 0 := by omega
      rw [evalInt_selp_true hnot16 ht12, hev, add_zero]
  have ht98 : evalInt env M₀ t98 = some ((E.mMin + ((sz.NM : ℤ) - E.mMin) % 2) * 8192) := by structural_eval_dag
  exact ⟨ht16, ht102, ht97, ht98⟩

private theorem holdsIn_t94_thread {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat} (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid)
    (loop : Option LoopSummary) (iter : Nat) (boxElems : Option Nat) (boxElem : Nat)
    (h94 : HoldsIn (cutIterBoxEnv cuts L cid t loop iter boxElems boxElem) M₀ t94) :
    HoldsIn (cutThreadEnv cuts L cid t) M₀ t94 := by
  set env := cutIterBoxEnv cuts L cid t loop iter boxElems boxElem
  set env0 := cutThreadEnv cuts L cid t
  have henv0 : cutIterBoxEnv cuts L cid t none 0 none 0 = env0 := by
    funext v; simp [env0, cutIterBoxEnv, cutIterEnv, boxEnvAt, LoopSummary.envAt]
  have E := eval_lpt_core (t := t) C S loop iter boxElems boxElem
  set E0 := eval_lpt_core (t := t) C S none 0 none 0
  have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
  have h3a : SymTerm.evalVal env M₀ t3 = some (.int 1) := evalVal_of_evalInt E.ht3
  have h5a : SymTerm.evalVal env M₀ t5 = some (.int (sz.NM : ℤ)) := evalVal_of_evalInt E.ht5
  have h12a : SymTerm.evalVal env M₀ t12 = some (.int E0.mMin) := by rw [← hm_eq]; exact evalVal_of_evalInt E.ht12
  have h3b : SymTerm.evalVal env0 M₀ t3 = some (.int 1) := by rw [← henv0]; exact evalVal_of_evalInt E0.ht3
  have h5b : SymTerm.evalVal env0 M₀ t5 = some (.int (sz.NM : ℤ)) := by rw [← henv0]; exact evalVal_of_evalInt E0.ht5
  have h12b : SymTerm.evalVal env0 M₀ t12 = some (.int E0.mMin) := by rw [← henv0]; exact evalVal_of_evalInt E0.ht12
  have hfn2 : ∀ (f : Fn2) (a b : Option (Val 𝕜)),
      (f = .pbin .and ∨ ∃ c ty, f = .setp c ty) →
      (a.bind fun x => b.bind fun y => Fn2.evalVal env M₀ f x y) =
      (a.bind fun x => b.bind fun y => Fn2.evalVal env0 M₀ f x y) := by
    intro f a b hf
    cases a with | none => rfl | some x => cases b with | none => rfl | some y =>
    rcases hf with rfl | ⟨c, ty, rfl⟩ <;> cases x <;> cases y <;> rfl
  have h13 : SymTerm.evalVal env M₀ t13 = SymTerm.evalVal env0 M₀ t13 := by
    simp only [t13, SymTerm.evalVal, h5a, h12a, h5b, h12b, Option.bind_eq_bind, Option.bind_some]; rfl
  have h14 : SymTerm.evalVal env M₀ t14 = SymTerm.evalVal env0 M₀ t14 := by
    simp only [t14, SymTerm.evalVal, h3a, h3b, h13, Option.bind_eq_bind]
    exact hfn2 _ _ _ (Or.inl rfl)
  have h93 : SymTerm.evalVal env M₀ t93 = SymTerm.evalVal env0 M₀ t93 := by
    simp only [t93, SymTerm.evalVal, h12a, h12b, Option.bind_eq_bind, Option.bind_some]; rfl
  have heq_eq : SymTerm.evalVal env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t5 t93) =
      SymTerm.evalVal env0 M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t5 t93) := by
    simp only [SymTerm.evalVal, h5a, h5b, h93, Option.bind_eq_bind]
    exact hfn2 _ _ _ (Or.inr ⟨_, _, rfl⟩)
  have hnot_eq : SymTerm.evalVal env M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t5 t93)) =
      SymTerm.evalVal env0 M₀ (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t5 t93)) := by
    change (SymTerm.evalVal env M₀ _).bind _ = (SymTerm.evalVal env0 M₀ _).bind _
    rw [heq_eq]
  have heq : SymTerm.evalVal env M₀ t94 = SymTerm.evalVal env0 M₀ t94 := by
    change (SymTerm.evalVal env M₀ t14).bind (fun x => (SymTerm.evalVal env M₀ _).bind fun y => Fn2.evalVal env M₀ (Fn2.pbin PBin.and) x y) =
      (SymTerm.evalVal env0 M₀ t14).bind (fun x => (SymTerm.evalVal env0 M₀ _).bind fun y => Fn2.evalVal env0 M₀ (Fn2.pbin PBin.and) x y)
    rw [h14, hnot_eq]
    exact hfn2 _ _ _ (Or.inl rfl)
  unfold HoldsIn at h94 ⊢
  rwa [← heq]

theorem writes_land : summary.BoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts w hw cid t hgrid
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have S := extract_lpt_sched C hL hgrid hcuts
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hsk_pos := C.hseqk_pos; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng
  have hG_pos := S.hG_pos
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  dsimp only [summary] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[0]: outside-loop dQaccum lo (site 2013)
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 4096) box
    have h14 : HoldsIn env M₀ t14 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).1
    have hm_lt : E.mMin < (sz.NM : ℤ) := E.ht14_imp h14
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht12 := E.ht12; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
    have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
    have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
    have hd8192 : (box : ℤ) / 8192 = 0 := by omega
    have hidx : ({ view := 0, indices := [t35, t36, t45, t51] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + E.mMin * 64,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 8 * 8 + (box : ℤ) / 4096 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hd8192]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 64 .w64)) t33) t34) =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + E.mMin * 8192 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 64 .w64)) t33) t34)
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + E.mMin * 8192 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := E.mMin) (k := (box : ℤ)) hb_rng hh_rng ⟨hm_rng.1, hm_lt⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[1]: outside-loop dQaccum hi (site 2027)
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 4096) box
    have h14 : HoldsIn env M₀ t14 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1).1
    have hm_lt : E.mMin < (sz.NM : ℤ) := E.ht14_imp h14
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht12 := E.ht12; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp64 : evalInt env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_64]
    have hp88 : evalInt env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_88]
    have hp96 : evalInt env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_96]
    have hd8192 : (4096 + (box : ℤ)) / 8192 = 0 := by omega
    have hidx : ({ view := 0, indices := [t35, t36, t82, t87] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + E.mMin * 64,
          (4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64] := by
      structural_eval_indices <;> (try simp only [hd8192]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t75 =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + E.mMin * 8192 + (4096 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t75
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + E.mMin * 8192 + (4096 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := E.mMin) (k := 4096 + (box : ℤ)) hb_rng hh_rng ⟨hm_rng.1, hm_lt⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[2]: loop dQaccum tile0 lo (site 2068)
    obtain ⟨htc, h94_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set loop0 : Option LoopSummary := some { depth := 0, trips := t111, tripsHold := t112, site := 2050, entry := t94 }
    set E := eval_lpt_core (t := t) C S loop0 iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t loop0 iter (some 4096) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h94_env : HoldsIn env M₀ t94 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    have h94_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t94 :=
      holdsIn_t94_thread C S loop0 iter (some 4096) box h94_env
    have hge2_0 := h94_ge2 h94_th
    obtain ⟨hit_half, hm_lt⟩ := hit_lt iter h94_th hit
    rw [← hm_eq] at hge2_0 hit_half hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loop0 iter (some 4096) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loop0 iter (some 4096) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨_, ht102, ht97, ht98⟩ := eval_t16_t102_t97 (t := t) C S loop0 iter (some 4096) box (by rw [hm_def]; exact hge2_0)
    rw [hm_def] at ht102 ht97 ht98
    change evalInt env M₀ _ = _ at ht102 ht97 ht98
    set m0 : ℤ := E.mMin + ((sz.NM : ℤ) - E.mMin) % 2
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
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
    have ht96_ev : evalInt env M₀ t96 = some (if 1 ≤ (iter : ℤ) then 1 else 0) := by
      rw [t96, evalInt, SymTerm.evalVal, evalVal_of_evalInt hit_ev, evalVal_of_evalInt (evalInt_const env M₀ 1)]
      simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
        Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
    have ht103_ev : evalInt env M₀ t103 = some (iter : ℤ) := by
      by_cases h1 : 1 ≤ (iter : ℤ)
      · rw [if_pos h1] at ht96_ev; exact evalInt_selp_true ht96_ev hit_ev
      · rw [if_neg h1] at ht96_ev; rw [t103, evalInt_selp_false ht96_ev (evalInt_const env M₀ 0)]; congr 1; omega
    have hsel_addr : evalInt env M₀ (SymTerm.app3 Fn3.selp t96 t100 t98) = some ((m0 + 2 * (iter : ℤ)) * 8192) := by
      by_cases h1 : 1 ≤ (iter : ℤ)
      · rw [if_pos h1] at ht96_ev
        have ht100 : evalInt env M₀ t100 = some ((m0 + 2 * (iter : ℤ)) * 8192) := by
          have h99 : evalInt env M₀ t99 = some ((iter : ℤ) - 1) := by
            have : evalInt env M₀ t99 = some (((iter : ℤ) - 1) % 2 ^ 64) := by structural_eval_dag
            rw [this]; congr 1; omega
          have : evalInt env M₀ t100 = some ((m0 * 8192 + ((iter : ℤ) - 1) * 16384 + 16384) % 2 ^ 32) := by
            structural_eval_dag
          rw [this]; congr 1; rw [show m0 * 8192 + ((iter : ℤ) - 1) * 16384 + 16384 = (m0 + 2 * (iter : ℤ)) * 8192 by ring]
          exact Int.emod_eq_of_lt (by dsimp only [m0]; omega) (by dsimp only [m0]; omega)
        exact evalInt_selp_true ht96_ev ht100
      · rw [if_neg h1] at ht96_ev
        rw [evalInt_selp_false ht96_ev ht98]; congr 1; omega
    have hd8192 : (box : ℤ) / 8192 = 0 := by omega
    have ht107_ev : evalInt env M₀ t107 =
        some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht102
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t40
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t105 (SymTerm.const 64))) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t40
              (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t105 (SymTerm.const 64))) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                (1 + (iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_true ht102 hbr
      · rw [if_neg hodd] at ht102
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t40 t106) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t40 t106) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                ((iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_false ht102 hbr
    have hidx : ({ view := 0, indices := [t35, t36, t107, t51] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 8 * 8 + (box : ℤ) / 4096 % 2 * 64] := by
      structural_eval_indices <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 64 .w64)) t101) t34) =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ)) * 8192 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 64 .w64)) t101) t34)
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ)) * 8192 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := m0 + 2 * (iter : ℤ)) (k := (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[3]: loop dQaccum tile0 hi (site 2077)
    obtain ⟨htc, h94_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set loop0 : Option LoopSummary := some { depth := 0, trips := t111, tripsHold := t112, site := 2050, entry := t94 }
    set E := eval_lpt_core (t := t) C S loop0 iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t loop0 iter (some 4096) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h94_env : HoldsIn env M₀ t94 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    have h94_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t94 :=
      holdsIn_t94_thread C S loop0 iter (some 4096) box h94_env
    have hge2_0 := h94_ge2 h94_th
    obtain ⟨hit_half, hm_lt⟩ := hit_lt iter h94_th hit
    rw [← hm_eq] at hge2_0 hit_half hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loop0 iter (some 4096) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loop0 iter (some 4096) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨_, ht102, ht97, ht98⟩ := eval_t16_t102_t97 (t := t) C S loop0 iter (some 4096) box (by rw [hm_def]; exact hge2_0)
    rw [hm_def] at ht102 ht97 ht98
    change evalInt env M₀ _ = _ at ht102 ht97 ht98
    set m0 : ℤ := E.mMin + ((sz.NM : ℤ) - E.mMin) % 2
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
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
    have hsel_i : evalInt env M₀ (SymTerm.app3 Fn3.selp t102 t128 t129) =
        some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht102
        have h128 : evalInt env M₀ t128 =
            some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
          have : evalInt env M₀ t128 =
              some (((12288 + (box : ℤ)) / 2 % 2 * 8 + (12288 + (box : ℤ)) / 16 % 8 + (12288 + (box : ℤ)) / 128 % 4 * 16) +
                ((iter : ℤ) * 2 + E.mMin + (12288 + (box : ℤ)) / 8192) * 64) := by structural_eval_dag
          rw [this]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_true ht102 h128
      · rw [if_neg hodd] at ht102
        have h129 : evalInt env M₀ t129 =
            some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64) := by
          have : evalInt env M₀ t129 =
              some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) +
                ((iter : ℤ) * 2 + E.mMin + (4096 + (box : ℤ)) / 8192) * 64) := by structural_eval_dag
          rw [this]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_false ht102 h129
    have hsel_d : evalInt env M₀ (SymTerm.app3 Fn3.selp t102 t134 t87) =
        some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht102
        have h134 : evalInt env M₀ t134 =
            some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
          have : evalInt env M₀ t134 =
              some ((12288 + (box : ℤ)) % 2 + (12288 + (box : ℤ)) / 4 % 4 * 2 + (12288 + (box : ℤ)) / 512 % 8 * 8 + (12288 + (box : ℤ)) / 4096 % 2 * 64) := by
            structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_true ht102 h134
      · rw [if_neg hodd] at ht102
        have h87 : evalInt env M₀ t87 =
            some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
          structural_eval_dag
        exact evalInt_selp_false ht102 h87
    have hidx : ({ view := 0, indices := [t35, t36, SymTerm.app3 Fn3.selp t102 t128 t129, SymTerm.app3 Fn3.selp t102 t134 t87] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ)) * 64,
          (4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, ht35, ht36, hsel_i, hsel_d,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have haddr : evalInt env M₀ t120 =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ)) * 8192 + (4096 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t120
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ)) * 8192 + (4096 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := m0 + 2 * (iter : ℤ)) (k := 4096 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[4]: loop dQaccum tile1 lo (site 2094)
    obtain ⟨htc, h94_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set loop0 : Option LoopSummary := some { depth := 0, trips := t111, tripsHold := t112, site := 2050, entry := t94 }
    set E := eval_lpt_core (t := t) C S loop0 iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t loop0 iter (some 4096) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h94_env : HoldsIn env M₀ t94 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    have h94_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t94 :=
      holdsIn_t94_thread C S loop0 iter (some 4096) box h94_env
    have hge2_0 := h94_ge2 h94_th
    obtain ⟨hit_half, hm_lt⟩ := hit_lt iter h94_th hit
    rw [← hm_eq] at hge2_0 hit_half hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loop0 iter (some 4096) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loop0 iter (some 4096) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨_, ht102, ht97, ht98⟩ := eval_t16_t102_t97 (t := t) C S loop0 iter (some 4096) box (by rw [hm_def]; exact hge2_0)
    rw [hm_def] at ht102 ht97 ht98
    change evalInt env M₀ _ = _ at ht102 ht97 ht98
    set m0 : ℤ := E.mMin + ((sz.NM : ℤ) - E.mMin) % 2
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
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
    have ht141_ev : evalInt env M₀ t141 =
        some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht102
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t40
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t139 (SymTerm.const 64))) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t40
              (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t139 (SymTerm.const 64))) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                (2 + (iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_true ht102 hbr
      · rw [if_neg hodd] at ht102
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t40
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t140 (SymTerm.const 64))) =
            some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t40
              (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) t140 (SymTerm.const 64))) =
              some (((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) +
                (1 + (iter : ℤ) * 2 + E.mMin + (box : ℤ) / 8192) * 64) := by structural_eval_dag
          rw [this, hd8192]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_false ht102 hbr
    have hidx : ({ view := 0, indices := [t35, t36, t141, t51] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 8 * 8 + (box : ℤ) / 4096 % 2 * 64] := by
      structural_eval_indices <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t138 =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ) + 1) * 8192 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t138
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ) + 1) * 8192 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := m0 + 2 * (iter : ℤ) + 1) (k := (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[5]: loop dQaccum tile1 hi (site 2104)
    obtain ⟨htc, h94_ge2, hit_lt⟩ := dq_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set loop0 : Option LoopSummary := some { depth := 0, trips := t111, tripsHold := t112, site := 2050, entry := t94 }
    set E := eval_lpt_core (t := t) C S loop0 iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t loop0 iter (some 4096) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h94_env : HoldsIn env M₀ t94 := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).1).1
    have h94_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t94 :=
      holdsIn_t94_thread C S loop0 iter (some 4096) box h94_env
    have hge2_0 := h94_ge2 h94_th
    obtain ⟨hit_half, hm_lt⟩ := hit_lt iter h94_th hit
    rw [← hm_eq] at hge2_0 hit_half hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loop0 iter (some 4096) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loop0 iter (some 4096) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨_, ht102, ht97, ht98⟩ := eval_t16_t102_t97 (t := t) C S loop0 iter (some 4096) box (by rw [hm_def]; exact hge2_0)
    rw [hm_def] at ht102 ht97 ht98
    change evalInt env M₀ _ = _ at ht102 ht97 ht98
    set m0 : ℤ := E.mMin + ((sz.NM : ℤ) - E.mMin) % 2
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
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
    have hsel_i : evalInt env M₀ (SymTerm.app3 Fn3.selp t102
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t151 t152) t153) t128) =
        some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht102
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t151 t152) t153) =
            some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
              (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t151 t152) t153) =
              some (((20480 + (box : ℤ)) / 2 % 2 * 8 + (20480 + (box : ℤ)) / 16 % 8 + (20480 + (box : ℤ)) / 128 % 4 * 16) +
                ((iter : ℤ) * 2 + E.mMin + (20480 + (box : ℤ)) / 8192) * 64) := by structural_eval_dag
          rw [this]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_true ht102 hbr
      · rw [if_neg hodd] at ht102
        have h128 : evalInt env M₀ t128 =
            some (((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64) := by
          have : evalInt env M₀ t128 =
              some (((12288 + (box : ℤ)) / 2 % 2 * 8 + (12288 + (box : ℤ)) / 16 % 8 + (12288 + (box : ℤ)) / 128 % 4 * 16) +
                ((iter : ℤ) * 2 + E.mMin + (12288 + (box : ℤ)) / 8192) * 64) := by structural_eval_dag
          rw [this]; congr 1; dsimp only [m0]; omega
        exact evalInt_selp_false ht102 h128
    have hsel_d : evalInt env M₀ (SymTerm.app3 Fn3.selp t102
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t156 t157) t134) =
        some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
      by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
      · rw [if_pos hodd] at ht102
        have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t156 t157) =
            some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t156 t157) =
              some ((20480 + (box : ℤ)) % 2 + (20480 + (box : ℤ)) / 4 % 4 * 2 + (20480 + (box : ℤ)) / 512 % 8 * 8 + (20480 + (box : ℤ)) / 4096 % 2 * 64) := by
            structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_true ht102 hbr
      · rw [if_neg hodd] at ht102
        have h134 : evalInt env M₀ t134 =
            some ((4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64) := by
          have : evalInt env M₀ t134 =
              some ((12288 + (box : ℤ)) % 2 + (12288 + (box : ℤ)) / 4 % 4 * 2 + (12288 + (box : ℤ)) / 512 % 8 * 8 + (12288 + (box : ℤ)) / 4096 % 2 * 64) := by
            structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht102 h134
    have hidx : ({ view := 0, indices := [t35, t36,
          SymTerm.app3 Fn3.selp t102 (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t151 t152) t153) t128,
          SymTerm.app3 Fn3.selp t102 (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t156 t157) t134] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h,
          ((4096 + (box : ℤ)) / 2 % 2 * 8 + (4096 + (box : ℤ)) / 16 % 8 + (4096 + (box : ℤ)) / 128 % 4 * 16) + (m0 + 2 * (iter : ℤ) + 1) * 64,
          (4096 + (box : ℤ)) % 2 + (4096 + (box : ℤ)) / 4 % 4 * 2 + (4096 + (box : ℤ)) / 512 % 8 * 8 + (4096 + (box : ℤ)) / 4096 % 2 * 64] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, ht35, ht36, hsel_i, hsel_d,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have haddr : evalInt env M₀ t148 =
        some ((paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ) + 1) * 8192 + (4096 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t148
          (paramInt L 64 .w64 + (S.b * paramInt L 96 .w64 + S.h * paramInt L 88 .w64 + (m0 + 2 * (iter : ℤ) + 1) * 8192 + (4096 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dq_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (h := S.h) (mBlock := m0 + 2 * (iter : ℤ) + 1) (k := 4096 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[6]: dVaccum (site 1529, view 2)
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox _hgd layout hlay
    have hbox_lt : (box : ℤ) < 16384 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 16384) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 16384) box
    have ht2 := E.ht2; have ht6 := E.ht6; have ht35 := E.ht35; have ht172 := E.ht172; have ht177 := E.ht177; have ht179 := E.ht179
    have hg_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
    have hg_lt : S.h / (sz.G : ℤ) < (sz.Hk : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < sz.G)]
      have : S.h < (sz.Hk : ℤ) * (sz.G : ℤ) := by exact_mod_cast hh_rng.2
      exact this
    have hg_lt31 : S.h / (sz.G : ℤ) < 2 ^ 31 := by
      have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self (sz.G : ℤ) hh_rng.1; omega
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp1128 : evalInt env M₀ (.var (.param 1128 .w64)) = some (paramInt L 1128 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1128]
    have hp1152 : evalInt env M₀ (.var (.param 1152 .w64)) = some (paramInt L 1152 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1152]
    have hp1160 : evalInt env M₀ (.var (.param 1160 .w64)) = some (paramInt L 1160 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1160]
    have hd16384 : (box : ℤ) / 16384 = 0 := by omega
    have hidx : ({ view := 2, indices := [t35, t177, t181, t182] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h / (sz.G : ℤ),
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 8192 % 2 * 64) + S.nb * 128,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 16 * 8] := by
      structural_eval_indices <;> (try simp only [hd16384]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t176 =
        some ((paramInt L 1128 .w64 + (S.b * paramInt L 1160 .w64 + S.h / (sz.G : ℤ) * paramInt L 1152 .w64 + S.nb * 16384 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t176
          (paramInt L 1128 .w64 + (S.b * paramInt L 1160 .w64 + S.h / (sz.G : ℤ) * paramInt L 1152 .w64 + S.nb * 16384 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dv_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (g := S.h / (sz.G : ℤ)) (nBlock := S.nb) (k := (box : ℤ)) hb_rng ⟨hg_nn, hg_lt⟩ hnb_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[7]: dKaccum (site 1556, view 1)
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox _hgd layout hlay
    have hbox_lt : (box : ℤ) < 16384 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 16384) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 16384) box
    have ht2 := E.ht2; have ht6 := E.ht6; have ht35 := E.ht35; have ht172 := E.ht172; have ht177 := E.ht177; have ht179 := E.ht179
    have hg_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
    have hg_lt : S.h / (sz.G : ℤ) < (sz.Hk : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < sz.G)]
      have : S.h < (sz.Hk : ℤ) * (sz.G : ℤ) := by exact_mod_cast hh_rng.2
      exact this
    have hg_lt31 : S.h / (sz.G : ℤ) < 2 ^ 31 := by
      have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self (sz.G : ℤ) hh_rng.1; omega
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp1088 : evalInt env M₀ (.var (.param 1088 .w64)) = some (paramInt L 1088 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1088]
    have hp1112 : evalInt env M₀ (.var (.param 1112 .w64)) = some (paramInt L 1112 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1112]
    have hp1120 : evalInt env M₀ (.var (.param 1120 .w64)) = some (paramInt L 1120 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_1120]
    have hd16384 : (box : ℤ) / 16384 = 0 := by omega
    have hidx : ({ view := 1, indices := [t35, t177, t181, t182] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h / (sz.G : ℤ),
          ((box : ℤ) / 2 % 2 * 8 + (box : ℤ) / 16 % 8 + (box : ℤ) / 128 % 4 * 16 + (box : ℤ) / 8192 % 2 * 64) + S.nb * 128,
          (box : ℤ) % 2 + (box : ℤ) / 4 % 4 * 2 + (box : ℤ) / 512 % 16 * 8] := by
      structural_eval_indices <;> (try simp only [hd16384]) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ t202 =
        some ((paramInt L 1088 .w64 + (S.b * paramInt L 1120 .w64 + S.h / (sz.G : ℤ) * paramInt L 1112 .w64 + S.nb * 16384 + (box : ℤ)) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t202
          (paramInt L 1088 .w64 + (S.b * paramInt L 1120 .w64 + S.h / (sz.G : ℤ) * paramInt L 1112 .w64 + S.nb * 16384 + (box : ℤ)) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := dk_accum_write_target (s_st := s_st) (i_in := i_in) C layout hlay
      (b := S.b) (g := S.h / (sz.G : ℤ)) (nBlock := S.nb) (k := (box : ℤ)) hb_rng ⟨hg_nn, hg_lt⟩ hnb_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, rfl, hres⟩
  · cases hw

end StructuralProofs

end FA_3.FlashAttnBwdSm90.b2656a37e7.Structural
