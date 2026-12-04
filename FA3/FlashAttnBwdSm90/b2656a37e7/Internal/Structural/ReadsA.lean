import FA3.FlashAttnBwdSm90.b2656a37e7.Internal.Structural.ReadTargets

/-! Read-event landing proofs (part 1: R[0..13]) for `FA-3/FlashAttnBwdSm90` (`b2656a37e7`). -/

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

theorem holdsIn_t214_thread {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat} (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid)
    (loop : Option LoopSummary) (iter : Nat) (boxElems : Option Nat) (boxElem : Nat)
    (h214 : HoldsIn (cutIterBoxEnv cuts L cid t loop iter boxElems boxElem) M₀ t214) :
    HoldsIn (cutThreadEnv cuts L cid t) M₀ t214 := by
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
  have h209 : SymTerm.evalVal env M₀ t209 = SymTerm.evalVal env0 M₀ t209 := by
    simp only [t209, SymTerm.evalVal, h5a, h5b, Option.bind_eq_bind, Option.bind_some]; rfl
  have h210 : SymTerm.evalVal env M₀ t210 = SymTerm.evalVal env0 M₀ t210 := by
    simp only [t210, SymTerm.evalVal, h12a, h12b, h209, Option.bind_eq_bind]
    exact hfn2 _ _ _ (Or.inr ⟨_, _, rfl⟩)
  have h211 : SymTerm.evalVal env M₀ t211 = SymTerm.evalVal env0 M₀ t211 := by
    simp only [t211, SymTerm.evalVal, h14, h210, Option.bind_eq_bind]
    exact hfn2 _ _ _ (Or.inl rfl)
  have h212 : SymTerm.evalVal env M₀ t212 = SymTerm.evalVal env0 M₀ t212 := by
    simp only [t212, SymTerm.evalVal, h5a, h5b, Option.bind_eq_bind, Option.bind_some]; rfl
  have h213 : SymTerm.evalVal env M₀ t213 = SymTerm.evalVal env0 M₀ t213 := by
    simp only [t213, SymTerm.evalVal, h212, h12a, h12b, Option.bind_eq_bind]
    exact hfn2 _ _ _ (Or.inr ⟨_, _, rfl⟩)
  have heq : SymTerm.evalVal env M₀ t214 = SymTerm.evalVal env0 M₀ t214 := by
    simp only [t214, SymTerm.evalVal, h211, h213, Option.bind_eq_bind]
    exact hfn2 _ _ _ (Or.inl rfl)
  unfold HoldsIn at h214 ⊢
  rwa [← heq]

theorem eval_read_loop_mpos {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat} (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid)
    (iter : Nat) (boxElems : Option Nat) (boxElem : Nat) :
    let loopR : Option LoopSummary := some { depth := 0, trips := t225, tripsHold := t228, site := 1720, entry := t214 }
    let env := cutIterBoxEnv cuts L cid t loopR iter boxElems boxElem
    let E := eval_lpt_core (t := t) C S loopR iter boxElems boxElem
    E.mMin + 2 * (iter : ℤ) + 2 < (sz.NM : ℤ) →
    evalInt env M₀ t103 = some (iter : ℤ) ∧
    evalInt env M₀ t218 = some (E.mMin + 2 * (iter : ℤ)) ∧
    evalInt env M₀ t219 = some ((E.mMin + 2 * (iter : ℤ)) * 64) ∧
    evalInt env M₀ t230 = some ((E.mMin + 2 * (iter : ℤ) + 1) * 64) ∧
    evalInt env M₀ t231 = some ((E.mMin + 2 * (iter : ℤ) + 1) * 64) ∧
    evalInt env M₀ t236 = some ((E.mMin + 2 * (iter : ℤ) + 2) * 64) := by
  intro loopR env E hlt
  have h0_le := C.hseqq_le; have hNM := C.hNM_eq; have hm_rng := E.hmMin_rng; have ht12 := E.ht12
  have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
    cases boxElems <;> simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR]
  have ht96 : evalInt env M₀ t96 = some (if 1 ≤ (iter : ℤ) then 1 else 0) := by
    rw [t96, evalInt, SymTerm.evalVal, evalVal_of_evalInt hit_ev, evalVal_of_evalInt (evalInt_const env M₀ 1)]
    simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
      Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
  have ht103 : evalInt env M₀ t103 = some (iter : ℤ) := by
    by_cases h1 : 1 ≤ (iter : ℤ)
    · rw [if_pos h1] at ht96; exact evalInt_selp_true ht96 hit_ev
    · rw [if_neg h1] at ht96; rw [t103, evalInt_selp_false ht96 (evalInt_const env M₀ 0)]; congr 1; omega
  have ht218 : evalInt env M₀ t218 = some (E.mMin + 2 * (iter : ℤ)) := by
    by_cases h1 : 1 ≤ (iter : ℤ)
    · rw [if_pos h1] at ht96
      have h99 : evalInt env M₀ t99 = some ((iter : ℤ) - 1) := by
        have : evalInt env M₀ t99 = some (((iter : ℤ) - 1) % 2 ^ 64) := by structural_eval_dag
        rw [this]; congr 1; omega
      have h217 : evalInt env M₀ t217 = some (E.mMin + 2 * (iter : ℤ)) := by
        have : evalInt env M₀ t217 = some ((E.mMin + ((iter : ℤ) - 1) * 2 + 2) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; rw [show E.mMin + ((iter : ℤ) - 1) * 2 + 2 = E.mMin + 2 * (iter : ℤ) by ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      exact evalInt_selp_true ht96 h217
    · rw [if_neg h1] at ht96
      rw [t218, evalInt_selp_false ht96 ht12]; congr 1; omega
  have ht219 : evalInt env M₀ t219 = some ((E.mMin + 2 * (iter : ℤ)) * 64) := by structural_eval_dag
  have ht230 : evalInt env M₀ t230 = some ((E.mMin + 2 * (iter : ℤ) + 1) * 64) := by
    have ha := EvalMod.add (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht219 (by omega) (by omega))
      (EvalMod.const 32 env M₀ (z := 64) (by omega) (by omega))
    unfold EvalMod at ha; simp only [Width.bits] at ha
    rw [t230, ha]; congr 1
    rw [show (E.mMin + 2 * (iter : ℤ)) * 64 + 64 = (E.mMin + 2 * (iter : ℤ) + 1) * 64 by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht231 : evalInt env M₀ t231 = some ((E.mMin + 2 * (iter : ℤ) + 1) * 64) := by structural_eval_dag
  have ht236 : evalInt env M₀ t236 = some ((E.mMin + 2 * (iter : ℤ) + 2) * 64) := by
    have : evalInt env M₀ t236 = some (((E.mMin + 2 * (iter : ℤ)) + 2) * 64) := by structural_eval_dag
    rw [this]
  exact ⟨ht103, ht218, ht219, ht230, ht231, ht236⟩

theorem reads_land_0 :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ summary.reads.take 8,
        summary.BoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts r := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts r hr
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  dsimp only [summary, List.take, List.drop] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[0]: LSE (site 1688, mMin)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 64 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 64) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 64) box
    have hm_lt : E.mMin < (sz.NM : ℤ) := E.ht14_imp (holdsIn_pbin_and_elim hgd).1
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht12 := E.ht12; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp896 : evalInt env M₀ (.var (.param 896 .w64)) = some (paramInt L 896 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_896]
    have hp920 : evalInt env M₀ (.var (.param 920 .w64)) = some (paramInt L 920 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_920]
    have hp928 : evalInt env M₀ (.var (.param 928 .w64)) = some (paramInt L 928 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_928]
    have hidx : ({ view := 11, indices := [t35, t36, t208] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h, E.mMin * 64 + (box : ℤ)] := by structural_eval_indices <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 896 .w64)) t206) t34) =
        some ((paramInt L 896 .w64 + (S.b * paramInt L 928 .w64 + S.h * paramInt L 920 .w64 + (E.mMin * 64 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 896 .w64)) t206) t34)
          (paramInt L 896 .w64 + (S.b * paramInt L 928 .w64 + S.h * paramInt L 920 .w64 + (E.mMin * 64 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := lse_dpsum_read_target C false layout hlay (b := S.b) (h := S.h)
      (i := E.mMin * 64 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[1]: loop dPsum (site 1744)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
    obtain ⟨htc, _, hit_lt⟩ := read_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 64 := by dsimp [InBox] at hbox; omega
    set loopR : Option LoopSummary := some { depth := 0, trips := t225, tripsHold := t228, site := 1720, entry := t214 }
    have E := eval_lpt_core (t := t) C S loopR iter (some 64) box
    set env := cutIterBoxEnv cuts L cid t loopR iter (some 64) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h214_th := holdsIn_t214_thread C S loopR iter (some 64) box (holdsIn_pbin_and_elim hgd).1
    obtain ⟨_, hm_lt⟩ := hit_lt iter h214_th hit; rw [← hm_eq] at hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loopR iter (some 64) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loopR iter (some 64) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨ht103, _, ht219, _, _, _⟩ := eval_read_loop_mpos (t := t) C S iter (some 64) box (by rw [hm_def]; exact hm_lt)
    rw [hm_def] at ht219
    change evalInt env M₀ _ = _ at ht103 ht219
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp936 : evalInt env M₀ (.var (.param 936 .w64)) = some (paramInt L 936 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_936]
    have hp944 : evalInt env M₀ (.var (.param 944 .w64)) = some (paramInt L 944 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_944]
    have hp952 : evalInt env M₀ (.var (.param 952 .w64)) = some (paramInt L 952 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_952]
    have hidx : ({ view := 12, indices := [t35, t36, SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t229 t207) (.var .boxElem)] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h, (E.mMin + 2 * (iter : ℤ)) * 64 + (box : ℤ)] := by
      structural_eval_indices <;> (try trivial) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 936 .w64)) t220) t34) =
        some ((paramInt L 936 .w64 + (S.b * paramInt L 952 .w64 + S.h * paramInt L 944 .w64 + ((E.mMin + 2 * (iter : ℤ)) * 64 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 936 .w64)) t220) t34)
          (paramInt L 936 .w64 + (S.b * paramInt L 952 .w64 + S.h * paramInt L 944 .w64 + ((E.mMin + 2 * (iter : ℤ)) * 64 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := lse_dpsum_read_target C true layout hlay (b := S.b) (h := S.h)
      (i := (E.mMin + 2 * (iter : ℤ)) * 64 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[2]: loop LSE (site 1764)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
    obtain ⟨htc, _, hit_lt⟩ := read_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 64 := by dsimp [InBox] at hbox; omega
    set loopR : Option LoopSummary := some { depth := 0, trips := t225, tripsHold := t228, site := 1720, entry := t214 }
    have E := eval_lpt_core (t := t) C S loopR iter (some 64) box
    set env := cutIterBoxEnv cuts L cid t loopR iter (some 64) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h214_th := holdsIn_t214_thread C S loopR iter (some 64) box (holdsIn_pbin_and_elim hgd).1
    obtain ⟨_, hm_lt⟩ := hit_lt iter h214_th hit; rw [← hm_eq] at hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loopR iter (some 64) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loopR iter (some 64) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨ht103, _, _, ht230, ht231, _⟩ := eval_read_loop_mpos (t := t) C S iter (some 64) box (by rw [hm_def]; exact hm_lt)
    rw [hm_def] at ht230 ht231
    change evalInt env M₀ _ = _ at ht103 ht230 ht231
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp896 : evalInt env M₀ (.var (.param 896 .w64)) = some (paramInt L 896 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_896]
    have hp920 : evalInt env M₀ (.var (.param 920 .w64)) = some (paramInt L 920 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_920]
    have hp928 : evalInt env M₀ (.var (.param 928 .w64)) = some (paramInt L 928 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_928]
    have hidx : ({ view := 11, indices := [t35, t36, t234] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h, (E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ)] := by
      structural_eval_indices <;> (try trivial) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t232 t34) =
        some ((paramInt L 896 .w64 + (S.b * paramInt L 928 .w64 + S.h * paramInt L 920 .w64 + ((E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t232 t34)
          (paramInt L 896 .w64 + (S.b * paramInt L 928 .w64 + S.h * paramInt L 920 .w64 + ((E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := lse_dpsum_read_target C false layout hlay (b := S.b) (h := S.h)
      (i := (E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[3]: loop dPsum (site 1788)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
    obtain ⟨htc, _, hit_lt⟩ := read_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 64 := by dsimp [InBox] at hbox; omega
    set loopR : Option LoopSummary := some { depth := 0, trips := t225, tripsHold := t228, site := 1720, entry := t214 }
    have E := eval_lpt_core (t := t) C S loopR iter (some 64) box
    set env := cutIterBoxEnv cuts L cid t loopR iter (some 64) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h214_th := holdsIn_t214_thread C S loopR iter (some 64) box (holdsIn_pbin_and_elim hgd).1
    obtain ⟨_, hm_lt⟩ := hit_lt iter h214_th hit; rw [← hm_eq] at hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loopR iter (some 64) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loopR iter (some 64) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨ht103, _, _, ht230, ht231, _⟩ := eval_read_loop_mpos (t := t) C S iter (some 64) box (by rw [hm_def]; exact hm_lt)
    rw [hm_def] at ht230 ht231
    change evalInt env M₀ _ = _ at ht103 ht230 ht231
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp936 : evalInt env M₀ (.var (.param 936 .w64)) = some (paramInt L 936 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_936]
    have hp944 : evalInt env M₀ (.var (.param 944 .w64)) = some (paramInt L 944 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_944]
    have hp952 : evalInt env M₀ (.var (.param 952 .w64)) = some (paramInt L 952 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_952]
    have hidx : ({ view := 12, indices := [t35, t36, t234] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h, (E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ)] := by
      structural_eval_indices <;> (try trivial) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t235 t34) =
        some ((paramInt L 936 .w64 + (S.b * paramInt L 952 .w64 + S.h * paramInt L 944 .w64 + ((E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t235 t34)
          (paramInt L 936 .w64 + (S.b * paramInt L 952 .w64 + S.h * paramInt L 944 .w64 + ((E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := lse_dpsum_read_target C true layout hlay (b := S.b) (h := S.h)
      (i := (E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[4]: loop LSE (site 1804)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
    obtain ⟨htc, _, hit_lt⟩ := read_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 64 := by dsimp [InBox] at hbox; omega
    set loopR : Option LoopSummary := some { depth := 0, trips := t225, tripsHold := t228, site := 1720, entry := t214 }
    have E := eval_lpt_core (t := t) C S loopR iter (some 64) box
    set env := cutIterBoxEnv cuts L cid t loopR iter (some 64) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have h214_th := holdsIn_t214_thread C S loopR iter (some 64) box (holdsIn_pbin_and_elim hgd).1
    obtain ⟨_, hm_lt⟩ := hit_lt iter h214_th hit; rw [← hm_eq] at hm_lt
    have hm_def : (eval_lpt_core (t := t) C S loopR iter (some 64) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C S loopR iter (some 64) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨ht103, _, _, _, _, ht236⟩ := eval_read_loop_mpos (t := t) C S iter (some 64) box (by rw [hm_def]; exact hm_lt)
    rw [hm_def] at ht236
    change evalInt env M₀ _ = _ at ht103 ht236
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hp896 : evalInt env M₀ (.var (.param 896 .w64)) = some (paramInt L 896 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_896]
    have hp920 : evalInt env M₀ (.var (.param 920 .w64)) = some (paramInt L 920 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_920]
    have hp928 : evalInt env M₀ (.var (.param 928 .w64)) = some (paramInt L 928 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_928]
    have hidx : ({ view := 11, indices := [t35, t36, SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t238 t207) (.var .boxElem)] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h, (E.mMin + 2 * (iter : ℤ) + 2) * 64 + (box : ℤ)] := by
      structural_eval_indices <;> (try trivial) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 896 .w64)) t237) t34) =
        some ((paramInt L 896 .w64 + (S.b * paramInt L 928 .w64 + S.h * paramInt L 920 .w64 + ((E.mMin + 2 * (iter : ℤ) + 2) * 64 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 896 .w64)) t237) t34)
          (paramInt L 896 .w64 + (S.b * paramInt L 928 .w64 + S.h * paramInt L 920 .w64 + ((E.mMin + 2 * (iter : ℤ) + 2) * 64 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := lse_dpsum_read_target C false layout hlay (b := S.b) (h := S.h)
      (i := (E.mMin + 2 * (iter : ℤ) + 2) * 64 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[5]: tail dPsum (site 1835, NM - 2)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 64 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t none iter (some 64) box
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have henv0 : cutIterBoxEnv cuts L cid t none 0 (some 64) box = env := rfl
    set E := eval_lpt_core (t := t) C S none 0 (some 64) box
    have hrt := read_tail_terms C S (some 64) box (cid := cid) (t := t)
    have hgd0 : HoldsIn (cutIterBoxEnv cuts L cid t none 0 (some 64) box) M₀ t239 := (holdsIn_pbin_and_elim hgd).1
    obtain ⟨hge2, _, ht244, _, _, hbox_res⟩ := hrt.2 hgd0
    change E.mMin + 2 ≤ (sz.NM : ℤ) at hge2
    obtain ⟨hsel_i, _⟩ := hbox_res (box : ℤ) (by omega) hbox_lt hbox_ev
    change evalInt env M₀ _ = _ at ht244 hsel_i
    have hm_rng := E.hmMin_rng
    have ht2 : evalInt env M₀ t2 = some S.b := by rw [← henv0]; exact E.ht2
    have ht28 : evalInt env M₀ t28 = some S.h := by rw [← henv0]; exact E.ht28
    have ht35 : evalInt env M₀ t35 = some S.b := by rw [← henv0]; exact E.ht35
    have ht36 : evalInt env M₀ t36 = some S.h := by rw [← henv0]; exact E.ht36
    have hp936 : evalInt env M₀ (.var (.param 936 .w64)) = some (paramInt L 936 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_936]
    have hp944 : evalInt env M₀ (.var (.param 944 .w64)) = some (paramInt L 944 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_944]
    have hp952 : evalInt env M₀ (.var (.param 952 .w64)) = some (paramInt L 952 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_952]
    have hidx : ({ view := 12, indices := [t35, t36, SymTerm.app3 Fn3.selp t246 t208 t253] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h, ((sz.NM : ℤ) - 2) * 64 + (box : ℤ)] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, ht35, ht36, hsel_i,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 936 .w64)) t245) t34) =
        some ((paramInt L 936 .w64 + (S.b * paramInt L 952 .w64 + S.h * paramInt L 944 .w64 + (((sz.NM : ℤ) - 2) * 64 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 936 .w64)) t245) t34)
          (paramInt L 936 .w64 + (S.b * paramInt L 952 .w64 + S.h * paramInt L 944 .w64 + (((sz.NM : ℤ) - 2) * 64 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := lse_dpsum_read_target C true layout hlay (b := S.b) (h := S.h)
      (i := ((sz.NM : ℤ) - 2) * 64 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[6]: tail LSE (site 1855, NM - 1)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 64 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t none iter (some 64) box
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have henv0 : cutIterBoxEnv cuts L cid t none 0 (some 64) box = env := rfl
    set E := eval_lpt_core (t := t) C S none 0 (some 64) box
    have hrt := read_tail_terms C S (some 64) box (cid := cid) (t := t)
    have hgd0 : HoldsIn (cutIterBoxEnv cuts L cid t none 0 (some 64) box) M₀ t239 := (holdsIn_pbin_and_elim hgd).1
    obtain ⟨hge2, _, _, ht254, _, hbox_res⟩ := hrt.2 hgd0
    change E.mMin + 2 ≤ (sz.NM : ℤ) at hge2
    obtain ⟨_, ht257⟩ := hbox_res (box : ℤ) (by omega) hbox_lt hbox_ev
    change evalInt env M₀ _ = _ at ht254 ht257
    have hm_rng := E.hmMin_rng
    have ht2 : evalInt env M₀ t2 = some S.b := by rw [← henv0]; exact E.ht2
    have ht28 : evalInt env M₀ t28 = some S.h := by rw [← henv0]; exact E.ht28
    have ht35 : evalInt env M₀ t35 = some S.b := by rw [← henv0]; exact E.ht35
    have ht36 : evalInt env M₀ t36 = some S.h := by rw [← henv0]; exact E.ht36
    have hp896 : evalInt env M₀ (.var (.param 896 .w64)) = some (paramInt L 896 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_896]
    have hp920 : evalInt env M₀ (.var (.param 920 .w64)) = some (paramInt L 920 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_920]
    have hp928 : evalInt env M₀ (.var (.param 928 .w64)) = some (paramInt L 928 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_928]
    have hidx : ({ view := 11, indices := [t35, t36, t257] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h, ((sz.NM : ℤ) - 1) * 64 + (box : ℤ)] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, ht35, ht36, ht257,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 896 .w64)) t255) t34) =
        some ((paramInt L 896 .w64 + (S.b * paramInt L 928 .w64 + S.h * paramInt L 920 .w64 + (((sz.NM : ℤ) - 1) * 64 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 896 .w64)) t255) t34)
          (paramInt L 896 .w64 + (S.b * paramInt L 928 .w64 + S.h * paramInt L 920 .w64 + (((sz.NM : ℤ) - 1) * 64 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := lse_dpsum_read_target C false layout hlay (b := S.b) (h := S.h)
      (i := ((sz.NM : ℤ) - 1) * 64 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[7]: tail dPsum (site 1892, NM - 1)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 64 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t none iter (some 64) box
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have henv0 : cutIterBoxEnv cuts L cid t none 0 (some 64) box = env := rfl
    set E := eval_lpt_core (t := t) C S none 0 (some 64) box
    have hrt := read_tail_terms C S (some 64) box (cid := cid) (t := t)
    have h14 : HoldsIn (cutIterBoxEnv cuts L cid t none 0 (some 64) box) M₀ t14 := (holdsIn_pbin_and_elim hgd).1
    obtain ⟨ht258, ht260⟩ := hrt.1 h14
    change evalInt env M₀ _ = _ at ht258 ht260
    have hm_lt : E.mMin < (sz.NM : ℤ) := E.ht14_imp h14
    have hm_rng := E.hmMin_rng
    have ht2 : evalInt env M₀ t2 = some S.b := by rw [← henv0]; exact E.ht2
    have ht28 : evalInt env M₀ t28 = some S.h := by rw [← henv0]; exact E.ht28
    have ht35 : evalInt env M₀ t35 = some S.b := by rw [← henv0]; exact E.ht35
    have ht36 : evalInt env M₀ t36 = some S.h := by rw [← henv0]; exact E.ht36
    have hp936 : evalInt env M₀ (.var (.param 936 .w64)) = some (paramInt L 936 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_936]
    have hp944 : evalInt env M₀ (.var (.param 944 .w64)) = some (paramInt L 944 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_944]
    have hp952 : evalInt env M₀ (.var (.param 952 .w64)) = some (paramInt L 952 .w64) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_952]
    have hidx : ({ view := 12, indices := [t35, t36, SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var .boxElem) t260] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.h, ((sz.NM : ℤ) - 1) * 64 + (box : ℤ)] := by
      structural_eval_indices <;> (try trivial) <;> (try ring) <;> omega
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 936 .w64)) t259) t34) =
        some ((paramInt L 936 .w64 + (S.b * paramInt L 952 .w64 + S.h * paramInt L 944 .w64 + (((sz.NM : ℤ) - 1) * 64 + (box : ℤ))) * 4) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (.var (.param 936 .w64)) t259) t34)
          (paramInt L 936 .w64 + (S.b * paramInt L 952 .w64 + S.h * paramInt L 944 .w64 + (((sz.NM : ℤ) - 1) * 64 + (box : ℤ))) * 4) := by
        structural_eval_dag
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := lse_dpsum_read_target C true layout hlay (b := S.b) (h := S.h)
      (i := ((sz.NM : ℤ) - 1) * 64 + (box : ℤ)) hb_rng hh_rng ⟨by omega, by omega⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  · cases hr

theorem reads_land_1 :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ (summary.reads.drop 8).take 6,
        summary.BoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts r := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts r hr
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hsk_pos := C.hseqk_pos; have hsk_le := C.hseqk_le; have hNN := C.hNN_eq
  have hG_lt31 := C.hG_lt31
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31; have hD_le := C.hD_le; have hDv_le := C.hDv_le
  dsimp only [summary, List.take, List.drop] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[8]: Q lo (site 1678)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng; have hG_pos := S.hG_pos
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 4096) box
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmQ
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht12 := E.ht12; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hdim0 : evalInt env M₀ (.var (.tmapDim 128 0)) = some (sz.D : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 128 1)) = some (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hbase : evalInt env M₀ (.var (.tmapBase 128)) = some (m.base : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap]
    have hstr1 : evalInt env M₀ (.var (.tmapStride 128 1)) = some (s0 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr2 : evalInt env M₀ (.var (.tmapStride 128 2)) = some (s1 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr3 : evalInt env M₀ (.var (.tmapStride 128 3)) = some (s2 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hgd' := holdsIn_pbin_and_elim hgd
    have hgd1 := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.2).1).1
    have hd_lt : (box : ℤ) % 64 < (sz.D : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.1).2
      have h261 : evalInt env M₀ t261 = some ((box : ℤ) % 64) := by structural_eval_dag
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t261 (.var (.tmapDim 128 0))) =
          some (if (box : ℤ) % 64 < (sz.D : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h261, evalVal_of_evalInt hdim0]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hrow_lt : (box : ℤ) / 64 % 64 + E.mMin * 64 < (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.2).2
      have h266 : evalInt env M₀ t266 = some ((box : ℤ) / 64 % 64 + E.mMin * 64) := by
        have : evalInt env M₀ t266 = some ((E.mMin * 64 + (box : ℤ) / 64 % 64) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t266 (.var (.tmapDim 128 1))) =
          some (if (box : ℤ) / 64 % 64 + E.mMin * 64 < (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h266, evalVal_of_evalInt hdim1]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hidx : ({ view := 0, indices := [t35, t286, t36, t275] } : ViewElem).indicesAt env M₀ =
        some [S.b, (box : ℤ) / 64 % 64 + E.mMin * 64, S.h, (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> (try ring) <;> omega
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have haddr : evalInt env M₀ t284 =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + ((box : ℤ) / 64 % 64 + E.mMin * 64) * ((s0 : ℤ) / 2 * 2) +
          S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t284
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + ((box : ℤ) / 64 % 64 + E.mMin * 64) * ((s0 : ℤ) / 2 * 2) +
            S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) := by
        structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target (s_st := s_st) (i_in := i_in) C ⟨0, by decide⟩ layout hlay htf
      (b := S.b) (row := (box : ℤ) / 64 % 64 + E.mMin * 64) (h := S.h) (d := (box : ℤ) % 64)
      hb_rng ⟨by omega, hrow_lt⟩ hh_rng ⟨by omega, hd_lt⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[9]: Q hi (site 1681)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng; have hG_pos := S.hG_pos
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 4096) box
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmQ
    have hm_rng := E.hmMin_rng
    have ht2 := E.ht2; have ht28 := E.ht28; have ht12 := E.ht12; have ht35 := E.ht35; have ht36 := E.ht36; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hdim0 : evalInt env M₀ (.var (.tmapDim 128 0)) = some (sz.D : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 128 1)) = some (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hbase : evalInt env M₀ (.var (.tmapBase 128)) = some (m.base : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap]
    have hstr1 : evalInt env M₀ (.var (.tmapStride 128 1)) = some (s0 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr2 : evalInt env M₀ (.var (.tmapStride 128 2)) = some (s1 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr3 : evalInt env M₀ (.var (.tmapStride 128 3)) = some (s2 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hgd' := holdsIn_pbin_and_elim hgd
    have hgd1 := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.2).1).1
    have hd_lt : 64 + (box : ℤ) % 64 < (sz.D : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.1).2
      have h287 : evalInt env M₀ t287 = some (64 + (box : ℤ) % 64) := by
        have : evalInt env M₀ t287 = some ((64 + (box : ℤ) % 64) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t287 (.var (.tmapDim 128 0))) =
          some (if 64 + (box : ℤ) % 64 < (sz.D : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h287, evalVal_of_evalInt hdim0]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hrow_lt : (box : ℤ) / 64 % 64 + E.mMin * 64 < (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim hgd1.2).2
      have h266 : evalInt env M₀ t266 = some ((box : ℤ) / 64 % 64 + E.mMin * 64) := by
        have : evalInt env M₀ t266 = some ((E.mMin * 64 + (box : ℤ) / 64 % 64) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t266 (.var (.tmapDim 128 1))) =
          some (if (box : ℤ) / 64 % 64 + E.mMin * 64 < (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h266, evalVal_of_evalInt hdim1]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hidx : ({ view := 0, indices := [t35, t286, t36, t293] } : ViewElem).indicesAt env M₀ =
        some [S.b, (box : ℤ) / 64 % 64 + E.mMin * 64, S.h, 64 + (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> (try ring) <;> omega
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have haddr : evalInt env M₀ t292 =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + ((box : ℤ) / 64 % 64 + E.mMin * 64) * ((s0 : ℤ) / 2 * 2) +
          S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ t292
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + ((box : ℤ) / 64 % 64 + E.mMin * 64) * ((s0 : ℤ) / 2 * 2) +
            S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) := by
        structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target (s_st := s_st) (i_in := i_in) C ⟨0, by decide⟩ layout hlay htf
      (b := S.b) (row := (box : ℤ) / 64 % 64 + E.mMin * 64) (h := S.h) (d := 64 + (box : ℤ) % 64)
      hb_rng ⟨by omega, hrow_lt⟩ hh_rng ⟨by omega, hd_lt⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[10]: K lo (site 1695)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng; have hG_pos := S.hG_pos
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 8192) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmK
    have ht2 := E.ht2; have ht6 := E.ht6; have ht28 := E.ht28; have ht35 := E.ht35; have ht179 := E.ht179
    have hp104 : evalInt env M₀ (.var (.param 104 .w32)) = some (sz.G : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_104, C.hp104_eq]
    have hp108 : evalInt env M₀ (.var (.param 108 .w32)) = some (paramInt L 108 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_108]
    have hp112 : evalInt env M₀ (.var (.param 112 .w32)) = some (paramInt L 112 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_112]
    have ht299 : evalInt env M₀ t299 = some (S.h / (sz.G : ℤ)) :=
      evalInt_fastDivmod_quot hp104 hp108 hp112 ht28 (by omega) hG_lt31
        C.hp108_rng.1 C.hp108_rng.2 C.hp112_nn C.hfd_main_s hh_rng.1 (by omega) C.hfd_main
    have hg_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
    have hg_lt : S.h / (sz.G : ℤ) < (sz.Hk : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < sz.G)]
      exact_mod_cast hh_rng.2
    have hg_lt31 : S.h / (sz.G : ℤ) < 2 ^ 31 := by
      have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self (sz.G : ℤ) hh_rng.1; omega
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hdim0 : evalInt env M₀ (.var (.tmapDim 512 0)) = some (sz.D : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 512 1)) = some (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hbase : evalInt env M₀ (.var (.tmapBase 512)) = some (m.base : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap]
    have hstr1 : evalInt env M₀ (.var (.tmapStride 512 1)) = some (s0 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr2 : evalInt env M₀ (.var (.tmapStride 512 2)) = some (s1 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr3 : evalInt env M₀ (.var (.tmapStride 512 3)) = some (s2 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hgd' := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).2).1
    have hd_lt : (box : ℤ) % 64 < (sz.D : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.1).1).2
      have h261 : evalInt env M₀ t261 = some ((box : ℤ) % 64) := by structural_eval_dag
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t261 (.var (.tmapDim 512 0))) =
          some (if (box : ℤ) % 64 < (sz.D : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h261, evalVal_of_evalInt hdim0]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hrow_lt : S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.1).2).2
      have h296 : evalInt env M₀ t296 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by
        have : evalInt env M₀ t296 = some ((S.nb * 128 + (box : ℤ) / 64 % 128) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t296 (.var (.tmapDim 512 1))) =
          some (if S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h296, evalVal_of_evalInt hdim1]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hidx : ({ view := 1, indices := [t35, t315, t316, t275] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.nb * 128 + (box : ℤ) / 64 % 128, S.h / (sz.G : ℤ), (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> (try ring) <;> omega
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t312 t314) =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          S.h / (sz.G : ℤ) * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t312 t314)
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            S.h / (sz.G : ℤ) * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) := by
        structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target (s_st := s_st) (i_in := i_in) C ⟨1, by decide⟩ layout hlay htf
      (b := S.b) (row := S.nb * 128 + (box : ℤ) / 64 % 128) (h := S.h / (sz.G : ℤ)) (d := (box : ℤ) % 64)
      hb_rng ⟨by omega, hrow_lt⟩ ⟨hg_nn, hg_lt⟩ ⟨by omega, hd_lt⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[11]: K hi (site 1697)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng; have hG_pos := S.hG_pos
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 8192) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmK
    have ht2 := E.ht2; have ht6 := E.ht6; have ht28 := E.ht28; have ht35 := E.ht35; have ht179 := E.ht179
    have hp104 : evalInt env M₀ (.var (.param 104 .w32)) = some (sz.G : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_104, C.hp104_eq]
    have hp108 : evalInt env M₀ (.var (.param 108 .w32)) = some (paramInt L 108 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_108]
    have hp112 : evalInt env M₀ (.var (.param 112 .w32)) = some (paramInt L 112 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_112]
    have ht299 : evalInt env M₀ t299 = some (S.h / (sz.G : ℤ)) :=
      evalInt_fastDivmod_quot hp104 hp108 hp112 ht28 (by omega) hG_lt31
        C.hp108_rng.1 C.hp108_rng.2 C.hp112_nn C.hfd_main_s hh_rng.1 (by omega) C.hfd_main
    have hg_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
    have hg_lt : S.h / (sz.G : ℤ) < (sz.Hk : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < sz.G)]
      exact_mod_cast hh_rng.2
    have hg_lt31 : S.h / (sz.G : ℤ) < 2 ^ 31 := by
      have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self (sz.G : ℤ) hh_rng.1; omega
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hdim0 : evalInt env M₀ (.var (.tmapDim 512 0)) = some (sz.D : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 512 1)) = some (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hbase : evalInt env M₀ (.var (.tmapBase 512)) = some (m.base : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap]
    have hstr1 : evalInt env M₀ (.var (.tmapStride 512 1)) = some (s0 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr2 : evalInt env M₀ (.var (.tmapStride 512 2)) = some (s1 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr3 : evalInt env M₀ (.var (.tmapStride 512 3)) = some (s2 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hgd' := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).2).1
    have hd_lt : 64 + (box : ℤ) % 64 < (sz.D : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.1).1).2
      have h287 : evalInt env M₀ t287 = some (64 + (box : ℤ) % 64) := by
        have : evalInt env M₀ t287 = some ((64 + (box : ℤ) % 64) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t287 (.var (.tmapDim 512 0))) =
          some (if 64 + (box : ℤ) % 64 < (sz.D : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h287, evalVal_of_evalInt hdim0]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hrow_lt : S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.1).2).2
      have h296 : evalInt env M₀ t296 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by
        have : evalInt env M₀ t296 = some ((S.nb * 128 + (box : ℤ) / 64 % 128) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t296 (.var (.tmapDim 512 1))) =
          some (if S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h296, evalVal_of_evalInt hdim1]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hidx : ({ view := 1, indices := [t35, t315, t316, t293] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.nb * 128 + (box : ℤ) / 64 % 128, S.h / (sz.G : ℤ), 64 + (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> (try ring) <;> omega
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t318 t314) =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          S.h / (sz.G : ℤ) * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t318 t314)
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            S.h / (sz.G : ℤ) * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) := by
        structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target (s_st := s_st) (i_in := i_in) C ⟨1, by decide⟩ layout hlay htf
      (b := S.b) (row := S.nb * 128 + (box : ℤ) / 64 % 128) (h := S.h / (sz.G : ℤ)) (d := 64 + (box : ℤ) % 64)
      hb_rng ⟨by omega, hrow_lt⟩ ⟨hg_nn, hg_lt⟩ ⟨by omega, hd_lt⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[12]: V lo (site 1701)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng; have hG_pos := S.hG_pos
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 8192) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmV
    have ht2 := E.ht2; have ht6 := E.ht6; have ht28 := E.ht28; have ht35 := E.ht35; have ht179 := E.ht179
    have hp104 : evalInt env M₀ (.var (.param 104 .w32)) = some (sz.G : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_104, C.hp104_eq]
    have hp108 : evalInt env M₀ (.var (.param 108 .w32)) = some (paramInt L 108 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_108]
    have hp112 : evalInt env M₀ (.var (.param 112 .w32)) = some (paramInt L 112 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_112]
    have ht299 : evalInt env M₀ t299 = some (S.h / (sz.G : ℤ)) :=
      evalInt_fastDivmod_quot hp104 hp108 hp112 ht28 (by omega) hG_lt31
        C.hp108_rng.1 C.hp108_rng.2 C.hp112_nn C.hfd_main_s hh_rng.1 (by omega) C.hfd_main
    have hg_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
    have hg_lt : S.h / (sz.G : ℤ) < (sz.Hk : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < sz.G)]
      exact_mod_cast hh_rng.2
    have hg_lt31 : S.h / (sz.G : ℤ) < 2 ^ 31 := by
      have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self (sz.G : ℤ) hh_rng.1; omega
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hdim0 : evalInt env M₀ (.var (.tmapDim 704 0)) = some (sz.Dv : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 704 1)) = some (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hbase : evalInt env M₀ (.var (.tmapBase 704)) = some (m.base : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap]
    have hstr1 : evalInt env M₀ (.var (.tmapStride 704 1)) = some (s0 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr2 : evalInt env M₀ (.var (.tmapStride 704 2)) = some (s1 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr3 : evalInt env M₀ (.var (.tmapStride 704 3)) = some (s2 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hgd' := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).2).1
    have hd_lt : (box : ℤ) % 64 < (sz.Dv : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.1).1).2
      have h261 : evalInt env M₀ t261 = some ((box : ℤ) % 64) := by structural_eval_dag
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t261 (.var (.tmapDim 704 0))) =
          some (if (box : ℤ) % 64 < (sz.Dv : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h261, evalVal_of_evalInt hdim0]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hrow_lt : S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.1).2).2
      have h296 : evalInt env M₀ t296 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by
        have : evalInt env M₀ t296 = some ((S.nb * 128 + (box : ℤ) / 64 % 128) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t296 (.var (.tmapDim 704 1))) =
          some (if S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h296, evalVal_of_evalInt hdim1]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hidx : ({ view := 2, indices := [t35, t315, t316, t275] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.nb * 128 + (box : ℤ) / 64 % 128, S.h / (sz.G : ℤ), (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> (try ring) <;> omega
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t325 t326) =
        some (((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          S.h / (sz.G : ℤ) * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t325 t326)
          ((m.base : ℤ) + ((box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            S.h / (sz.G : ℤ) * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) := by
        structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target (s_st := s_st) (i_in := i_in) C ⟨2, by decide⟩ layout hlay htf
      (b := S.b) (row := S.nb * 128 + (box : ℤ) / 64 % 128) (h := S.h / (sz.G : ℤ)) (d := (box : ℤ) % 64)
      hb_rng ⟨by omega, hrow_lt⟩ ⟨hg_nn, hg_lt⟩ ⟨by omega, hd_lt⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · -- R[13]: V hi (site 1703)
    intro cid t hgrid; have S := extract_lpt_sched C hL hgrid hcuts; have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hnb_rng := S.hnb_rng; have hG_pos := S.hG_pos
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 8192 := by dsimp [InBox] at hbox; omega
    have E := eval_lpt_core (t := t) C S none iter (some 8192) box
    set env := cutIterBoxEnv cuts L cid t none iter (some 8192) box
    obtain ⟨m, s0, s1, s2, htf⟩ := C.htmV
    have ht2 := E.ht2; have ht6 := E.ht6; have ht28 := E.ht28; have ht35 := E.ht35; have ht179 := E.ht179
    have hp104 : evalInt env M₀ (.var (.param 104 .w32)) = some (sz.G : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_104, C.hp104_eq]
    have hp108 : evalInt env M₀ (.var (.param 108 .w32)) = some (paramInt L 108 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_108]
    have hp112 : evalInt env M₀ (.var (.param 112 .w32)) = some (paramInt L 112 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_112]
    have ht299 : evalInt env M₀ t299 = some (S.h / (sz.G : ℤ)) :=
      evalInt_fastDivmod_quot hp104 hp108 hp112 ht28 (by omega) hG_lt31
        C.hp108_rng.1 C.hp108_rng.2 C.hp112_nn C.hfd_main_s hh_rng.1 (by omega) C.hfd_main
    have hg_nn : 0 ≤ S.h / (sz.G : ℤ) := Int.ediv_nonneg hh_rng.1 (by omega)
    have hg_lt : S.h / (sz.G : ℤ) < (sz.Hk : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < sz.G)]
      exact_mod_cast hh_rng.2
    have hg_lt31 : S.h / (sz.G : ℤ) < 2 ^ 31 := by
      have : S.h / (sz.G : ℤ) ≤ S.h := Int.ediv_le_self (sz.G : ℤ) hh_rng.1; omega
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hdim0 : evalInt env M₀ (.var (.tmapDim 704 0)) = some (sz.Dv : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 704 1)) = some (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims]
    have hbase : evalInt env M₀ (.var (.tmapBase 704)) = some (m.base : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap]
    have hstr1 : evalInt env M₀ (.var (.tmapStride 704 1)) = some (s0 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr2 : evalInt env M₀ (.var (.tmapStride 704 2)) = some (s1 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hstr3 : evalInt env M₀ (.var (.tmapStride 704 3)) = some (s2 : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
    have hgd' := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd).2).1
    have hd_lt : 64 + (box : ℤ) % 64 < (sz.Dv : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.1).1).2
      have h287 : evalInt env M₀ t287 = some (64 + (box : ℤ) % 64) := by
        have : evalInt env M₀ t287 = some ((64 + (box : ℤ) % 64) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t287 (.var (.tmapDim 704 0))) =
          some (if 64 + (box : ℤ) % 64 < (sz.Dv : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h287, evalVal_of_evalInt hdim0]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hrow_lt : S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := by
      have hlt_hold := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.1).2).2
      have h296 : evalInt env M₀ t296 = some (S.nb * 128 + (box : ℤ) / 64 % 128) := by
        have : evalInt env M₀ t296 = some ((S.nb * 128 + (box : ℤ) / 64 % 128) % 2 ^ 32) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) t296 (.var (.tmapDim 704 1))) =
          some (if S.nb * 128 + (box : ℤ) / 64 % 128 < (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt h296, evalVal_of_evalInt hdim1]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      exact (holdsIn_ite_iff hev).mp hlt_hold
    have hidx : ({ view := 2, indices := [t35, t315, t316, t293] } : ViewElem).indicesAt env M₀ =
        some [S.b, S.nb * 128 + (box : ℤ) / 64 % 128, S.h / (sz.G : ℤ), 64 + (box : ℤ) % 64] := by
      structural_eval_indices <;> (try trivial) <;> (try ring) <;> omega
    have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
    have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
    have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
    have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t328 t326) =
        some (((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
          S.h / (sz.G : ℤ) * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
      have hraw : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) t328 t326)
          ((m.base : ℤ) + (64 + (box : ℤ) % 64) * 2 + (S.nb * 128 + (box : ℤ) / 64 % 128) * ((s0 : ℤ) / 2 * 2) +
            S.h / (sz.G : ℤ) * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) := by
        structural_eval_dag; try (simp only [Int.emod_one, zero_mul, add_zero]; try ring)
      exact hraw
    obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target (s_st := s_st) (i_in := i_in) C ⟨2, by decide⟩ layout hlay htf
      (b := S.b) (row := S.nb * 128 + (box : ℤ) / 64 % 128) (h := S.h / (sz.G : ℤ)) (d := 64 + (box : ℤ) % 64)
      hb_rng ⟨by omega, hrow_lt⟩ ⟨hg_nn, hg_lt⟩ ⟨by omega, hd_lt⟩ rfl
    exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  · cases hr

end StructuralProofs

end FA_3.FlashAttnBwdSm90.b2656a37e7.Structural
