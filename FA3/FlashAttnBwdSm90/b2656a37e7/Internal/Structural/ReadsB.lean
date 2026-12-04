import FA3.FlashAttnBwdSm90.b2656a37e7.Internal.Structural.ReadsA

/-! Read-event landing proofs (part 2: R[14..27]) for `FA-3/FlashAttnBwdSm90` (`b2656a37e7`). -/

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

private theorem tma_qdO_lt_of_guard {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {tVal tDim : SymTerm} {v dim : ℤ}
    (hv : evalInt env M₀ tVal = some v) (hdim : evalInt env M₀ tDim = some dim)
    (hv0 : 0 ≤ v) (hv32 : v < 2 ^ 32) (hd0 : 0 ≤ dim) (hd32 : dim < 2 ^ 32)
    (hgd : HoldsIn env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) tVal tDim)) :
    v < dim := by
  have hev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) tVal tDim) =
      some (if v < dim then 1 else 0) := by
    rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hv, evalVal_of_evalInt hdim]
    simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
      Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
  exact (holdsIn_ite_iff hev).mp hgd

private theorem eval_tma_qdO_addr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat} (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid)
    (loop : Option LoopSummary) (iter : Nat) (box : Nat)
    (isQ hiHalf : Bool) {rowTerm addrTerm : SymTerm} {rowVal : ℤ}
    {m : TensorMap} {s0 s1 s2 : Nat}
    (htf : TMap4Facts L (if isQ then 128 else 320) (if isQ then sz.D else sz.Dv)
      (sz.seqlen_q ⟨0, C.hB_pos⟩) (sz.Hk * sz.G) sz.B m s0 s1 s2)
    (hbox_lt : (box : ℤ) < 4096) (hrow0 : 0 ≤ rowVal) (hrow31 : rowVal < 2 ^ 31)
    (hrow_ev : evalInt (cutIterBoxEnv cuts L cid t loop iter (some 4096) box) M₀ rowTerm = some rowVal)
    (haddr_eq : addrTerm = SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (if isQ then (if hiHalf then t291 else t277) else (if hiHalf then t342 else t334))
          (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.u, width := Width.w64 })
            (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) rowTerm)
            (if isQ then t278 else t335)))
        (if isQ then t281 else t337))
      (if isQ then t283 else t338)) :
    let dVal : ℤ := (if hiHalf then 64 else 0) + (box : ℤ) % 64
    evalInt (cutIterBoxEnv cuts L cid t loop iter (some 4096) box) M₀ addrTerm =
      some (((m.base : ℤ) + dVal * 2 + rowVal * ((s0 : ℤ) / 2 * 2) +
        S.h * ((s1 : ℤ) / 2 * 2) + S.b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) := by
  intro dVal
  have E := eval_lpt_core (t := t) C S loop iter (some 4096) box
  set env := cutIterBoxEnv cuts L cid t loop iter (some 4096) box
  have ht2 := E.ht2; have ht28 := E.ht28
  have hb_rng := S.hb_rng; have hh_rng := S.hh_rng; have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31
  have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
    simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
  have htb_lt : (m.base : ℤ) < 2 ^ 64 := by exact_mod_cast htf.hbase
  have hs0_lt : (s0 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs0
  have hs1_lt : (s1 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs1
  have hs2_lt : (s2 : ℤ) < 2 ^ 40 := by exact_mod_cast htf.hs2
  have hvar_eq : ∀ v : Var, (∀ d, v ≠ .iter d) → v ≠ .boxElem → env v = cutThreadEnv cuts L cid t v := by
    intro v hni hnb
    simp only [env, cutIterBoxEnv, boxEnvAt, hnb, ite_false, cutIterEnv]
    cases loop with
    | none => rfl
    | some l => simp [boxEnvAt, LoopSummary.envAt, beq_iff_eq, hni l.depth]
  have hbase : evalInt env M₀ (.var (.tmapBase (if isQ then 128 else 320))) = some (m.base : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.tmapBase _) (fun _ h => by cases h) (fun h => by cases h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap]
  have hstr1 : evalInt env M₀ (.var (.tmapStride (if isQ then 128 else 320) 1)) = some (s0 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.tmapStride _ 1) (fun _ h => by cases h) (fun h => by cases h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
  have hstr2 : evalInt env M₀ (.var (.tmapStride (if isQ then 128 else 320) 2)) = some (s1 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.tmapStride _ 2) (fun _ h => by cases h) (fun h => by cases h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
  have hstr3 : evalInt env M₀ (.var (.tmapStride (if isQ then 128 else 320) 3)) = some (s2 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hvar_eq (.tmapStride _ 3) (fun _ h => by cases h) (fun h => by cases h),
      cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hstr]
  subst haddr_eq
  cases isQ <;> cases hiHalf <;> (
    simp only [Bool.false_eq_true, ite_true, ite_false] at htf hbase hstr1 hstr2 hstr3 ⊢
    dsimp only [dVal]
    change EvalMod 64 env M₀ _ _
    structural_eval_dag
    simp only [Int.emod_one, zero_mul, add_zero, Bool.false_eq_true, ite_true, ite_false]
    try ring)

theorem reads_land_2 :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ (summary.reads.drop 14).take 8,
        summary.BoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts r := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts r hr
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31; have hD_le := C.hD_le; have hDv_le := C.hDv_le
  have hsq0 : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) = paramInt L 0 .w32 := C.hseqq_eq ⟨0, C.hB_pos⟩
  set loopR : Option LoopSummary := some { depth := 0, trips := t225, tripsHold := t228, site := 1720, entry := t214 }
  have hloop_qdO : ∀ (isQ hiHalf : Bool) (offM : ℤ) (rowTerm rowIdx addrTerm : SymTerm),
      (offM = 0 ∨ offM = 1 ∨ offM = 2) →
      (∀ (cid : Dim3) (t : Nat) (hgrid : InGrid L summary.ntid cid t),
        let S := extract_lpt_sched C hL hgrid hcuts
        ∀ (iter box : Nat), (box : ℤ) < 4096 →
        let env := cutIterBoxEnv cuts L cid t loopR iter (some 4096) box
        let E := eval_lpt_core (t := t) C S loopR iter (some 4096) box
        E.mMin + 2 * (iter : ℤ) + 2 < (sz.NM : ℤ) →
        evalInt env M₀ rowTerm = some ((E.mMin + 2 * (iter : ℤ) + offM) * 64 + (box : ℤ) / 64 % 64) ∧
        evalInt env M₀ rowIdx = some ((E.mMin + 2 * (iter : ℤ) + offM) * 64 + (box : ℤ) / 64 % 64)) →
      addrTerm = SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
            (if isQ then (if hiHalf then t291 else t277) else (if hiHalf then t342 else t334))
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.u, width := Width.w64 })
              (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) rowTerm)
              (if isQ then t278 else t335)))
          (if isQ then t281 else t337))
        (if isQ then t283 else t338) →
      ∀ (cid : Dim3) (t : Nat), InGrid L summary.ntid cid t →
      LoopSummary.TripsCounted loopR (cutThreadEnv cuts L cid t) M₀ ∧
      ∀ iter, LoopSummary.InIteration loopR (cutThreadEnv cuts L cid t) M₀ iter →
        ∀ box, InBox (some 4096) box →
          HoldsIn (cutIterBoxEnv cuts L cid t loopR iter (some 4096) box) M₀
            (SymTerm.app2 (Fn2.pbin PBin.and) t214
              (SymTerm.app2 (Fn2.pbin PBin.and)
                (SymTerm.app2 (Fn2.pbin PBin.and)
                  (SymTerm.app2 (Fn2.pbin PBin.and)
                    (if isQ then (if hiHalf then t289 else t263) else (if hiHalf then t341 else t329))
                    (SymTerm.app2 (Fn2.pbin PBin.and)
                      (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 }) rowTerm (SymTerm.const 0))
                      (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) rowTerm (.var (.tmapDim (if isQ then 128 else 320) 1)))))
                  (if isQ then t271 else t332))
                (if isQ then t274 else t333))) →
          ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
            ∃ view, layout.inputs[if isQ then 0 else 10]? = some view ∧
            ∃ f_layout, view.f_layout = some f_layout ∧
            ∃ idx, ({ view := if isQ then 0 else 10, indices := [t35, rowIdx, t36, if hiHalf then t293 else t275] } : ViewElem).indicesAt
                (cutIterBoxEnv cuts L cid t loopR iter (some 4096) box) M₀ = some idx ∧
            ∃ start, evalInt (cutIterBoxEnv cuts L cid t loopR iter (some 4096) box) M₀ addrTerm = some start ∧
            0 < 1 ∧
            ∀ (k : Nat), k < 1 → ((view.hasBuffer binding params L ∧ ∃ p w_t, view.BufferCell params binding L p w_t ∧
                1 * w_t.bytes = 2 ∧ start = (p - k * w_t.bytes) % 2 ^ 64) ∨ view.shape.InShape (bumpLast idx k)) ∧
              ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
                ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
                  target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 2 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
                  (1 = 1 ∨ (p - k * w_t.bytes) % 2 = 0 ∧ (∃ f, target = .float f) ∧
                    ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s_st, i_in)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
    intro isQ hiHalf offM rowTerm rowIdx addrTerm hoffM hrow_fn haddr_eq cid t hgrid
    set S := extract_lpt_sched C hL hgrid hcuts
    have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
    obtain ⟨htc, _, hit_lt⟩ := read_loop_trips C S (cid := cid) (t := t)
    refine ⟨htc, ?_⟩
    intro iter hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set E := eval_lpt_core (t := t) C S loopR iter (some 4096) box
    set env := cutIterBoxEnv cuts L cid t loopR iter (some 4096) box
    set E0 := eval_lpt_core (t := t) C S none 0 none 0
    have hm_eq : E.mMin = E0.mMin := by rw [E.hmMin_eq, E0.hmMin_eq]
    have hgd' := holdsIn_pbin_and_elim hgd
    have h214_th := holdsIn_t214_thread C S loopR iter (some 4096) box hgd'.1
    obtain ⟨_, hm_lt⟩ := hit_lt iter h214_th hit; rw [← hm_eq] at hm_lt
    have hm_row : (eval_lpt_core (t := t) C (extract_lpt_sched C hL hgrid hcuts) loopR iter (some 4096) box).mMin = E.mMin := by
      rw [(eval_lpt_core (t := t) C (extract_lpt_sched C hL hgrid hcuts) loopR iter (some 4096) box).hmMin_eq, E.hmMin_eq]
    obtain ⟨hrow_ev, hrow_idx⟩ := hrow_fn cid t hgrid iter box hbox_lt (by rw [hm_row]; exact hm_lt)
    rw [hm_row] at hrow_ev hrow_idx
    have hm_rng := E.hmMin_rng
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hgd1 := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.2).1).1
    have hrow_nn : 0 ≤ (E.mMin + 2 * (iter : ℤ) + offM) * 64 + (box : ℤ) / 64 % 64 := by omega
    have hrow_lt31 : (E.mMin + 2 * (iter : ℤ) + offM) * 64 + (box : ℤ) / 64 % 64 < 2 ^ 31 := by omega
    have htm_ex : ∃ m s0 s1 s2, TMap4Facts L (if isQ then 128 else 320) (if isQ then sz.D else sz.Dv)
        (sz.seqlen_q ⟨0, C.hB_pos⟩) (sz.Hk * sz.G) sz.B m s0 s1 s2 := by
      cases isQ
      · exact C.htmdO
      · exact C.htmQ
    obtain ⟨m, s0, s1, s2, htf⟩ := htm_ex
    have haddr := eval_tma_qdO_addr C S loopR iter box isQ hiHalf htf hbox_lt hrow_nn hrow_lt31 hrow_ev haddr_eq
    have hdim0 : evalInt env M₀ (.var (.tmapDim (if isQ then 128 else 320) 0)) = some (if isQ then (sz.D : ℤ) else (sz.Dv : ℤ)) := by
      cases isQ <;> (
        simp only [Bool.false_eq_true, ite_true, ite_false] at htf ⊢
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR,
          cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims])
    have hdim1 : evalInt env M₀ (.var (.tmapDim (if isQ then 128 else 320) 1)) = some (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) := by
      cases isQ <;> (
        simp only [Bool.false_eq_true, ite_true, ite_false] at htf ⊢
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt, loopR,
          cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims])
    have hrow_lt : (E.mMin + 2 * (iter : ℤ) + offM) * 64 + (box : ℤ) / 64 % 64 < (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) :=
      tma_qdO_lt_of_guard hrow_ev hdim1 hrow_nn (by omega) (by omega) (by omega) (holdsIn_pbin_and_elim hgd1.2).2
    have hd_ev : evalInt env M₀ (if hiHalf then t293 else t275) = some ((if hiHalf then 64 else 0) + (box : ℤ) % 64) := by
      cases hiHalf
      · have : evalInt env M₀ t275 = some ((box : ℤ) % 64) := by structural_eval_dag
        simpa using this
      · have : evalInt env M₀ t293 = some (64 + (box : ℤ) % 64) := by structural_eval_dag
        simpa using this
    have hd_lt : (if hiHalf then 64 else 0) + (box : ℤ) % 64 < (if isQ then (sz.D : ℤ) else (sz.Dv : ℤ)) := by
      cases isQ <;> cases hiHalf <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hgd1 hdim0 ⊢
      · have h261 : evalInt env M₀ t261 = some ((box : ℤ) % 64) := by structural_eval_dag
        simpa using tma_qdO_lt_of_guard h261 hdim0 (by omega) (by omega) (by omega) (by omega) (holdsIn_pbin_and_elim hgd1.1).2
      · have h287 : evalInt env M₀ t287 = some (64 + (box : ℤ) % 64) := by
          have : evalInt env M₀ t287 = some ((64 + (box : ℤ) % 64) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact tma_qdO_lt_of_guard h287 hdim0 (by omega) (by omega) (by omega) (by omega) (holdsIn_pbin_and_elim hgd1.1).2
      · have h261 : evalInt env M₀ t261 = some ((box : ℤ) % 64) := by structural_eval_dag
        simpa using tma_qdO_lt_of_guard h261 hdim0 (by omega) (by omega) (by omega) (by omega) (holdsIn_pbin_and_elim hgd1.1).2
      · have h287 : evalInt env M₀ t287 = some (64 + (box : ℤ) % 64) := by
          have : evalInt env M₀ t287 = some ((64 + (box : ℤ) % 64) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact tma_qdO_lt_of_guard h287 hdim0 (by omega) (by omega) (by omega) (by omega) (holdsIn_pbin_and_elim hgd1.1).2
    have ht35 : evalInt env M₀ t35 = some S.b := E.ht35
    have ht36 : evalInt env M₀ t36 = some S.h := E.ht36
    change evalInt env M₀ rowIdx = _ at hrow_idx
    have hidx : ({ view := if isQ then 0 else 10, indices := [t35, rowIdx, t36, if hiHalf then t293 else t275] } : ViewElem).indicesAt env M₀ =
        some [S.b, (E.mMin + 2 * (iter : ℤ) + offM) * 64 + (box : ℤ) / 64 % 64, S.h, (if hiHalf then 64 else 0) + (box : ℤ) % 64] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, ht35, hrow_idx, ht36, hd_ev,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases isQ
    · obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target (s_st := s_st) (i_in := i_in) C ⟨3, by decide⟩ layout hlay htf
        (b := S.b) (row := (E.mMin + 2 * (iter : ℤ) + offM) * 64 + (box : ℤ) / 64 % 64) (h := S.h)
        (d := (if hiHalf then 64 else 0) + (box : ℤ) % 64) hb_rng ⟨hrow_nn, hrow_lt⟩ hh_rng ⟨by omega, hd_lt⟩ rfl
      exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
    · obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target (s_st := s_st) (i_in := i_in) C ⟨0, by decide⟩ layout hlay htf
        (b := S.b) (row := (E.mMin + 2 * (iter : ℤ) + offM) * 64 + (box : ℤ) / 64 % 64) (h := S.h)
        (d := (if hiHalf then 64 else 0) + (box : ℤ) % 64) hb_rng ⟨hrow_nn, hrow_lt⟩ hh_rng ⟨by omega, hd_lt⟩ rfl
      exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  have hrow0 : ∀ (cid : Dim3) (t : Nat) (hgrid : InGrid L summary.ntid cid t),
      let S := extract_lpt_sched C hL hgrid hcuts
      ∀ (iter box : Nat), (box : ℤ) < 4096 →
      let env := cutIterBoxEnv cuts L cid t loopR iter (some 4096) box
      let E := eval_lpt_core (t := t) C S loopR iter (some 4096) box
      E.mMin + 2 * (iter : ℤ) + 2 < (sz.NM : ℤ) →
      evalInt env M₀ t330 = some ((E.mMin + 2 * (iter : ℤ) + 0) * 64 + (box : ℤ) / 64 % 64) ∧
      evalInt env M₀ t340 = some ((E.mMin + 2 * (iter : ℤ) + 0) * 64 + (box : ℤ) / 64 % 64) := by
    intro cid t hgrid S iter box hbox_lt env E hlt
    obtain ⟨ht103, _, ht219, _, _, _⟩ := eval_read_loop_mpos (t := t) C S iter (some 4096) box hlt
    have hm_rng := E.hmMin_rng; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    refine ⟨?_, ?_⟩
    · have : evalInt env M₀ t330 = some (((E.mMin + 2 * (iter : ℤ)) * 64 + (box : ℤ) / 64 % 64) % 2 ^ 32) := by
        structural_eval_dag
      rw [this]; congr 1; omega
    · have : evalInt env M₀ t340 = some ((iter : ℤ) * 128 + (box : ℤ) / 64 % 64 + E.mMin * 64) := by structural_eval_dag
      rw [this]; congr 1; ring
  have hrow1_Q : ∀ (cid : Dim3) (t : Nat) (hgrid : InGrid L summary.ntid cid t),
      let S := extract_lpt_sched C hL hgrid hcuts
      ∀ (iter box : Nat), (box : ℤ) < 4096 →
      let env := cutIterBoxEnv cuts L cid t loopR iter (some 4096) box
      let E := eval_lpt_core (t := t) C S loopR iter (some 4096) box
      E.mMin + 2 * (iter : ℤ) + 2 < (sz.NM : ℤ) →
      evalInt env M₀ t344 = some ((E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ) / 64 % 64) ∧
      evalInt env M₀ t348 = some ((E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ) / 64 % 64) := by
    intro cid t hgrid S iter box hbox_lt env E hlt
    obtain ⟨ht103, _, _, ht230, _, _⟩ := eval_read_loop_mpos (t := t) C S iter (some 4096) box hlt
    have hm_rng := E.hmMin_rng; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    refine ⟨?_, ?_⟩
    · have : evalInt env M₀ t344 = some (((E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ) / 64 % 64) % 2 ^ 32) := by
        structural_eval_dag
      rw [this]; congr 1; omega
    · have : evalInt env M₀ t348 = some (64 + (iter : ℤ) * 128 + (box : ℤ) / 64 % 64 + E.mMin * 64) := by structural_eval_dag
      rw [this]; congr 1; ring
  have hrow1_dO : ∀ (cid : Dim3) (t : Nat) (hgrid : InGrid L summary.ntid cid t),
      let S := extract_lpt_sched C hL hgrid hcuts
      ∀ (iter box : Nat), (box : ℤ) < 4096 →
      let env := cutIterBoxEnv cuts L cid t loopR iter (some 4096) box
      let E := eval_lpt_core (t := t) C S loopR iter (some 4096) box
      E.mMin + 2 * (iter : ℤ) + 2 < (sz.NM : ℤ) →
      evalInt env M₀ t350 = some ((E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ) / 64 % 64) ∧
      evalInt env M₀ t348 = some ((E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ) / 64 % 64) := by
    intro cid t hgrid S iter box hbox_lt env E hlt
    obtain ⟨ht103, _, _, _, ht231, _⟩ := eval_read_loop_mpos (t := t) C S iter (some 4096) box hlt
    have hm_rng := E.hmMin_rng; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    refine ⟨?_, ?_⟩
    · have : evalInt env M₀ t350 = some (((E.mMin + 2 * (iter : ℤ) + 1) * 64 + (box : ℤ) / 64 % 64) % 2 ^ 32) := by
        structural_eval_dag
      rw [this]; congr 1; omega
    · have : evalInt env M₀ t348 = some (64 + (iter : ℤ) * 128 + (box : ℤ) / 64 % 64 + E.mMin * 64) := by structural_eval_dag
      rw [this]; congr 1; ring
  have hrow2 : ∀ (cid : Dim3) (t : Nat) (hgrid : InGrid L summary.ntid cid t),
      let S := extract_lpt_sched C hL hgrid hcuts
      ∀ (iter box : Nat), (box : ℤ) < 4096 →
      let env := cutIterBoxEnv cuts L cid t loopR iter (some 4096) box
      let E := eval_lpt_core (t := t) C S loopR iter (some 4096) box
      E.mMin + 2 * (iter : ℤ) + 2 < (sz.NM : ℤ) →
      evalInt env M₀ t355 = some ((E.mMin + 2 * (iter : ℤ) + 2) * 64 + (box : ℤ) / 64 % 64) ∧
      evalInt env M₀ t359 = some ((E.mMin + 2 * (iter : ℤ) + 2) * 64 + (box : ℤ) / 64 % 64) := by
    intro cid t hgrid S iter box hbox_lt env E hlt
    obtain ⟨ht103, _, _, _, _, ht236⟩ := eval_read_loop_mpos (t := t) C S iter (some 4096) box hlt
    have hm_rng := E.hmMin_rng; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    refine ⟨?_, ?_⟩
    · have : evalInt env M₀ t355 = some (((E.mMin + 2 * (iter : ℤ) + 2) * 64 + (box : ℤ) / 64 % 64) % 2 ^ 32) := by
        structural_eval_dag
      rw [this]; congr 1; omega
    · have : evalInt env M₀ t359 = some (128 + (iter : ℤ) * 128 + (box : ℤ) / 64 % 64 + E.mMin * 64) := by structural_eval_dag
      rw [this]; congr 1; ring
  dsimp only [summary, List.take, List.drop] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hloop_qdO false false 0 t330 t340 t339 (Or.inl rfl) hrow0 rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hloop_qdO false true 0 t330 t340 t343 (Or.inl rfl) hrow0 rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hloop_qdO true false 1 t344 t348 t347 (Or.inr (Or.inl rfl)) hrow1_Q rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hloop_qdO true true 1 t344 t348 t349 (Or.inr (Or.inl rfl)) hrow1_Q rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hloop_qdO false false 1 t350 t348 t353 (Or.inr (Or.inl rfl)) hrow1_dO rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hloop_qdO false true 1 t350 t348 t354 (Or.inr (Or.inl rfl)) hrow1_dO rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hloop_qdO true false 2 t355 t359 t358 (Or.inr (Or.inr rfl)) hrow2 rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hloop_qdO true true 2 t355 t359 t360 (Or.inr (Or.inr rfl)) hrow2 rfl
  · cases hr

theorem reads_land_3 :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ summary.reads.drop 22,
        summary.BoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts r := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts r hr
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hH_lt31 := C.hH_lt31; have hB_lt31 := C.hB_lt31; have hD_le := C.hD_le; have hDv_le := C.hDv_le
  have hsq0 : (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) = paramInt L 0 .w32 := C.hseqq_eq ⟨0, C.hB_pos⟩
  have htail_qdO : ∀ (isQ hiHalf : Bool) (outerG rowTerm rowIdx addrTerm : SymTerm) (mOff : ℤ),
      (∀ (cid : Dim3) (t : Nat) (hgrid : InGrid L summary.ntid cid t),
        ∀ (box : Nat), (box : ℤ) < 4096 →
        let env := cutIterBoxEnv cuts L cid t none 0 (some 4096) box
        HoldsIn env M₀ outerG →
        0 ≤ ((sz.NM : ℤ) - mOff) * 64 + (box : ℤ) / 64 % 64 ∧
        ((sz.NM : ℤ) - mOff) * 64 + (box : ℤ) / 64 % 64 < 2 ^ 31 ∧
        evalInt env M₀ rowTerm = some (((sz.NM : ℤ) - mOff) * 64 + (box : ℤ) / 64 % 64) ∧
        evalInt env M₀ rowIdx = some (((sz.NM : ℤ) - mOff) * 64 + (box : ℤ) / 64 % 64)) →
      addrTerm = SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 })
            (if isQ then (if hiHalf then t291 else t277) else (if hiHalf then t342 else t334))
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.u, width := Width.w64 })
              (SymTerm.app1 (Fn1.cvt true Width.w32 false Width.w64 Width.w64) rowTerm)
              (if isQ then t278 else t335)))
          (if isQ then t281 else t337))
        (if isQ then t283 else t338) →
      ∀ (cid : Dim3) (t : Nat), InGrid L summary.ntid cid t →
      LoopSummary.TripsCounted none (cutThreadEnv cuts L cid t) M₀ ∧
      ∀ iter, LoopSummary.InIteration none (cutThreadEnv cuts L cid t) M₀ iter →
        ∀ box, InBox (some 4096) box →
          HoldsIn (cutIterBoxEnv cuts L cid t none iter (some 4096) box) M₀
            (SymTerm.app2 (Fn2.pbin PBin.and) outerG
              (SymTerm.app2 (Fn2.pbin PBin.and)
                (SymTerm.app2 (Fn2.pbin PBin.and)
                  (SymTerm.app2 (Fn2.pbin PBin.and)
                    (if isQ then (if hiHalf then t289 else t263) else (if hiHalf then t341 else t329))
                    (SymTerm.app2 (Fn2.pbin PBin.and)
                      (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 }) rowTerm (SymTerm.const 0))
                      (SymTerm.app2 (Fn2.setp Cmp.lt { basic := Basic.u, width := Width.w32 }) rowTerm (.var (.tmapDim (if isQ then 128 else 320) 1)))))
                  (if isQ then t271 else t332))
                (if isQ then t274 else t333))) →
          ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
            ∃ view, layout.inputs[if isQ then 0 else 10]? = some view ∧
            ∃ f_layout, view.f_layout = some f_layout ∧
            ∃ idx, ({ view := if isQ then 0 else 10, indices := [t35, rowIdx, t36, if hiHalf then t293 else t275] } : ViewElem).indicesAt
                (cutIterBoxEnv cuts L cid t none iter (some 4096) box) M₀ = some idx ∧
            ∃ start, evalInt (cutIterBoxEnv cuts L cid t none iter (some 4096) box) M₀ addrTerm = some start ∧
            0 < 1 ∧
            ∀ (k : Nat), k < 1 → ((view.hasBuffer binding params L ∧ ∃ p w_t, view.BufferCell params binding L p w_t ∧
                1 * w_t.bytes = 2 ∧ start = (p - k * w_t.bytes) % 2 ^ 64) ∨ view.shape.InShape (bumpLast idx k)) ∧
              ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
                ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
                  target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 2 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
                  (1 = 1 ∨ (p - k * w_t.bytes) % 2 = 0 ∧ (∃ f, target = .float f) ∧
                    ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s_st, i_in)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
    intro isQ hiHalf outerG rowTerm rowIdx addrTerm mOff hrow_fn haddr_eq cid t hgrid
    set S := extract_lpt_sched C hL hgrid hcuts
    have hb_rng := S.hb_rng; have hh_rng := S.hh_rng
    refine ⟨trivial, ?_⟩
    intro iter _hit box hbox hgd layout hlay
    have hbox_lt : (box : ℤ) < 4096 := by dsimp [InBox] at hbox; omega
    set env := cutIterBoxEnv cuts L cid t none 0 (some 4096) box
    have hgd' := holdsIn_pbin_and_elim hgd
    obtain ⟨hrow_nn, hrow_lt31, hrow_ev, hrow_idx⟩ := hrow_fn cid t hgrid box hbox_lt hgd'.1
    have E := eval_lpt_core (t := t) C S none 0 (some 4096) box
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    have hgd1 := holdsIn_pbin_and_elim (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd'.2).1).1
    have htm_ex : ∃ m s0 s1 s2, TMap4Facts L (if isQ then 128 else 320) (if isQ then sz.D else sz.Dv)
        (sz.seqlen_q ⟨0, C.hB_pos⟩) (sz.Hk * sz.G) sz.B m s0 s1 s2 := by
      cases isQ
      · exact C.htmdO
      · exact C.htmQ
    obtain ⟨m, s0, s1, s2, htf⟩ := htm_ex
    have haddr := eval_tma_qdO_addr C S none 0 box isQ hiHalf htf hbox_lt hrow_nn hrow_lt31 hrow_ev haddr_eq
    have hdim0 : evalInt env M₀ (.var (.tmapDim (if isQ then 128 else 320) 0)) = some (if isQ then (sz.D : ℤ) else (sz.Dv : ℤ)) := by
      cases isQ <;> (
        simp only [Bool.false_eq_true, ite_true, ite_false] at htf ⊢
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
          cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims])
    have hdim1 : evalInt env M₀ (.var (.tmapDim (if isQ then 128 else 320) 1)) = some (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) := by
      cases isQ <;> (
        simp only [Bool.false_eq_true, ite_true, ite_false] at htf ⊢
        simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
          cutThreadEnv, withCutVal, threadEnv, launchEnv, htf.htmap, htf.hdims])
    have hrow_lt : ((sz.NM : ℤ) - mOff) * 64 + (box : ℤ) / 64 % 64 < (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) :=
      tma_qdO_lt_of_guard hrow_ev hdim1 hrow_nn (by omega) (by omega) (by omega) (holdsIn_pbin_and_elim hgd1.2).2
    have hd_ev : evalInt env M₀ (if hiHalf then t293 else t275) = some ((if hiHalf then 64 else 0) + (box : ℤ) % 64) := by
      cases hiHalf
      · have : evalInt env M₀ t275 = some ((box : ℤ) % 64) := by structural_eval_dag
        simpa using this
      · have : evalInt env M₀ t293 = some (64 + (box : ℤ) % 64) := by structural_eval_dag
        simpa using this
    have hd_lt : (if hiHalf then 64 else 0) + (box : ℤ) % 64 < (if isQ then (sz.D : ℤ) else (sz.Dv : ℤ)) := by
      cases isQ <;> cases hiHalf <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hgd1 hdim0 ⊢
      · have h261 : evalInt env M₀ t261 = some ((box : ℤ) % 64) := by structural_eval_dag
        simpa using tma_qdO_lt_of_guard h261 hdim0 (by omega) (by omega) (by omega) (by omega) (holdsIn_pbin_and_elim hgd1.1).2
      · have h287 : evalInt env M₀ t287 = some (64 + (box : ℤ) % 64) := by
          have : evalInt env M₀ t287 = some ((64 + (box : ℤ) % 64) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact tma_qdO_lt_of_guard h287 hdim0 (by omega) (by omega) (by omega) (by omega) (holdsIn_pbin_and_elim hgd1.1).2
      · have h261 : evalInt env M₀ t261 = some ((box : ℤ) % 64) := by structural_eval_dag
        simpa using tma_qdO_lt_of_guard h261 hdim0 (by omega) (by omega) (by omega) (by omega) (holdsIn_pbin_and_elim hgd1.1).2
      · have h287 : evalInt env M₀ t287 = some (64 + (box : ℤ) % 64) := by
          have : evalInt env M₀ t287 = some ((64 + (box : ℤ) % 64) % 2 ^ 32) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact tma_qdO_lt_of_guard h287 hdim0 (by omega) (by omega) (by omega) (by omega) (holdsIn_pbin_and_elim hgd1.1).2
    have ht35 : evalInt env M₀ t35 = some S.b := E.ht35
    have ht36 : evalInt env M₀ t36 = some S.h := E.ht36
    change evalInt env M₀ rowIdx = _ at hrow_idx
    have hidx : ({ view := if isQ then 0 else 10, indices := [t35, rowIdx, t36, if hiHalf then t293 else t275] } : ViewElem).indicesAt env M₀ =
        some [S.b, ((sz.NM : ℤ) - mOff) * 64 + (box : ℤ) / 64 % 64, S.h, (if hiHalf then 64 else 0) + (box : ℤ) % 64] := by
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, ht35, hrow_idx, ht36, hd_ev,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases isQ
    · obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target (s_st := s_st) (i_in := i_in) C ⟨3, by decide⟩ layout hlay htf
        (b := S.b) (row := ((sz.NM : ℤ) - mOff) * 64 + (box : ℤ) / 64 % 64) (h := S.h)
        (d := (if hiHalf then 64 else 0) + (box : ℤ) % 64) hb_rng ⟨hrow_nn, hrow_lt⟩ hh_rng ⟨by omega, hd_lt⟩ rfl
      exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
    · obtain ⟨view, hv, fl, hfl, hres⟩ := tma_read_target (s_st := s_st) (i_in := i_in) C ⟨0, by decide⟩ layout hlay htf
        (b := S.b) (row := ((sz.NM : ℤ) - mOff) * 64 + (box : ℤ) / 64 % 64) (h := S.h)
        (d := (if hiHalf then 64 else 0) + (box : ℤ) % 64) hb_rng ⟨hrow_nn, hrow_lt⟩ hh_rng ⟨by omega, hd_lt⟩ rfl
      exact ⟨view, hv, fl, hfl, _, hidx, _, haddr, by decide, hres⟩
  have hrow_t22 : ∀ (cid : Dim3) (t : Nat) (hgrid : InGrid L summary.ntid cid t),
      ∀ (box : Nat), (box : ℤ) < 4096 →
      let env := cutIterBoxEnv cuts L cid t none 0 (some 4096) box
      HoldsIn env M₀ t239 →
      0 ≤ ((sz.NM : ℤ) - 2) * 64 + (box : ℤ) / 64 % 64 ∧
      ((sz.NM : ℤ) - 2) * 64 + (box : ℤ) / 64 % 64 < 2 ^ 31 ∧
      evalInt env M₀ t361 = some (((sz.NM : ℤ) - 2) * 64 + (box : ℤ) / 64 % 64) ∧
      evalInt env M₀ t366 = some (((sz.NM : ℤ) - 2) * 64 + (box : ℤ) / 64 % 64) := by
    intro cid t hgrid box hbox_lt env h239
    set S := extract_lpt_sched C hL hgrid hcuts
    set E := eval_lpt_core (t := t) C S none 0 (some 4096) box
    have hrt := read_tail_terms C S (some 4096) box (cid := cid) (t := t)
    obtain ⟨hge2, _, ht244, _, ht365, _⟩ := hrt.2 h239
    change E.mMin + 2 ≤ (sz.NM : ℤ) at hge2
    change evalInt env M₀ t244 = some (((sz.NM : ℤ) - 2) * 64) at ht244
    change evalInt env M₀ t365 = some (((sz.NM : ℤ) - 2 - E.mMin) * 64) at ht365
    have hm_rng := E.hmMin_rng; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have : evalInt env M₀ t361 = some ((((sz.NM : ℤ) - 2) * 64 + (box : ℤ) / 64 % 64) % 2 ^ 32) := by
        structural_eval_dag
      rw [this]; congr 1; omega
    · have : evalInt env M₀ t366 = some ((box : ℤ) / 64 % 64 + E.mMin * 64 + ((sz.NM : ℤ) - 2 - E.mMin) * 64) := by
        structural_eval_dag
      rw [this]; congr 1; ring
  have hrow_t24 : ∀ (cid : Dim3) (t : Nat) (hgrid : InGrid L summary.ntid cid t),
      ∀ (box : Nat), (box : ℤ) < 4096 →
      let env := cutIterBoxEnv cuts L cid t none 0 (some 4096) box
      HoldsIn env M₀ t239 →
      0 ≤ ((sz.NM : ℤ) - 1) * 64 + (box : ℤ) / 64 % 64 ∧
      ((sz.NM : ℤ) - 1) * 64 + (box : ℤ) / 64 % 64 < 2 ^ 31 ∧
      evalInt env M₀ t368 = some (((sz.NM : ℤ) - 1) * 64 + (box : ℤ) / 64 % 64) ∧
      evalInt env M₀ t372 = some (((sz.NM : ℤ) - 1) * 64 + (box : ℤ) / 64 % 64) := by
    intro cid t hgrid box hbox_lt env h239
    set S := extract_lpt_sched C hL hgrid hcuts
    set E := eval_lpt_core (t := t) C S none 0 (some 4096) box
    have hrt := read_tail_terms C S (some 4096) box (cid := cid) (t := t)
    obtain ⟨hge2, _, _, ht254, ht365, _⟩ := hrt.2 h239
    change E.mMin + 2 ≤ (sz.NM : ℤ) at hge2
    change evalInt env M₀ t254 = some (((sz.NM : ℤ) - 1) * 64) at ht254
    change evalInt env M₀ t365 = some (((sz.NM : ℤ) - 2 - E.mMin) * 64) at ht365
    have hm_rng := E.hmMin_rng; have ht43 := E.ht43
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have : evalInt env M₀ t368 = some ((((sz.NM : ℤ) - 1) * 64 + (box : ℤ) / 64 % 64) % 2 ^ 32) := by
        structural_eval_dag
      rw [this]; congr 1; omega
    · have : evalInt env M₀ t372 = some (64 + (box : ℤ) / 64 % 64 + E.mMin * 64 + ((sz.NM : ℤ) - 2 - E.mMin) * 64) := by
        structural_eval_dag
      rw [this]; congr 1; ring
  have hrow_t26 : ∀ (cid : Dim3) (t : Nat) (hgrid : InGrid L summary.ntid cid t),
      ∀ (box : Nat), (box : ℤ) < 4096 →
      let env := cutIterBoxEnv cuts L cid t none 0 (some 4096) box
      HoldsIn env M₀ t14 →
      0 ≤ ((sz.NM : ℤ) - 1) * 64 + (box : ℤ) / 64 % 64 ∧
      ((sz.NM : ℤ) - 1) * 64 + (box : ℤ) / 64 % 64 < 2 ^ 31 ∧
      evalInt env M₀ t374 = some (((sz.NM : ℤ) - 1) * 64 + (box : ℤ) / 64 % 64) ∧
      evalInt env M₀ t378 = some (((sz.NM : ℤ) - 1) * 64 + (box : ℤ) / 64 % 64) := by
    intro cid t hgrid box hbox_lt env h14
    set S := extract_lpt_sched C hL hgrid hcuts
    set E := eval_lpt_core (t := t) C S none 0 (some 4096) box
    have hrt := read_tail_terms C S (some 4096) box (cid := cid) (t := t)
    obtain ⟨ht258, ht260⟩ := hrt.1 h14
    change evalInt env M₀ _ = _ at ht258 ht260
    have hm_lt := E.ht14_imp h14; have hm_rng := E.hmMin_rng
    have hbox_ev : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [env, evalInt, SymTerm.evalVal, cutIterBoxEnv, boxEnvAt]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have : evalInt env M₀ t374 = some ((((sz.NM : ℤ) - 1) * 64 + (box : ℤ) / 64 % 64) % 2 ^ 32) := by
        structural_eval_dag
      rw [this]; congr 1; omega
    · have : evalInt env M₀ t378 = some ((box : ℤ) / 64 % 64 + ((sz.NM : ℤ) - 1) * 64) := by
        structural_eval_dag
      rw [this]; congr 1; ring
  dsimp only [summary, List.drop] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact htail_qdO false false t239 t361 t366 t364 2 hrow_t22 rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact htail_qdO false true t239 t361 t366 t367 2 hrow_t22 rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact htail_qdO true false t239 t368 t372 t371 1 hrow_t24 rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact htail_qdO true true t239 t368 t372 t373 1 hrow_t24 rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact htail_qdO false false t14 t374 t378 t377 1 hrow_t26 rfl
  rcases List.mem_cons.mp hr with rfl | hr
  · exact htail_qdO false true t14 t374 t378 t379 1 hrow_t26 rfl
  · cases hr

end StructuralProofs

end FA_3.FlashAttnBwdSm90.b2656a37e7.Structural
