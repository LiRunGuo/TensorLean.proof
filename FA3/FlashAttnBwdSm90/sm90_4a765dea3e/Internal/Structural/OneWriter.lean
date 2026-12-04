import FA3.FlashAttnBwdSm90.sm90_4a765dea3e.Internal.Structural.Core

/-! Disjointness and output-coverage proofs for `FA-3/FlashAttnBwdSm90` (`4a765dea3e`, GQA). -/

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

private theorem dqAccumView_alloc_eq {L : Launch 𝕜} {sz : Sizes} :
    (dqAccumView (𝕜 := 𝕜) sz).allocation (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = none := rfl
private theorem dkAccumView_alloc_eq {L : Launch 𝕜} {sz : Sizes} :
    (dkAccumView (𝕜 := 𝕜) sz).allocation (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = none := rfl
private theorem dvAccumView_alloc_eq {L : Launch 𝕜} {sz : Sizes} :
    (dvAccumView (𝕜 := 𝕜) sz).allocation (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = none := rfl

private theorem write_all_props :
    ∀ n (hn : n < summary.writes.length),
      summary.writes[n].bytes = 4 ∧ summary.writes[n].span = 1 ∧ summary.writes[n].atomic = true ∧
      ((summary.writes[n].elem.view = 0 ∨ summary.writes[n].elem.view = 1 ∨ summary.writes[n].elem.view = 2) ∨
       (summary.writes[n].elem.view = 5 ∨ summary.writes[n].elem.view = 6 ∨ summary.writes[n].elem.view = 7)) := by
  intro n hn
  have hlt : n < 13 := hn
  interval_cases n <;> exact ⟨rfl, rfl, rfl, by
    first
    | exact Or.inl (Or.inl rfl)
    | exact Or.inl (Or.inr (Or.inl rfl))
    | exact Or.inl (Or.inr (Or.inr rfl))
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))⟩

private theorem write_padding_cell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {cuts : CutVal}
    (C : BwdCtx L M₀ sz)
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    (hwl : ∀ w ∈ summary.writes, summary.BoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w)
    {n : ℕ} (hn : n < summary.writes.length)
    {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))}
    (ho : layout.outputs[summary.writes[n].elem.view]? = some o)
    {c' : Dim3} {t' it' bx' : ℕ} {a' : ℤ} {idx' : List ℤ}
    (hgr' : InGrid L summary.ntid c' t')
    (hit' : LoopSummary.InIteration summary.writes[n].loop (cutThreadEnv cuts L c' t') M₀ it')
    (hbx' : InBox summary.writes[n].boxElems bx')
    (hgd' : HoldsIn (cutIterBoxEnv cuts L c' t' summary.writes[n].loop it' summary.writes[n].boxElems bx') M₀ summary.writes[n].guard)
    (ha' : evalInt (cutIterBoxEnv cuts L c' t' summary.writes[n].loop it' summary.writes[n].boxElems bx') M₀ summary.writes[n].addr = some a')
    (hi' : summary.writes[n].elem.indicesAt (cutIterBoxEnv cuts L c' t' summary.writes[n].loop it' summary.writes[n].boxElems bx') M₀ = some idx')
    (hpad' : ¬ o.shape.InShape (bumpLast idx' 0)) :
    summary.writes[n].bytes = 4 ∧
    o.BufferCell params binding L a' .w32 ∧
    0 ≤ a' ∧ a' + 4 ≤ 2 ^ 64 ∧
    (summary.writes[n].elem.view = 0 → a' % 4 = paramInt L 64 .w64 % 4) ∧
    (summary.writes[n].elem.view = 1 → a' % 4 = paramInt L 1088 .w64 % 4) ∧
    (summary.writes[n].elem.view = 2 → a' % 4 = paramInt L 1128 .w64 % 4) := by
  obtain ⟨hbytes, hspan, _, _⟩ := write_all_props n hn
  obtain ⟨_, hl⟩ := hwl summary.writes[n] (List.getElem_mem hn) c' t' hgr'
  obtain ⟨o', ho', fl', hfl', idx'', hi'', s', hs', hsp', _, hcase⟩ := hl it' hit' bx' hbx' hgd' layout hlay
  rw [ho, Option.some.injEq] at ho'; subst ho'
  rw [hi', Option.some.injEq] at hi''; subst hi''
  rw [ha', Option.some.injEq] at hs'; subst hs'
  rcases hcase with hsh | ⟨_, hpd⟩
  · exact absurd (hsh 0 hsp').1 hpad'
  · obtain ⟨_, p, wt, hbc, hwb, hsa, _, _⟩ := hpd 0 hsp'
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hsa
    have hwt : wt = .w32 := by
      cases wt <;> simp [Width.bytes, hbytes, hspan] at hwb ⊢
    subst hwt
    have hbound := ((C.hobuf layout hlay _ o ho).1 p .w32 hbc).1
    have hpa : a' = p := by
      rw [hsa]; simp only [Width.bytes] at hbound
      exact Int.emod_eq_of_lt hbound.1 (by omega)
    subst hpa
    refine ⟨hbytes, hbc, hbound.1, hbound.2, ?_, ?_, ?_⟩
    · intro hv0
      rw [hv0] at ho
      have ho0 := bwd_layout_outputs_0_eq hlay
      rw [ho0, Option.some.injEq] at ho; subst ho
      rcases hbc with ⟨name, hname, base, tar, hsrc, hwt', dims, _, coords, _, hp_eq⟩ | ⟨_, _, _, halloc, _⟩
      · rw [dqAccumView_buffer_eq, Option.some.injEq] at hname; subst hname
        dsimp only [MemSpec.of, memSpec] at hsrc
        rw [dq_accum_srcVar C, Option.some.injEq] at hsrc
        injection hsrc with hb_eq _; subst hb_eq
        rw [hp_eq]; simp only [Width.bytes]; omega
      · rw [dqAccumView_alloc_eq] at halloc; cases halloc
    · intro hv1
      rw [hv1] at ho
      have ho1 := bwd_layout_outputs_1_eq hlay
      rw [ho1, Option.some.injEq] at ho; subst ho
      rcases hbc with ⟨name, hname, base, tar, hsrc, hwt', dims, _, coords, _, hp_eq⟩ | ⟨_, _, _, halloc, _⟩
      · rw [dkAccumView_buffer_eq, Option.some.injEq] at hname; subst hname
        dsimp only [MemSpec.of, memSpec] at hsrc
        rw [dk_accum_srcVar C, Option.some.injEq] at hsrc
        injection hsrc with hb_eq _; subst hb_eq
        rw [hp_eq]; simp only [Width.bytes]; omega
      · rw [dkAccumView_alloc_eq] at halloc; cases halloc
    · intro hv2
      rw [hv2] at ho
      have ho2 := bwd_layout_outputs_2_eq hlay
      rw [ho2, Option.some.injEq] at ho; subst ho
      rcases hbc with ⟨name, hname, base, tar, hsrc, hwt', dims, _, coords, _, hp_eq⟩ | ⟨_, _, _, halloc, _⟩
      · rw [dvAccumView_buffer_eq, Option.some.injEq] at hname; subst hname
        dsimp only [MemSpec.of, memSpec] at hsrc
        rw [dv_accum_srcVar C, Option.some.injEq] at hsrc
        injection hsrc with hb_eq _; subst hb_eq
        rw [hp_eq]; simp only [Width.bytes]; omega
      · rw [dvAccumView_alloc_eq] at halloc; cases halloc

theorem one_writer : summary.IterBoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.iterBoxOneWriter_of_elems_pre (memSpec (𝕜 := 𝕜)) ?_ ?_
  · intro n₁ n₂ h₁ h₂ _hle
    obtain ⟨hb1, hs1, _, _⟩ := write_all_props n₁ h₁
    obtain ⟨hb2, hs2, _, _⟩ := write_all_props n₂ h₂
    exact summary.iterBoxOneWriterElems_of_span_one (memSpec (𝕜 := 𝕜)) hs1 hs2 (by rw [hb1, hb2])
  · intro n₁ n₂ h₁ h₂ _hle L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts hplaced layout hlay o₁ ho₁ o₂ ho₂
      cid cid' t t' iter₁ iter₂ box₁ box₂ a₁ a₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂ ha₁ ha₂ idx₁ hi₁ hpad₁ idx₂ hi₂ hpad₂ hmeet
    change Sizes at sz
    have C := extract_bwd_ctx hL hT hM hSp hpre
    have hwl := hplaced.2.2.2
    have hnoBuf_of_view : ∀ {v : ℕ} {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))},
        (v = 5 ∨ v = 6 ∨ v = 7) → layout.outputs[v]? = some o → o.hasBuffer binding params L = false := by
      intro v o hv ho
      dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
      rcases Option.some.inj hlay with rfl
      rcases hv with rfl | rfl | rfl <;>
        simp only [Spec.Layout.outputs, GetElem?.getElem?, List.getElem?_cons_zero, List.getElem?_cons_succ] at ho <;>
        rcases Option.some.inj ho with rfl <;>
        simp [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance,
          Spec.TensorLayout.of, Spec.TensorLayout.buffer, Spec.TensorLayout.allocation, String.reduceAppend, reduceBindingIsSome]
    rcases (write_all_props n₁ h₁).2.2.2 with hview_cases | hws1
    · rcases (write_all_props n₂ h₂).2.2.2 with _ | hws2
      · obtain ⟨hb1_4, hbc1, ha1_nn, _, hm1_0, hm1_1, hm1_2⟩ :=
          write_padding_cell C hlay hwl h₁ ho₁ hg hit₁ hb₁ hg₁ ha₁ hi₁ (hpad₁ 0 (by rw [(write_all_props n₁ h₁).2.1]; omega))
        obtain ⟨hb2_4, hbc2, ha2_nn, _, hm2_0, hm2_1, hm2_2⟩ :=
          write_padding_cell C hlay hwl h₂ ho₂ hg' hit₂ hb₂ hg₂ ha₂ hi₂ (hpad₂ 0 (by rw [(write_all_props n₂ h₂).2.1]; omega))
        rw [hb1_4, hb2_4] at hmeet ⊢
        by_cases hveq : summary.writes[n₁].elem.view = summary.writes[n₂].elem.view
        · rcases hview_cases with hv | hv | hv
          · exact ⟨aligned4_overlap_eq ha1_nn ha2_nn (hm1_0 hv) (hm2_0 (hveq.symm.trans hv)) hmeet, rfl⟩
          · exact ⟨aligned4_overlap_eq ha1_nn ha2_nn (hm1_1 hv) (hm2_1 (hveq.symm.trans hv)) hmeet, rfl⟩
          · exact ⟨aligned4_overlap_eq ha1_nn ha2_nn (hm1_2 hv) (hm2_2 (hveq.symm.trans hv)) hmeet, rfl⟩
        · exfalso
          have hne_buf : o₂.buffer ≠ o₁.buffer := by
            rcases hview_cases with hv1 | hv1 | hv1
            · rw [hv1] at ho₁ hveq
              have ho1_eq := bwd_layout_outputs_0_eq hlay
              have hbuf1 : o₁.buffer = some "mainloop.mdQaccum" := by
                rw [← Option.some.inj (ho1_eq.symm.trans ho₁)]; exact dqAccumView_buffer_eq
              rw [hbuf1]
              exact bwd_other_outputs_ne_dqaccum hlay (Ne.symm hveq) ho₂
            · rw [hv1] at ho₁ hveq
              have ho1_eq := bwd_layout_outputs_1_eq hlay
              have hbuf1 : o₁.buffer = some "epilogue.mdKaccum" := by
                rw [← Option.some.inj (ho1_eq.symm.trans ho₁)]; exact dkAccumView_buffer_eq
              rw [hbuf1]
              exact bwd_other_outputs_ne_dkaccum hlay (Ne.symm hveq) ho₂
            · rw [hv1] at ho₁ hveq
              have ho1_eq := bwd_layout_outputs_2_eq hlay
              have hbuf1 : o₁.buffer = some "epilogue.mdVaccum" := by
                rw [← Option.some.inj (ho1_eq.symm.trans ho₁)]; exact dvAccumView_buffer_eq
              rw [hbuf1]
              exact bwd_other_outputs_ne_dvaccum hlay (Ne.symm hveq) ho₂
          have hdisj := (((C.hobuf layout hlay _ o₁ ho₁).1 a₁ .w32 hbc1).2.2 _ o₂ ho₂ hne_buf).2 a₂ .w32 hbc2
          simp only [Width.bytes, Nat.cast_ofNat] at hdisj
          have ha1_eq : (a₁.toNat : ℤ) = a₁ := Int.toNat_of_nonneg ha1_nn
          have ha2_eq : (a₂.toNat : ℤ) = a₂ := Int.toNat_of_nonneg ha2_nn
          rcases hdisj with hd | hd <;> rcases hmeet with hm | ⟨hm1, hm2⟩
          · have : (a₁.toNat : ℤ) = (a₂.toNat : ℤ) := by exact_mod_cast hm
            linarith
          · have : (a₂.toNat : ℤ) < (a₁.toNat : ℤ) + 4 := by exact_mod_cast hm2
            linarith
          · have : (a₁.toNat : ℤ) = (a₂.toNat : ℤ) := by exact_mod_cast hm
            linarith
          · have : (a₁.toNat : ℤ) < (a₂.toNat : ℤ) + 4 := by exact_mod_cast hm1
            linarith
      · exact False.elim (boxOneWriterPadding_contra_noBuffer hlay (hwl _ (List.getElem_mem h₂)) ho₂ (hnoBuf_of_view hws2 ho₂) hg' hit₂ hb₂ hg₂ hi₂ hpad₂)
    · exact False.elim (boxOneWriterPadding_contra_noBuffer hlay (hwl _ (List.getElem_mem h₁)) ho₁ (hnoBuf_of_view hws1 ho₁) hg hit₁ hb₁ hg₁ hi₁ hpad₁)

private theorem isAtomicAccumView_0 : summary.isAtomicAccumView 0 = true := by
  unfold StructuralSummary.isAtomicAccumView
  dsimp only [summary, StructuralSummary.writes, List.filter, WriteEventSummary.elem, ViewElem.view,
    WriteEventSummary.atomic, beq_iff_eq, List.isEmpty, List.all]
  rfl

private theorem isAtomicAccumView_1 : summary.isAtomicAccumView 1 = true := by
  unfold StructuralSummary.isAtomicAccumView
  dsimp only [summary, StructuralSummary.writes, List.filter, WriteEventSummary.elem, ViewElem.view,
    WriteEventSummary.atomic, beq_iff_eq, List.isEmpty, List.all]
  rfl

private theorem isAtomicAccumView_2 : summary.isAtomicAccumView 2 = true := by
  unfold StructuralSummary.isAtomicAccumView
  dsimp only [summary, StructuralSummary.writes, List.filter, WriteEventSummary.elem, ViewElem.view,
    WriteEventSummary.atomic, beq_iff_eq, List.isEmpty, List.all]
  rfl

theorem elements_written : summary.IterNestedBoxPresentElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k hk L M₀ sz s_st i_in cuts hL hT hM hSp hpre hcuts layout hlay view hview hws idx habs
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  dsimp only [Spec.Layout.outputs, GetElem?.getElem?] at hview
  rcases k with _ | k
  · rw [isAtomicAccumView_0] at hk; cases hk
  rcases k with _ | k
  · rw [isAtomicAccumView_1] at hk; cases hk
  rcases k with _ | k
  · rw [isAtomicAccumView_2] at hk; cases hk
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    rcases Option.some.inj hview with rfl
    rcases s_st with ⟨s_dq, s_dk_acc, s_dv_acc, s_dk, s_dv⟩
    cases s_dk with
    | none =>
      dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec, CUDA.flash_attention_3.src.hopper.flash.backward,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.TensorLayout.tensor, HasShape.shape] at idx habs
      rcases idx with ⟨eb, ej, eg, ed, ⟨⟩⟩
      change Spec.Lowering.absent (𝕜 := 𝕜) (none : Option (Tensor 𝕜 [])) = false at habs
      have ht : Spec.Lowering.absent (𝕜 := 𝕜) (none : Option (Tensor 𝕜 [])) = true := by
        unfold Spec.Lowering.absent Spec.Lowering.srcValue; dsimp only; split_ifs with h
        · rfl
        · exact absurd rfl h
      rw [ht] at habs; cases habs
    | some acc =>
      exfalso
      dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec, CUDA.flash_attention_3.src.hopper.flash.backward,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.TensorLayout.tensor, HasShape.shape] at idx
      rcases idx with ⟨eb, ej, eg, ed, ⟨⟩⟩
      have hlower := hpre.2
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnBwdSm90_spec, Spec.Lowering.lower] at hlower
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
      have hdkin := hlower.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨eb, ej, eg, ed, ()⟩
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance,
        Spec.TensorLayout.of, Spec.TensorLayout.tensor, Spec.TensorLayout.var, Spec.TensorLayout.f_layout,
        Spec.TensorLayout.shape, HasShape.shape, Spec.Lowering.Tolerance.holds_none,
        Spec.Lowering.Tolerance.elemHolds_none, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Option.entries, Spec.HasEntries.entriesOf, id_eq] at hdkin
      simp only [cast_eq, Option.map_some] at hdkin
      have hvar_none : srcVar binding params L "epilogue.ptr_dK" = none := by
        simp only [reduceSrcVarFast, srcVarFromOpt]
      have hsrc_s : (Spec.Lowering.srcValue (𝕜 := 𝕜) (some (acc eb ej eg ed) : Option (Tensor 𝕜 []))).isSome = true := by
        unfold Spec.Lowering.srcValue; dsimp only; split_ifs with h
        · rfl
        · exact absurd rfl h
      simp only [Spec.Layout.Expr.add_eq, Spec.Lowering.eval, hvar_none, Bind.bind, Option.bind, Option.bind_none,
        Spec.Lowering.deref, ite_self] at hdkin
      change Spec.Lowering.SrcValue.Same none
        (Spec.Lowering.srcValue (𝕜 := 𝕜) (some (acc eb ej eg ed) : Option (Tensor 𝕜 []))) at hdkin
      cases hs : Spec.Lowering.srcValue (𝕜 := 𝕜) (some (acc eb ej eg ed) : Option (Tensor 𝕜 [])) with
      | none => simp [hs] at hsrc_s
      | some v => rw [hs] at hdkin; cases hdkin
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    rcases Option.some.inj hview with rfl
    rcases s_st with ⟨s_dq, s_dk_acc, s_dv_acc, s_dk, s_dv⟩
    cases s_dv with
    | none =>
      dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec, CUDA.flash_attention_3.src.hopper.flash.backward,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.TensorLayout.tensor, HasShape.shape] at idx habs
      rcases idx with ⟨eb, ej, eg, ed, ⟨⟩⟩
      change Spec.Lowering.absent (𝕜 := 𝕜) (none : Option (Tensor 𝕜 [])) = false at habs
      have ht : Spec.Lowering.absent (𝕜 := 𝕜) (none : Option (Tensor 𝕜 [])) = true := by
        unfold Spec.Lowering.absent Spec.Lowering.srcValue; dsimp only; split_ifs with h
        · rfl
        · exact absurd rfl h
      rw [ht] at habs; cases habs
    | some acc =>
      exfalso
      dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec, CUDA.flash_attention_3.src.hopper.flash.backward,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.TensorLayout.tensor, HasShape.shape] at idx
      rcases idx with ⟨eb, ej, eg, ed, ⟨⟩⟩
      have hlower := hpre.2
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnBwdSm90_spec, Spec.Lowering.lower] at hlower
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
      have hdvin := hlower.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨eb, ej, eg, ed, ()⟩
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance,
        Spec.TensorLayout.of, Spec.TensorLayout.tensor, Spec.TensorLayout.var, Spec.TensorLayout.f_layout,
        Spec.TensorLayout.shape, HasShape.shape, Spec.Lowering.Tolerance.holds_none,
        Spec.Lowering.Tolerance.elemHolds_none, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Option.entries, Spec.HasEntries.entriesOf, id_eq] at hdvin
      simp only [cast_eq, Option.map_some] at hdvin
      have hvar_none : srcVar binding params L "epilogue.ptr_dV" = none := by
        simp only [reduceSrcVarFast, srcVarFromOpt]
      have hsrc_s : (Spec.Lowering.srcValue (𝕜 := 𝕜) (some (acc eb ej eg ed) : Option (Tensor 𝕜 []))).isSome = true := by
        unfold Spec.Lowering.srcValue; dsimp only; split_ifs with h
        · rfl
        · exact absurd rfl h
      simp only [Spec.Layout.Expr.add_eq, Spec.Lowering.eval, hvar_none, Bind.bind, Option.bind, Option.bind_none,
        Spec.Lowering.deref, ite_self] at hdvin
      change Spec.Lowering.SrcValue.Same none
        (Spec.Lowering.srcValue (𝕜 := 𝕜) (some (acc eb ej eg ed) : Option (Tensor 𝕜 []))) at hdvin
      cases hs : Spec.Lowering.srcValue (𝕜 := 𝕜) (some (acc eb ej eg ed) : Option (Tensor 𝕜 [])) with
      | none => simp [hs] at hsrc_s
      | some v => rw [hs] at hdvin; cases hdvin
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview; rcases Option.some.inj hview with rfl; simp at hws
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview; rcases Option.some.inj hview with rfl; simp at hws
  rcases k with _ | k
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview; rcases Option.some.inj hview with rfl; simp at hws
  simp only [List.getElem?_cons_succ, List.getElem?_nil] at hview; cases hview

end StructuralProofs

end FA_3.FlashAttnBwdSm90.«4a765dea3e».Structural
