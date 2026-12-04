import FA3.FlashAttnBwdSm90.sm90_0b2555204f.Internal.Structural.DqCore

/-! Write-target and loop-trip lemmas for `FA-3/FlashAttnBwdSm90` (`0b2555204f`). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«0b2555204f».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]


theorem dq_accum_write_target {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (C : BwdCtx L M₀ sz)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {b h mBlock k : ℤ}
    (hb : 0 ≤ b ∧ b < sz.B) (hh : 0 ≤ h ∧ h < ((sz.Hk * sz.G : ℕ) : ℤ))
    (hm : 0 ≤ mBlock ∧ mBlock < sz.NM) (hk : 0 ≤ k ∧ k < 10240)
    {start : ℤ}
    (hstart : start = (paramInt L 64 .w64 + (b * paramInt L 96 .w64 + h * paramInt L 88 .w64 + mBlock * 10240 + k) * 4) % 2 ^ 64) :
    let iL : ℤ := k % 2 + k / 4 % 4 * 2 + k / 512 % 10 * 8
    let dL : ℤ := k / 2 % 2 * 8 + k / 16 % 8 + k / 128 % 4 * 16 + k / 5120 % 2 * 64
    let idx : List ℤ := [b, h, iL + mBlock * 80, dL]
    ∃ view, layout.outputs[0]? = some view ∧ ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape), view.f_layout = some f_layout ∧
      ((∀ j : ℕ, j < 1 → view.shape.InShape (bumpLast idx j) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0)) ∨
      (view.hasBuffer binding params L ∧ ∀ j : ℕ, j < 1 → ¬ view.shape.InShape (bumpLast idx j) ∧
        ∃ p w_t, view.BufferCell params binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
          start = (p - j * w_t.bytes) % 2 ^ 64 ∧ (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0) ∧
          ∀ (k' : ℕ) (o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))),
            layout.outputs[k']? = some o →
            ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
              p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p)) := by
  intro iL dL idx
  have hrt_all := wgmma_roundtrip_80x128_swapAB k hk.1 hk.2
  have hiL_rng : 0 ≤ iL ∧ iL < 80 := ⟨hrt_all.1, hrt_all.2.1⟩
  have hdL_rng : 0 ≤ dL ∧ dL < 128 := ⟨hrt_all.2.2.1, hrt_all.2.2.2.1⟩
  have hrt_eq : dL % 64 / 16 * 128 + dL % 8 * 16 + iL % 80 % 8 / 2 * 4 + dL % 16 / 8 * 2 +
      iL % 80 % 2 + iL % 80 / 8 * 512 + (dL / 64 + 2 * (iL / 80)) * 5120 = k := hrt_all.2.2.2.2
  clear hrt_all
  change ∃ view, layout.outputs[0]? = some view ∧ ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape), view.f_layout = some f_layout ∧
      ((∀ j : ℕ, j < 1 → view.shape.InShape (bumpLast [b, h, iL + mBlock * 80, dL] j) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast [b, h, iL + mBlock * 80, dL] j →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0)) ∨
      (view.hasBuffer binding params L ∧ ∀ j : ℕ, j < 1 → ¬ view.shape.InShape (bumpLast [b, h, iL + mBlock * 80, dL] j) ∧
        ∃ p w_t, view.BufferCell params binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
          start = (p - j * w_t.bytes) % 2 ^ 64 ∧ (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0) ∧
          ∀ (k' : ℕ) (o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))),
            layout.outputs[k']? = some o →
            ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
              p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p))
  clear idx
  generalize iL = iLv at hiL_rng hrt_eq ⊢
  generalize dL = dLv at hdL_rng hrt_eq ⊢
  have hb_fin : b.toNat < sz.B := by clear hrt_eq; omega
  have hsq_b : (sz.seqlen_q ⟨b.toNat, hb_fin⟩ : ℤ) = paramInt L 0 .w32 := C.hseqq_eq ⟨b.toNat, hb_fin⟩
  have ho0 : layout.outputs[0]? = some (dqAccumView (𝕜 := 𝕜) sz) := bwd_layout_outputs_0_eq hlay
  have hfl_ex : ∃ (f_layout : Spec.Shape.Tensor Layout.Expr (dqAccumView (𝕜 := 𝕜) sz).shape),
      (dqAccumView (𝕜 := 𝕜) sz).f_layout = some f_layout := by
    dsimp only [dqAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.head,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Spec.TensorLayout.f_layout]
    exact ⟨_, rfl⟩
  obtain ⟨f_layout, hfl⟩ := hfl_ex
  refine ⟨dqAccumView (𝕜 := 𝕜) sz, ho0, f_layout, hfl, ?_⟩
  by_cases hin : iLv + mBlock * 80 < (sz.seqlen_q ⟨b.toNat, hb_fin⟩ : ℤ) ∧ dLv < (sz.D : ℤ)
  · left
    intro j hj
    have hj0 : j = 0 := by clear hrt_eq; omega
    subst hj0; simp only [bumpLast_zero]
    refine ⟨(by
      dsimp only [dqAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.head,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape,
        Spec.TensorLayout.shape, Spec.Shape.InShape]
      exact ⟨⟨hb.1, hb.2⟩, ⟨hh.1, by clear hrt_eq; omega⟩, ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩, ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩, trivial⟩), ?_⟩
    intro e he
    have he' : e.toInts = [b, h, iLv + mBlock * 80, dLv] := he
    dsimp only [dqAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.head,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape] at e he' f_layout hfl ⊢
    rcases Option.some.inj hfl with rfl
    rcases e with ⟨eb, eh, ei, ed, ⟨⟩⟩
    simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he'
    obtain ⟨heb, heh, hei, hed⟩ := he'
    refine ⟨_, .float .fp32, .w32, (by
      dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq]
      have h_ev := dq_accum_eval C eb eh ei ed
      simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev ⊢
      exact h_ev), rfl, rfl, ?_, Or.inl trivial⟩
    have hi_div : (ei.val : ℤ) / 80 = mBlock := by clear hrt_eq; omega
    have hi_mod : (ei.val : ℤ) % 80 = iLv := by clear hrt_eq; omega
    have hd_eq : (ed.val : ℤ) = dLv := by clear hrt_eq; omega
    have hwg : (ed.val : ℤ) % 64 / 16 * 128 + (ed.val : ℤ) % 8 * 16 +
        (ei.val : ℤ) % 80 % 8 / 2 * 4 + (ed.val : ℤ) % 16 / 8 * 2 +
        (ei.val : ℤ) % 80 % 2 + (ei.val : ℤ) % 80 / 8 * 512 +
        ((ed.val : ℤ) / 64 + 2 * ((ei.val : ℤ) % 80 / 80)) * 5120 = k := by
      rw [hi_mod, hd_eq]
      have hiL_m80 : iLv % 80 = iLv := Int.emod_eq_of_lt hiL_rng.1 hiL_rng.2
      rw [hiL_m80] at hrt_eq
      exact hrt_eq
    rw [hi_div, hwg, heb, heh, hstart]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have hmod := mod64_signed64_stride 4 (paramInt L 64 .w64) (paramInt L 88 .w64) (paramInt L 96 .w64) h b (mBlock * 10240 + k)
    rw [show (h * signedBits .w64 (paramInt L 88 .w64) + b * signedBits .w64 (paramInt L 96 .w64) +
        mBlock * 10240 + k) = (h * signedBits .w64 (paramInt L 88 .w64) + b * signedBits .w64 (paramInt L 96 .w64) +
        (mBlock * 10240 + k)) by ring, hmod]
    congr 1; ring
  · right
    have hdims := dq_accum_buffer_dims C
    have hbase := dq_accum_srcVar C
    refine ⟨dqAccumView_hasBuffer C, ?_⟩
    intro j hj
    have hj0 : j = 0 := by clear hrt_eq; omega
    subst hj0; simp only [bumpLast_zero]
    refine ⟨?_, ?_⟩
    · intro h_in
      dsimp only [dqAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.head,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape,
        Spec.TensorLayout.shape, Spec.Shape.InShape] at h_in
      rcases h_in with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, hhi⟩, ⟨_, hhd⟩, _⟩
      exact hin ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩
    · let p : ℤ := paramInt L 64 .w64 + (h * signedBits .w64 (paramInt L 88 .w64) +
        b * signedBits .w64 (paramInt L 96 .w64) + (mBlock * 10240 + k)) * 4
      have hbcAt : (dqAccumView (𝕜 := 𝕜) sz).BufferCellAt params binding L [mBlock * 10240 + k, h, b] p .w32 := by
        left; refine ⟨"mainloop.mdQaccum", dqAccumView_buffer_eq, paramInt L 64 .w64, .float .fp32, hbase, rfl, _, hdims,
          List.Forall₂.cons ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩ (List.Forall₂.cons ⟨hh.1, hh.2⟩
            (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), ?_⟩
        simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
        dsimp only [p]; ring
      have hbc : (dqAccumView (𝕜 := 𝕜) sz).BufferCell params binding L p .w32 := by
        left; exact ⟨"mainloop.mdQaccum", dqAccumView_buffer_eq, paramInt L 64 .w64, .float .fp32, hbase, rfl, _, hdims,
          [mBlock * 10240 + k, h, b],
          List.Forall₂.cons ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩ (List.Forall₂.cons ⟨hh.1, hh.2⟩
            (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), by
              simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]; dsimp only [p]; ring⟩
      refine ⟨p, .w32, hbc, rfl, ?_, Or.inl trivial, ?_⟩
      · rw [hstart]; simp only [Nat.cast_zero, zero_mul, sub_zero]
        dsimp only [p]; rw [mod64_signed64_stride]; congr 1; ring
      · intro k' o ho' e q wo hcell
        have hob := C.hobuf layout hlay 0 _ ho0
        by_cases hk0 : k' = 0
        · subst hk0
          rw [ho0, Option.some.injEq] at ho'; subst ho'
          obtain ⟨eb, eh, ei, ed, hwo_eq, hq_eq⟩ := dqAccumView_cellAt_eq C hcell
          subst hwo_eq
          have hkv_ex : ∃ kv : ℤ,
              kv = (ed.val : ℤ) % 64 / 16 * 128 + (ed.val : ℤ) % 8 * 16 +
                (ei.val : ℤ) % 80 % 8 / 2 * 4 + (ed.val : ℤ) % 16 / 8 * 2 +
                (ei.val : ℤ) % 80 % 2 + (ei.val : ℤ) % 80 / 8 * 512 +
                ((ed.val : ℤ) / 64 + 2 * ((ei.val : ℤ) % 80 / 80)) * 5120 ∧
              0 ≤ kv ∧ kv < 10240 := by
            refine ⟨_, rfl, ?_⟩
            have hDle := C.hD_le
            have hi_m80 : (ei.val : ℤ) % 80 / 80 = 0 := Int.ediv_eq_zero_of_lt (by clear hrt_eq hq_eq; omega) (by clear hrt_eq hq_eq; omega)
            rw [hi_m80]
            have ha : 0 ≤ (ed.val : ℤ) % 64 / 16 ∧ (ed.val : ℤ) % 64 / 16 < 4 := by clear hrt_eq hq_eq; omega
            have hb' : 0 ≤ (ed.val : ℤ) % 8 ∧ (ed.val : ℤ) % 8 < 8 := by clear hrt_eq hq_eq; omega
            have hc : 0 ≤ (ei.val : ℤ) % 80 % 8 / 2 ∧ (ei.val : ℤ) % 80 % 8 / 2 < 4 := by clear hrt_eq hq_eq; omega
            have hd' : 0 ≤ (ed.val : ℤ) % 16 / 8 ∧ (ed.val : ℤ) % 16 / 8 < 2 := by clear hrt_eq hq_eq; omega
            have he' : 0 ≤ (ei.val : ℤ) % 80 % 2 ∧ (ei.val : ℤ) % 80 % 2 < 2 := by clear hrt_eq hq_eq; omega
            have hf : 0 ≤ (ei.val : ℤ) % 80 / 8 ∧ (ei.val : ℤ) % 80 / 8 < 10 := by clear hrt_eq hq_eq; omega
            have hg : 0 ≤ (ed.val : ℤ) / 64 ∧ (ed.val : ℤ) / 64 < 2 := by clear hrt_eq hq_eq; omega
            exact ⟨by linarith, by linarith⟩
          obtain ⟨kv, hkv_eq, hkv_rng⟩ := hkv_ex
          have hi_div_lt : (ei.val : ℤ) / 80 < (sz.NM : ℤ) := by
            have := C.hseqq_eq eb; have := C.hNM_eq; clear hrt_eq hq_eq hkv_eq; omega
          have heh_lt : (eh.val : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by
            exact_mod_cast eh.isLt
          have hbcAt' : (dqAccumView (𝕜 := 𝕜) sz).BufferCellAt params binding L
              [(ei.val : ℤ) / 80 * 10240 + kv, (eh.val : ℤ), (eb.val : ℤ)] q .w32 := by
            left; refine ⟨"mainloop.mdQaccum", dqAccumView_buffer_eq, paramInt L 64 .w64, .float .fp32, hbase, rfl, _, hdims,
              List.Forall₂.cons ⟨by clear hrt_eq hq_eq hkv_eq; omega, by clear hrt_eq hq_eq hkv_eq; omega⟩
                (List.Forall₂.cons ⟨Int.natCast_nonneg _, heh_lt⟩
                (List.Forall₂.cons ⟨Int.natCast_nonneg _, by dsimp only; exact_mod_cast eb.isLt⟩ List.Forall₂.nil)), ?_⟩
            simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
            rw [hq_eq, hkv_eq]; ring
          have hne : [mBlock * 10240 + k, h, b] ≠ [(ei.val : ℤ) / 80 * 10240 + kv, (eh.val : ℤ), (eb.val : ℤ)] := by
            intro heq; simp only [List.cons.injEq, and_true] at heq
            obtain ⟨hlin, hheq, hbeq⟩ := heq
            have hm_eq : mBlock = (ei.val : ℤ) / 80 := by clear hrt_eq hq_eq hkv_eq; omega
            have hk_eq : k = kv := by clear hrt_eq hq_eq hkv_eq; omega
            have hei_m80_rng : 0 ≤ (ei.val : ℤ) % 80 ∧ (ei.val : ℤ) % 80 < 80 :=
              ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
            have hed_rng : 0 ≤ (ed.val : ℤ) ∧ (ed.val : ℤ) < 128 :=
              ⟨Int.natCast_nonneg _, by exact_mod_cast lt_of_lt_of_le ed.isLt C.hD_le⟩
            have hei_m80 : (ei.val : ℤ) % 80 % 80 = (ei.val : ℤ) % 80 :=
              Int.emod_eq_of_lt hei_m80_rng.1 hei_m80_rng.2
            obtain ⟨hiLv_eq, hdLv_eq⟩ := wgmma_80x128_swapAB_inj hiL_rng hdL_rng hei_m80_rng hed_rng
              (by rw [hei_m80, hrt_eq, hk_eq, hkv_eq])
            have heb_eq : eb = ⟨b.toNat, hb_fin⟩ :=
              Fin.ext (by dsimp only; exact_mod_cast (show (eb.val : ℤ) = (b.toNat : ℤ) by rw [← hbeq, Int.toNat_of_nonneg hb.1]))
            subst heb_eq
            have hei_lt : (ei.val : ℤ) < (sz.seqlen_q ⟨b.toNat, hb_fin⟩ : ℤ) := by exact_mod_cast ei.isLt
            have hed_lt : (ed.val : ℤ) < (sz.D : ℤ) := by exact_mod_cast ed.isLt
            exact hin ⟨by rw [hiLv_eq, hm_eq, mul_comm ((ei.val : ℤ) / 80) 80, Int.emod_add_mul_ediv]; exact hei_lt, by rw [hdLv_eq]; exact hed_lt⟩
          exact hob.2 _ _ p q .w32 hbcAt hbcAt' hne
        · have hne_buf := bwd_other_outputs_ne_dqaccum hlay hk0 ho'
          exact ((hob.1 p .w32 hbc).2.2 k' o ho' hne_buf).1 e q wo hcell

theorem dq_loop_trips {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (C : BwdCtx L M₀ sz) {cid : Dim3} {t : Nat} :
    LoopSummary.TripsCounted (some { depth := 0, trips := t46, tripsHold := t49, site := 1619, entry := t5 })
      (cutThreadEnv cuts L cid t) M₀ ∧
    ∀ iter, 81 ≤ paramInt L 0 .w32 →
      LoopSummary.InIteration (some { depth := 0, trips := t46, tripsHold := t49, site := 1619, entry := t5 })
        (cutThreadEnv cuts L cid t) M₀ iter →
      (iter : ℤ) < (sz.NM : ℤ) / 2 ∧ 2 * (iter : ℤ) + 1 < (sz.NM : ℤ) := by
  set env := cutThreadEnv cuts L cid t
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
  have ht35 : evalInt env M₀ t41 = some (sz.NM : ℤ) := by
    have : evalInt env M₀ t41 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht38_of : 81 ≤ paramInt L 0 .w32 → evalInt env M₀ t44 = some ((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) := by
    intro h81
    have h38 : evalInt env M₀ t44 = some (((max (sz.NM : ℤ) 1 - (max (sz.NM : ℤ) 1) % 2) + 4294967294) % 2 ^ 32) := by
      structural_eval_dag
    rw [h38]; congr 1; omega
  have ht40_of : 81 ≤ paramInt L 0 .w32 → evalInt env M₀ t46 = some ((sz.NM : ℤ) / 2) := by
    intro h81; have h38 := ht38_of h81
    have h40 : evalInt env M₀ t46 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2 + 1) := by structural_eval_dag
    rw [h40]; congr 1; omega
  have ht4_imp : HoldsIn env M₀ t5 → 81 ≤ paramInt L 0 .w32 := by
    intro ht5
    have ht4 : HoldsIn env M₀ t4 := (holdsIn_pbin_and_elim ht5).2
    have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
      unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    have ht3 : evalInt env M₀ t3 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
      simpa [t3, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m
        (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega))
        (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
    have hv := evalInt_pnot_ite ht3
    dsimp only [t4] at ht4; rw [holdsIn_ite_iff hv] at ht4; omega
  refine ⟨?_, ?_⟩
  · intro ht4
    have h81 := ht4_imp ht4; have h38 := ht38_of h81
    have h39 : evalInt env M₀ t45 = some (((sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2) / 2) := by structural_eval_dag
    have h43 : evalInt env M₀ t49 = some 1 := by
      set x : ℤ := (sz.NM : ℤ) - (sz.NM : ℤ) % 2 - 2
      have hx0 : 0 ≤ x := by omega
      have hx_lt : x < 2 ^ 31 := by omega
      have hx_ev : x % 2 = 0 := by omega
      have h38m : EvalMod 64 env M₀ t44 x := by unfold EvalMod; rw [h38]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have h39m : EvalMod 64 env M₀ t45 (x / 2) := by unfold EvalMod; rw [h39]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.const 0)) = some 1 := by
        simpa [Cmp.eval, show x ≥ 0 by omega] using evalInt_setp_s_range (c := .ge) (w := .w64) h38m (EvalMod.const 64 env M₀ (z := 0) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hrem : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.const 2)) = some 0 := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.const 2)) = some (x % 2) := by structural_eval_dag
        rw [this, hx_ev]
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.const 2)) (SymTerm.const 0)) = some 1 := by
        have hrm : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.const 2)) 0 := by
          unfold EvalMod; rw [hrem]; rfl
        simpa using evalInt_setp_eq_mod (bas := .s) (w := .w64) hrm (EvalMod.const 64 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
      have hmul : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-2)) (t45)) ((-2) * (x / 2)) :=
        EvalCong.mulLo (t := { basic := .s, width := .w64 }) (EvalCong.of_evalInt (evalInt_const env M₀ (-2))) (EvalCong.of_evalMod h39m)
      have hsum : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-2)) (t45))) (x + (-2) * (x / 2)) :=
        EvalMod.add (t := { basic := .s, width := .w64 }) h38m hmul
      have hsum0 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-2)) (t45))) = some 0 := by
        unfold EvalMod at hsum; rw [hsum]; congr 1; omega
      have hc3 : evalInt env M₀ t48 = some 1 := by
        unfold t48; rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hsum0]
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval,
          ITy.read, Cmp.eval, toSigned, Width.bits, Option.map_some, ↓reduceIte]
        norm_num
      exact evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3
    exact (holdsIn_iff_evalInt h43).mpr rfl
  · intro iter h81 ⟨n, hn, hlt⟩
    have h40 := ht40_of h81
    rw [h40, Option.some.injEq] at hn; subst hn; omega

theorem read_loop_trips {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (C : BwdCtx L M₀ sz) {cid : Dim3} {t : Nat} :
    LoopSummary.TripsCounted (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 })
      (cutThreadEnv cuts L cid t) M₀ ∧
    ∀ iter, 161 ≤ paramInt L 0 .w32 →
      LoopSummary.InIteration (some { depth := 0, trips := t213, tripsHold := t216, site := 1878, entry := t204 })
        (cutThreadEnv cuts L cid t) M₀ iter →
      (iter : ℤ) < ((sz.NM : ℤ) - 1) / 2 ∧ 2 * (iter : ℤ) + 2 < (sz.NM : ℤ) := by
  set env := cutThreadEnv cuts L cid t
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
    simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
  have ht35 : evalInt env M₀ t41 = some (sz.NM : ℤ) := by
    have : evalInt env M₀ t41 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht193_of : 161 ≤ paramInt L 0 .w32 → evalInt env M₀ t209 = some ((sz.NM : ℤ) - 1) := by
    intro h161
    have ht35m : EvalMod 32 env M₀ t41 (sz.NM : ℤ) := by
      unfold EvalMod; rw [ht35]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    have hcm1 : EvalMod 32 env M₀ (SymTerm.const 4294967295) (-1) := by
      unfold EvalMod; rw [evalInt_const]; rfl
    have hsub : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.const 4294967295)) ((sz.NM : ℤ) + (-1)) :=
      EvalMod.add (t := { basic := .s, width := .w32 }) ht35m hcm1
    have hmax := evalInt_max_s32 hsub (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
    unfold EvalMod at hmax
    have hmax' : evalInt env M₀ t209 = some ((max ((sz.NM : ℤ) + -1) 1) % 2 ^ 32) := hmax
    rw [hmax']; congr 1; rw [show max ((sz.NM : ℤ) + -1) 1 = (sz.NM : ℤ) - 1 by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht195_of : 161 ≤ paramInt L 0 .w32 → evalInt env M₀ t211 = some ((sz.NM : ℤ) - 1 - ((sz.NM : ℤ) - 1) % 2 - 2) := by
    intro h161; have h193 := ht193_of h161
    have h195 : evalInt env M₀ t211 = some (((sz.NM : ℤ) - 1 - ((sz.NM : ℤ) - 1) % 2 + 4294967294) % 2 ^ 32) := by
      structural_eval_dag
    rw [h195]; congr 1; omega
  have ht197_of : 161 ≤ paramInt L 0 .w32 → evalInt env M₀ t213 = some (((sz.NM : ℤ) - 1) / 2) := by
    intro h161; have h195 := ht195_of h161
    have h197 : evalInt env M₀ t213 = some (((sz.NM : ℤ) - 1 - ((sz.NM : ℤ) - 1) % 2 - 2) / 2 + 1) := by
      structural_eval_dag
    rw [h197]; congr 1; omega
  have ht188_imp : HoldsIn env M₀ t204 → 161 ≤ paramInt L 0 .w32 := by
    intro h188
    have h187_neg : HoldsIn env M₀ (SymTerm.app1 (Fn1.pnot) t203) := (holdsIn_pbin_and_elim h188).2
    have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
      unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    have h187 : evalInt env M₀ t203 = some (if paramInt L 0 .w32 < 161 then 1 else 0) := by
      simpa [t203, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 161) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
    have hv := evalInt_pnot_ite h187
    rw [holdsIn_ite_iff hv] at h187_neg; omega
  refine ⟨?_, ?_⟩
  · intro h188
    have h161 := ht188_imp h188; have h195 := ht195_of h161
    have h196 : evalInt env M₀ t212 = some (((sz.NM : ℤ) - 1 - ((sz.NM : ℤ) - 1) % 2 - 2) / 2) := by structural_eval_dag
    have h200 : evalInt env M₀ t216 = some 1 := by
      set x : ℤ := (sz.NM : ℤ) - 1 - ((sz.NM : ℤ) - 1) % 2 - 2
      have h195m : EvalMod 64 env M₀ t211 x := by unfold EvalMod; rw [h195]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have h196m : EvalMod 64 env M₀ t212 (x / 2) := by unfold EvalMod; rw [h196]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t211) (SymTerm.const 0)) = some 1 := by
        simpa [Cmp.eval, show x ≥ 0 by omega] using evalInt_setp_s_range (c := .ge) (w := .w64) h195m (EvalMod.const 64 env M₀ (z := 0) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hrem : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t211) (SymTerm.const 2)) = some 0 := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t211) (SymTerm.const 2)) = some (x % 2) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t211) (SymTerm.const 2)) (SymTerm.const 0)) = some 1 := by
        have hrm : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t211) (SymTerm.const 2)) 0 := by
          unfold EvalMod; rw [hrem]; rfl
        simpa using evalInt_setp_eq_mod (bas := .s) (w := .w64) hrm (EvalMod.const 64 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
      have hmul : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-2)) (t212)) ((-2) * (x / 2)) :=
        EvalCong.mulLo (t := { basic := .s, width := .w64 }) (EvalCong.of_evalInt (evalInt_const env M₀ (-2))) (EvalCong.of_evalMod h196m)
      have hsum : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t211) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-2)) (t212))) (x + (-2) * (x / 2)) :=
        EvalMod.add (t := { basic := .s, width := .w64 }) h195m hmul
      have hsum0 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t211) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-2)) (t212))) = some 0 := by
        unfold EvalMod at hsum; rw [hsum]; congr 1; omega
      have hc3 : evalInt env M₀ t215 = some 1 := by
        unfold t215; rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hsum0]
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval,
          ITy.read, Cmp.eval, toSigned, Width.bits, Option.map_some, ↓reduceIte]
        norm_num
      exact evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3
    exact (holdsIn_iff_evalInt h200).mpr rfl
  · intro iter h161 ⟨n, hn, hlt⟩
    have h197 := ht197_of h161
    rw [h197, Option.some.injEq] at hn; subst hn; omega


theorem dk_accum_write_target {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (C : BwdCtx L M₀ sz)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {b g nBlock k : ℤ}
    (hb : 0 ≤ b ∧ b < sz.B) (hg : 0 ≤ g ∧ g < sz.Hk)
    (hn : 0 ≤ nBlock ∧ nBlock < sz.NN) (hk : 0 ≤ k ∧ k < 16384)
    {start : ℤ}
    (hstart : start = (paramInt L 1088 .w64 + (b * paramInt L 1120 .w64 + g * paramInt L 1112 .w64 + nBlock * 16384 + k) * 4) % 2 ^ 64) :
    let jL : ℤ := k / 2 % 2 * 8 + k / 16 % 8 + k / 128 % 4 * 16 + k / 8192 % 2 * 64
    let dL : ℤ := k % 2 + k / 4 % 4 * 2 + k / 512 % 16 * 8
    let idx : List ℤ := [b, g, jL + nBlock * 128, dL]
    ∃ view, layout.outputs[1]? = some view ∧ ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape), view.f_layout = some f_layout ∧
      ((∀ j : ℕ, j < 1 → view.shape.InShape (bumpLast idx j) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0)) ∨
      (view.hasBuffer binding params L ∧ ∀ j : ℕ, j < 1 → ¬ view.shape.InShape (bumpLast idx j) ∧
        ∃ p w_t, view.BufferCell params binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
          start = (p - j * w_t.bytes) % 2 ^ 64 ∧ (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0) ∧
          ∀ (k' : ℕ) (o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))),
            layout.outputs[k']? = some o →
            ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
              p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p)) := by
  intro jL dL idx
  have hrt_all := wgmma_roundtrip_128x128_dKV k hk.1 hk.2
  have hjL_rng : 0 ≤ jL ∧ jL < 128 := ⟨hrt_all.1, hrt_all.2.1⟩
  have hdL_rng : 0 ≤ dL ∧ dL < 128 := ⟨hrt_all.2.2.1, hrt_all.2.2.2.1⟩
  have hrt_eq : jL % 64 / 16 * 128 + jL % 8 * 16 + dL % 128 % 8 / 2 * 4 + jL % 16 / 8 * 2 +
      dL % 128 % 2 + dL % 128 / 8 * 512 + (jL / 64 + 2 * (dL / 128)) * 8192 = k := hrt_all.2.2.2.2
  clear hrt_all
  change ∃ view, layout.outputs[1]? = some view ∧ ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape), view.f_layout = some f_layout ∧
      ((∀ j : ℕ, j < 1 → view.shape.InShape (bumpLast [b, g, jL + nBlock * 128, dL] j) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast [b, g, jL + nBlock * 128, dL] j →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0)) ∨
      (view.hasBuffer binding params L ∧ ∀ j : ℕ, j < 1 → ¬ view.shape.InShape (bumpLast [b, g, jL + nBlock * 128, dL] j) ∧
        ∃ p w_t, view.BufferCell params binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
          start = (p - j * w_t.bytes) % 2 ^ 64 ∧ (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0) ∧
          ∀ (k' : ℕ) (o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))),
            layout.outputs[k']? = some o →
            ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
              p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p))
  clear idx
  generalize jL = jLv at hjL_rng hrt_eq ⊢
  generalize dL = dLv at hdL_rng hrt_eq ⊢
  have hb_fin : b.toNat < sz.B := by clear hrt_eq; omega
  have hsk_b : (sz.seqlen_k ⟨b.toNat, hb_fin⟩ : ℤ) = (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := C.hseqk_eq ⟨b.toNat, hb_fin⟩
  have ho1 : layout.outputs[1]? = some (dkAccumView (𝕜 := 𝕜) sz) := bwd_layout_outputs_1_eq hlay
  have hfl_ex : ∃ (f_layout : Spec.Shape.Tensor Layout.Expr (dkAccumView (𝕜 := 𝕜) sz).shape),
      (dkAccumView (𝕜 := 𝕜) sz).f_layout = some f_layout := by
    dsimp only [dkAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Spec.TensorLayout.f_layout]
    exact ⟨_, rfl⟩
  obtain ⟨f_layout, hfl⟩ := hfl_ex
  refine ⟨dkAccumView (𝕜 := 𝕜) sz, ho1, f_layout, hfl, ?_⟩
  by_cases hin : jLv + nBlock * 128 < (sz.seqlen_k ⟨b.toNat, hb_fin⟩ : ℤ) ∧ dLv < (sz.D : ℤ)
  · left
    intro j hj
    have hj0 : j = 0 := by clear hrt_eq; omega
    subst hj0; simp only [bumpLast_zero]
    refine ⟨(by
      dsimp only [dkAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape,
        Spec.TensorLayout.shape, Spec.Shape.InShape]
      exact ⟨⟨hb.1, hb.2⟩, ⟨hg.1, hg.2⟩, ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩, ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩, trivial⟩), ?_⟩
    intro e he
    have he' : e.toInts = [b, g, jLv + nBlock * 128, dLv] := he
    dsimp only [dkAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape] at e he' f_layout hfl ⊢
    rcases Option.some.inj hfl with rfl
    rcases e with ⟨eb, eg, ej, ed, ⟨⟩⟩
    simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he'
    obtain ⟨heb, heg, hej, hed⟩ := he'
    refine ⟨_, .float .fp32, .w32, (by
      dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq]
      have h_ev := dk_accum_eval C eb eg ej ed
      simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev ⊢
      exact h_ev), rfl, rfl, ?_, Or.inl trivial⟩
    have hj_div : (ej.val : ℤ) / 128 = nBlock := by clear hrt_eq; omega
    have hj_mod : (ej.val : ℤ) % 128 = jLv := by clear hrt_eq; omega
    have hd_eq : (ed.val : ℤ) = dLv := by clear hrt_eq; omega
    have hwg : (ej.val : ℤ) % 128 % 64 / 16 * 128 + (ej.val : ℤ) % 128 % 8 * 16 +
        (ed.val : ℤ) % 128 % 8 / 2 * 4 + (ej.val : ℤ) % 128 % 16 / 8 * 2 +
        (ed.val : ℤ) % 128 % 2 + (ed.val : ℤ) % 128 / 8 * 512 +
        ((ej.val : ℤ) % 128 / 64 + 2 * ((ed.val : ℤ) / 128)) * 8192 = k := by
      rw [hj_mod, hd_eq]; exact hrt_eq
    rw [hj_div, hwg, heb, heg, hstart]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have hmod := mod64_signed64_stride 4 (paramInt L 1088 .w64) (paramInt L 1112 .w64) (paramInt L 1120 .w64) g b (nBlock * 16384 + k)
    rw [show (g * signedBits .w64 (paramInt L 1112 .w64) + b * signedBits .w64 (paramInt L 1120 .w64) +
        nBlock * 16384 + k) = (g * signedBits .w64 (paramInt L 1112 .w64) + b * signedBits .w64 (paramInt L 1120 .w64) +
        (nBlock * 16384 + k)) by ring, hmod]
    congr 1; ring
  · right
    have hdims := dk_accum_buffer_dims C
    have hbase := dk_accum_srcVar C
    refine ⟨dkAccumView_hasBuffer C, ?_⟩
    intro j hj
    have hj0 : j = 0 := by clear hrt_eq; omega
    subst hj0; simp only [bumpLast_zero]
    refine ⟨?_, ?_⟩
    · intro h_in
      dsimp only [dkAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape,
        Spec.TensorLayout.shape, Spec.Shape.InShape] at h_in
      rcases h_in with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, hhj⟩, ⟨_, hhd⟩, _⟩
      exact hin ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩
    · let p : ℤ := paramInt L 1088 .w64 + (g * signedBits .w64 (paramInt L 1112 .w64) +
        b * signedBits .w64 (paramInt L 1120 .w64) + (nBlock * 16384 + k)) * 4
      have hbcAt : (dkAccumView (𝕜 := 𝕜) sz).BufferCellAt params binding L [nBlock * 16384 + k, g, b] p .w32 := by
        left; refine ⟨"epilogue.mdKaccum", dkAccumView_buffer_eq, paramInt L 1088 .w64, .float .fp32, hbase, rfl, _, hdims,
          List.Forall₂.cons ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩ (List.Forall₂.cons ⟨hg.1, hg.2⟩
            (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), ?_⟩
        simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
        dsimp only [p]; ring
      have hbc : (dkAccumView (𝕜 := 𝕜) sz).BufferCell params binding L p .w32 := by
        left; exact ⟨"epilogue.mdKaccum", dkAccumView_buffer_eq, paramInt L 1088 .w64, .float .fp32, hbase, rfl, _, hdims,
          [nBlock * 16384 + k, g, b],
          List.Forall₂.cons ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩ (List.Forall₂.cons ⟨hg.1, hg.2⟩
            (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), by
              simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]; dsimp only [p]; ring⟩
      refine ⟨p, .w32, hbc, rfl, ?_, Or.inl trivial, ?_⟩
      · rw [hstart]; simp only [Nat.cast_zero, zero_mul, sub_zero]
        dsimp only [p]; rw [mod64_signed64_stride]; congr 1; ring
      · intro k' o ho' e q wo hcell
        have hob := C.hobuf layout hlay 1 _ ho1
        by_cases hk1 : k' = 1
        · subst hk1
          rw [ho1, Option.some.injEq] at ho'; subst ho'
          obtain ⟨eb, eg, ej, ed, hwo_eq, hq_eq⟩ := dkAccumView_cellAt_eq C hcell
          subst hwo_eq
          have hkv_ex : ∃ kv : ℤ,
              kv = (ej.val : ℤ) % 128 % 64 / 16 * 128 + (ej.val : ℤ) % 128 % 8 * 16 +
                (ed.val : ℤ) % 128 % 8 / 2 * 4 + (ej.val : ℤ) % 128 % 16 / 8 * 2 +
                (ed.val : ℤ) % 128 % 2 + (ed.val : ℤ) % 128 / 8 * 512 +
                ((ej.val : ℤ) % 128 / 64 + 2 * ((ed.val : ℤ) / 128)) * 8192 ∧
              0 ≤ kv ∧ kv < 16384 := by
            refine ⟨_, rfl, ?_⟩
            have hDle := C.hD_le
            have hd_d128 : (ed.val : ℤ) / 128 = 0 := Int.ediv_eq_zero_of_lt (by clear hrt_eq hq_eq; omega) (by clear hrt_eq hq_eq; omega)
            rw [hd_d128]
            have ha : 0 ≤ (ej.val : ℤ) % 128 % 64 / 16 ∧ (ej.val : ℤ) % 128 % 64 / 16 < 4 := by clear hrt_eq hq_eq; omega
            have hb' : 0 ≤ (ej.val : ℤ) % 128 % 8 ∧ (ej.val : ℤ) % 128 % 8 < 8 := by clear hrt_eq hq_eq; omega
            have hc : 0 ≤ (ed.val : ℤ) % 128 % 8 / 2 ∧ (ed.val : ℤ) % 128 % 8 / 2 < 4 := by clear hrt_eq hq_eq; omega
            have hd' : 0 ≤ (ej.val : ℤ) % 128 % 16 / 8 ∧ (ej.val : ℤ) % 128 % 16 / 8 < 2 := by clear hrt_eq hq_eq; omega
            have he' : 0 ≤ (ed.val : ℤ) % 128 % 2 ∧ (ed.val : ℤ) % 128 % 2 < 2 := by clear hrt_eq hq_eq; omega
            have hf : 0 ≤ (ed.val : ℤ) % 128 / 8 ∧ (ed.val : ℤ) % 128 / 8 < 16 := by clear hrt_eq hq_eq; omega
            have hg' : 0 ≤ (ej.val : ℤ) % 128 / 64 ∧ (ej.val : ℤ) % 128 / 64 < 2 := by clear hrt_eq hq_eq; omega
            exact ⟨by linarith, by linarith⟩
          obtain ⟨kv, hkv_eq, hkv_rng⟩ := hkv_ex
          have hj_div_lt : (ej.val : ℤ) / 128 < (sz.NN : ℤ) := by
            have := C.hseqk_eq eb; have := C.hNN_eq; clear hrt_eq hq_eq hkv_eq; omega
          have hbcAt' : (dkAccumView (𝕜 := 𝕜) sz).BufferCellAt params binding L
              [(ej.val : ℤ) / 128 * 16384 + kv, (eg.val : ℤ), (eb.val : ℤ)] q .w32 := by
            left; refine ⟨"epilogue.mdKaccum", dkAccumView_buffer_eq, paramInt L 1088 .w64, .float .fp32, hbase, rfl, _, hdims,
              List.Forall₂.cons ⟨by clear hrt_eq hq_eq hkv_eq; omega, by clear hrt_eq hq_eq hkv_eq; omega⟩
                (List.Forall₂.cons ⟨Int.natCast_nonneg _, by dsimp only; exact_mod_cast eg.isLt⟩
                (List.Forall₂.cons ⟨Int.natCast_nonneg _, by dsimp only; exact_mod_cast eb.isLt⟩ List.Forall₂.nil)), ?_⟩
            simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
            rw [hq_eq, hkv_eq]; ring
          have hne : [nBlock * 16384 + k, g, b] ≠ [(ej.val : ℤ) / 128 * 16384 + kv, (eg.val : ℤ), (eb.val : ℤ)] := by
            intro heq; simp only [List.cons.injEq, and_true] at heq
            obtain ⟨hlin, hgeq, hbeq⟩ := heq
            have hn_eq : nBlock = (ej.val : ℤ) / 128 := by clear hrt_eq hq_eq hkv_eq; omega
            have hk_eq : k = kv := by clear hrt_eq hq_eq hkv_eq; omega
            have hej_m128_rng : 0 ≤ (ej.val : ℤ) % 128 ∧ (ej.val : ℤ) % 128 < 128 :=
              ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
            have hed_rng : 0 ≤ (ed.val : ℤ) ∧ (ed.val : ℤ) < 128 :=
              ⟨Int.natCast_nonneg _, by exact_mod_cast lt_of_lt_of_le ed.isLt C.hD_le⟩
            obtain ⟨hjLv_eq, hdLv_eq⟩ := wgmma_128x128_dKV_inj hjL_rng hdL_rng hej_m128_rng hed_rng
              (by rw [hrt_eq, hk_eq, hkv_eq])
            have heb_eq : eb = ⟨b.toNat, hb_fin⟩ :=
              Fin.ext (by dsimp only; exact_mod_cast (show (eb.val : ℤ) = (b.toNat : ℤ) by rw [← hbeq, Int.toNat_of_nonneg hb.1]))
            subst heb_eq
            have hej_lt : (ej.val : ℤ) < (sz.seqlen_k ⟨b.toNat, hb_fin⟩ : ℤ) := by exact_mod_cast ej.isLt
            have hed_lt : (ed.val : ℤ) < (sz.D : ℤ) := by exact_mod_cast ed.isLt
            exact hin ⟨by rw [hjLv_eq, hn_eq, mul_comm ((ej.val : ℤ) / 128) 128, Int.emod_add_mul_ediv]; exact hej_lt, by rw [hdLv_eq]; exact hed_lt⟩
          exact hob.2 _ _ p q .w32 hbcAt hbcAt' hne
        · have hne_buf := bwd_other_outputs_ne_dkaccum hlay hk1 ho'
          exact ((hob.1 p .w32 hbc).2.2 k' o ho' hne_buf).1 e q wo hcell

theorem dv_accum_write_target {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (C : BwdCtx L M₀ sz)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {b g nBlock k : ℤ}
    (hb : 0 ≤ b ∧ b < sz.B) (hg : 0 ≤ g ∧ g < sz.Hk)
    (hn : 0 ≤ nBlock ∧ nBlock < sz.NN) (hk : 0 ≤ k ∧ k < 16384)
    {start : ℤ}
    (hstart : start = (paramInt L 1128 .w64 + (b * paramInt L 1160 .w64 + g * paramInt L 1152 .w64 + nBlock * 16384 + k) * 4) % 2 ^ 64) :
    let jL : ℤ := k / 2 % 2 * 8 + k / 16 % 8 + k / 128 % 4 * 16 + k / 8192 % 2 * 64
    let dL : ℤ := k % 2 + k / 4 % 4 * 2 + k / 512 % 16 * 8
    let idx : List ℤ := [b, g, jL + nBlock * 128, dL]
    ∃ view, layout.outputs[2]? = some view ∧ ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape), view.f_layout = some f_layout ∧
      ((∀ j : ℕ, j < 1 → view.shape.InShape (bumpLast idx j) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0)) ∨
      (view.hasBuffer binding params L ∧ ∀ j : ℕ, j < 1 → ¬ view.shape.InShape (bumpLast idx j) ∧
        ∃ p w_t, view.BufferCell params binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
          start = (p - j * w_t.bytes) % 2 ^ 64 ∧ (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0) ∧
          ∀ (k' : ℕ) (o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))),
            layout.outputs[k']? = some o →
            ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
              p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p)) := by
  intro jL dL idx
  have hrt_all := wgmma_roundtrip_128x128_dKV k hk.1 hk.2
  have hjL_rng : 0 ≤ jL ∧ jL < 128 := ⟨hrt_all.1, hrt_all.2.1⟩
  have hdL_rng : 0 ≤ dL ∧ dL < 128 := ⟨hrt_all.2.2.1, hrt_all.2.2.2.1⟩
  have hrt_eq : jL % 64 / 16 * 128 + jL % 8 * 16 + dL % 128 % 8 / 2 * 4 + jL % 16 / 8 * 2 +
      dL % 128 % 2 + dL % 128 / 8 * 512 + (jL / 64 + 2 * (dL / 128)) * 8192 = k := hrt_all.2.2.2.2
  clear hrt_all
  change ∃ view, layout.outputs[2]? = some view ∧ ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape), view.f_layout = some f_layout ∧
      ((∀ j : ℕ, j < 1 → view.shape.InShape (bumpLast [b, g, jL + nBlock * 128, dL] j) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast [b, g, jL + nBlock * 128, dL] j →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0)) ∨
      (view.hasBuffer binding params L ∧ ∀ j : ℕ, j < 1 → ¬ view.shape.InShape (bumpLast [b, g, jL + nBlock * 128, dL] j) ∧
        ∃ p w_t, view.BufferCell params binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
          start = (p - j * w_t.bytes) % 2 ^ 64 ∧ (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0) ∧
          ∀ (k' : ℕ) (o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))),
            layout.outputs[k']? = some o →
            ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
              p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p))
  clear idx
  generalize jL = jLv at hjL_rng hrt_eq ⊢
  generalize dL = dLv at hdL_rng hrt_eq ⊢
  have hb_fin : b.toNat < sz.B := by clear hrt_eq; omega
  have hsk_b : (sz.seqlen_k ⟨b.toNat, hb_fin⟩ : ℤ) = (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := C.hseqk_eq ⟨b.toNat, hb_fin⟩
  have ho2 : layout.outputs[2]? = some (dvAccumView (𝕜 := 𝕜) sz) := bwd_layout_outputs_2_eq hlay
  have hfl_ex : ∃ (f_layout : Spec.Shape.Tensor Layout.Expr (dvAccumView (𝕜 := 𝕜) sz).shape),
      (dvAccumView (𝕜 := 𝕜) sz).f_layout = some f_layout := by
    dsimp only [dvAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Spec.TensorLayout.f_layout]
    exact ⟨_, rfl⟩
  obtain ⟨f_layout, hfl⟩ := hfl_ex
  refine ⟨dvAccumView (𝕜 := 𝕜) sz, ho2, f_layout, hfl, ?_⟩
  by_cases hin : jLv + nBlock * 128 < (sz.seqlen_k ⟨b.toNat, hb_fin⟩ : ℤ) ∧ dLv < (sz.Dv : ℤ)
  · left
    intro j hj
    have hj0 : j = 0 := by clear hrt_eq; omega
    subst hj0; simp only [bumpLast_zero]
    refine ⟨(by
      dsimp only [dvAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape,
        Spec.TensorLayout.shape, Spec.Shape.InShape]
      exact ⟨⟨hb.1, hb.2⟩, ⟨hg.1, hg.2⟩, ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩, ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩, trivial⟩), ?_⟩
    intro e he
    have he' : e.toInts = [b, g, jLv + nBlock * 128, dLv] := he
    dsimp only [dvAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape] at e he' f_layout hfl ⊢
    rcases Option.some.inj hfl with rfl
    rcases e with ⟨eb, eg, ej, ed, ⟨⟩⟩
    simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he'
    obtain ⟨heb, heg, hej, hed⟩ := he'
    refine ⟨_, .float .fp32, .w32, (by
      dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq]
      have h_ev := dv_accum_eval C eb eg ej ed
      simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev ⊢
      exact h_ev), rfl, rfl, ?_, Or.inl trivial⟩
    have hj_div : (ej.val : ℤ) / 128 = nBlock := by clear hrt_eq; omega
    have hj_mod : (ej.val : ℤ) % 128 = jLv := by clear hrt_eq; omega
    have hd_eq : (ed.val : ℤ) = dLv := by clear hrt_eq; omega
    have hwg : (ej.val : ℤ) % 128 % 64 / 16 * 128 + (ej.val : ℤ) % 128 % 8 * 16 +
        (ed.val : ℤ) % 128 % 8 / 2 * 4 + (ej.val : ℤ) % 128 % 16 / 8 * 2 +
        (ed.val : ℤ) % 128 % 2 + (ed.val : ℤ) % 128 / 8 * 512 +
        ((ej.val : ℤ) % 128 / 64 + 2 * ((ed.val : ℤ) / 128)) * 8192 = k := by
      rw [hj_mod, hd_eq]; exact hrt_eq
    rw [hj_div, hwg, heb, heg, hstart]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have hmod := mod64_signed64_stride 4 (paramInt L 1128 .w64) (paramInt L 1152 .w64) (paramInt L 1160 .w64) g b (nBlock * 16384 + k)
    rw [show (g * signedBits .w64 (paramInt L 1152 .w64) + b * signedBits .w64 (paramInt L 1160 .w64) +
        nBlock * 16384 + k) = (g * signedBits .w64 (paramInt L 1152 .w64) + b * signedBits .w64 (paramInt L 1160 .w64) +
        (nBlock * 16384 + k)) by ring, hmod]
    congr 1; ring
  · right
    have hdims := dv_accum_buffer_dims C
    have hbase := dv_accum_srcVar C
    refine ⟨dvAccumView_hasBuffer C, ?_⟩
    intro j hj
    have hj0 : j = 0 := by clear hrt_eq; omega
    subst hj0; simp only [bumpLast_zero]
    refine ⟨?_, ?_⟩
    · intro h_in
      dsimp only [dvAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, HasShape.shape,
        Spec.TensorLayout.shape, Spec.Shape.InShape] at h_in
      rcases h_in with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, hhj⟩, ⟨_, hhd⟩, _⟩
      exact hin ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩
    · let p : ℤ := paramInt L 1128 .w64 + (g * signedBits .w64 (paramInt L 1152 .w64) +
        b * signedBits .w64 (paramInt L 1160 .w64) + (nBlock * 16384 + k)) * 4
      have hbcAt : (dvAccumView (𝕜 := 𝕜) sz).BufferCellAt params binding L [nBlock * 16384 + k, g, b] p .w32 := by
        left; refine ⟨"epilogue.mdVaccum", dvAccumView_buffer_eq, paramInt L 1128 .w64, .float .fp32, hbase, rfl, _, hdims,
          List.Forall₂.cons ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩ (List.Forall₂.cons ⟨hg.1, hg.2⟩
            (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), ?_⟩
        simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
        dsimp only [p]; ring
      have hbc : (dvAccumView (𝕜 := 𝕜) sz).BufferCell params binding L p .w32 := by
        left; exact ⟨"epilogue.mdVaccum", dvAccumView_buffer_eq, paramInt L 1128 .w64, .float .fp32, hbase, rfl, _, hdims,
          [nBlock * 16384 + k, g, b],
          List.Forall₂.cons ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩ (List.Forall₂.cons ⟨hg.1, hg.2⟩
            (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), by
              simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]; dsimp only [p]; ring⟩
      refine ⟨p, .w32, hbc, rfl, ?_, Or.inl trivial, ?_⟩
      · rw [hstart]; simp only [Nat.cast_zero, zero_mul, sub_zero]
        dsimp only [p]; rw [mod64_signed64_stride]; congr 1; ring
      · intro k' o ho' e q wo hcell
        have hob := C.hobuf layout hlay 2 _ ho2
        by_cases hk2 : k' = 2
        · subst hk2
          rw [ho2, Option.some.injEq] at ho'; subst ho'
          obtain ⟨eb, eg, ej, ed, hwo_eq, hq_eq⟩ := dvAccumView_cellAt_eq C hcell
          subst hwo_eq
          have hkv_ex : ∃ kv : ℤ,
              kv = (ej.val : ℤ) % 128 % 64 / 16 * 128 + (ej.val : ℤ) % 128 % 8 * 16 +
                (ed.val : ℤ) % 128 % 8 / 2 * 4 + (ej.val : ℤ) % 128 % 16 / 8 * 2 +
                (ed.val : ℤ) % 128 % 2 + (ed.val : ℤ) % 128 / 8 * 512 +
                ((ej.val : ℤ) % 128 / 64 + 2 * ((ed.val : ℤ) / 128)) * 8192 ∧
              0 ≤ kv ∧ kv < 16384 := by
            refine ⟨_, rfl, ?_⟩
            have hDvle := C.hDv_le
            have hd_d128 : (ed.val : ℤ) / 128 = 0 := Int.ediv_eq_zero_of_lt (by clear hrt_eq hq_eq; omega) (by clear hrt_eq hq_eq; omega)
            rw [hd_d128]
            have ha : 0 ≤ (ej.val : ℤ) % 128 % 64 / 16 ∧ (ej.val : ℤ) % 128 % 64 / 16 < 4 := by clear hrt_eq hq_eq; omega
            have hb' : 0 ≤ (ej.val : ℤ) % 128 % 8 ∧ (ej.val : ℤ) % 128 % 8 < 8 := by clear hrt_eq hq_eq; omega
            have hc : 0 ≤ (ed.val : ℤ) % 128 % 8 / 2 ∧ (ed.val : ℤ) % 128 % 8 / 2 < 4 := by clear hrt_eq hq_eq; omega
            have hd' : 0 ≤ (ej.val : ℤ) % 128 % 16 / 8 ∧ (ej.val : ℤ) % 128 % 16 / 8 < 2 := by clear hrt_eq hq_eq; omega
            have he' : 0 ≤ (ed.val : ℤ) % 128 % 2 ∧ (ed.val : ℤ) % 128 % 2 < 2 := by clear hrt_eq hq_eq; omega
            have hf : 0 ≤ (ed.val : ℤ) % 128 / 8 ∧ (ed.val : ℤ) % 128 / 8 < 16 := by clear hrt_eq hq_eq; omega
            have hg' : 0 ≤ (ej.val : ℤ) % 128 / 64 ∧ (ej.val : ℤ) % 128 / 64 < 2 := by clear hrt_eq hq_eq; omega
            exact ⟨by linarith, by linarith⟩
          obtain ⟨kv, hkv_eq, hkv_rng⟩ := hkv_ex
          have hj_div_lt : (ej.val : ℤ) / 128 < (sz.NN : ℤ) := by
            have := C.hseqk_eq eb; have := C.hNN_eq; clear hrt_eq hq_eq hkv_eq; omega
          have hbcAt' : (dvAccumView (𝕜 := 𝕜) sz).BufferCellAt params binding L
              [(ej.val : ℤ) / 128 * 16384 + kv, (eg.val : ℤ), (eb.val : ℤ)] q .w32 := by
            left; refine ⟨"epilogue.mdVaccum", dvAccumView_buffer_eq, paramInt L 1128 .w64, .float .fp32, hbase, rfl, _, hdims,
              List.Forall₂.cons ⟨by clear hrt_eq hq_eq hkv_eq; omega, by clear hrt_eq hq_eq hkv_eq; omega⟩
                (List.Forall₂.cons ⟨Int.natCast_nonneg _, by dsimp only; exact_mod_cast eg.isLt⟩
                (List.Forall₂.cons ⟨Int.natCast_nonneg _, by dsimp only; exact_mod_cast eb.isLt⟩ List.Forall₂.nil)), ?_⟩
            simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
            rw [hq_eq, hkv_eq]; ring
          have hne : [nBlock * 16384 + k, g, b] ≠ [(ej.val : ℤ) / 128 * 16384 + kv, (eg.val : ℤ), (eb.val : ℤ)] := by
            intro heq; simp only [List.cons.injEq, and_true] at heq
            obtain ⟨hlin, hgeq, hbeq⟩ := heq
            have hn_eq : nBlock = (ej.val : ℤ) / 128 := by clear hrt_eq hq_eq hkv_eq; omega
            have hk_eq : k = kv := by clear hrt_eq hq_eq hkv_eq; omega
            have hej_m128_rng : 0 ≤ (ej.val : ℤ) % 128 ∧ (ej.val : ℤ) % 128 < 128 :=
              ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
            have hed_rng : 0 ≤ (ed.val : ℤ) ∧ (ed.val : ℤ) < 128 :=
              ⟨Int.natCast_nonneg _, by exact_mod_cast lt_of_lt_of_le ed.isLt C.hDv_le⟩
            obtain ⟨hjLv_eq, hdLv_eq⟩ := wgmma_128x128_dKV_inj hjL_rng hdL_rng hej_m128_rng hed_rng
              (by rw [hrt_eq, hk_eq, hkv_eq])
            have heb_eq : eb = ⟨b.toNat, hb_fin⟩ :=
              Fin.ext (by dsimp only; exact_mod_cast (show (eb.val : ℤ) = (b.toNat : ℤ) by rw [← hbeq, Int.toNat_of_nonneg hb.1]))
            subst heb_eq
            have hej_lt : (ej.val : ℤ) < (sz.seqlen_k ⟨b.toNat, hb_fin⟩ : ℤ) := by exact_mod_cast ej.isLt
            have hed_lt : (ed.val : ℤ) < (sz.Dv : ℤ) := by exact_mod_cast ed.isLt
            exact hin ⟨by rw [hjLv_eq, hn_eq, mul_comm ((ej.val : ℤ) / 128) 128, Int.emod_add_mul_ediv]; exact hej_lt, by rw [hdLv_eq]; exact hed_lt⟩
          exact hob.2 _ _ p q .w32 hbcAt hbcAt' hne
        · have hne_buf := bwd_other_outputs_ne_dvaccum hlay hk2 ho'
          exact ((hob.1 p .w32 hbc).2.2 k' o ho' hne_buf).1 e q wo hcell

theorem dq_semaphore_write_target {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k : ℤ} (hk0 : 0 ≤ k) (hk_lt : k < (sz.NM : ℤ) * (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ))
    {start : ℤ} (hstart : start = (paramInt L 1000 .w64 + k * 4) % 2 ^ 64) :
    ∃ view, layout.outputs[5]? = some view ∧ ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape),
      view.f_layout = some f_layout ∧
      (∀ j : ℕ, j < 1 → view.shape.InShape (bumpLast [k] j) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast [k] j →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  simp only [Spec.Layout.outputs, GetElem?.getElem?, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine ⟨_, rfl, _, rfl, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0; simp only [bumpLast_zero]
  refine ⟨⟨⟨hk0, by exact_mod_cast hk_lt⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨ek, ⟨⟩⟩
  simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
  subst he
  refine ⟨paramInt L 1000 .w64 + (ek.val : ℤ) * 4, .int .w32 true, .w32, (by
    dsimp only [Spec.TensorLayout.of, HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
    simp only [Spec.Layout.Expr.add_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
      Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Width.bytes,
      Spec.Lowering.load_bind_decode_pointer, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.toInt,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq,
      C.hint_1000, Nat.cast_zero, Nat.cast_ofNat, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceAdd, Int.reduceLT, Int.reduceToNat, ite_true, ite_false]),
    rfl, rfl, (by rw [hstart]; simp only [Nat.cast_zero, zero_mul, sub_zero]), Or.inl trivial⟩

theorem dk_semaphore_write_target {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k : ℤ} (hk0 : 0 ≤ k) (hk_lt : k < (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ))
    {start : ℤ} (hstart : start = (paramInt L 1184 .w64 + k * 4) % 2 ^ 64) :
    ∃ view, layout.outputs[6]? = some view ∧ ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape),
      view.f_layout = some f_layout ∧
      (∀ j : ℕ, j < 1 → view.shape.InShape (bumpLast [k] j) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast [k] j →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  simp only [Spec.Layout.outputs, GetElem?.getElem?, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine ⟨_, rfl, _, rfl, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0; simp only [bumpLast_zero]
  refine ⟨⟨⟨hk0, by exact_mod_cast hk_lt⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨ek, ⟨⟩⟩
  simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
  subst he
  refine ⟨paramInt L 1184 .w64 + (ek.val : ℤ) * 4, .int .w32 true, .w32, (by
    dsimp only [Spec.TensorLayout.of, HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
    simp only [Spec.Layout.Expr.add_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
      Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Width.bytes,
      Spec.Lowering.load_bind_decode_pointer, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.toInt,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq,
      C.hint_1184, Nat.cast_zero, Nat.cast_ofNat, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceAdd, Int.reduceLT, Int.reduceToNat, ite_true, ite_false]),
    rfl, rfl, (by rw [hstart]; simp only [Nat.cast_zero, zero_mul, sub_zero]), Or.inl trivial⟩

theorem dv_semaphore_write_target {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k : ℤ} (hk0 : 0 ≤ k) (hk_lt : k < (sz.NN : ℤ) * (sz.B : ℤ) * (sz.Hk : ℤ))
    {start : ℤ} (hstart : start = (paramInt L 1192 .w64 + k * 4) % 2 ^ 64) :
    ∃ view, layout.outputs[7]? = some view ∧ ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape),
      view.f_layout = some f_layout ∧
      (∀ j : ℕ, j < 1 → view.shape.InShape (bumpLast [k] j) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast [k] j →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  simp only [Spec.Layout.outputs, GetElem?.getElem?, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine ⟨_, rfl, _, rfl, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0; simp only [bumpLast_zero]
  refine ⟨⟨⟨hk0, by exact_mod_cast hk_lt⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨ek, ⟨⟩⟩
  simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
  subst he
  refine ⟨paramInt L 1192 .w64 + (ek.val : ℤ) * 4, .int .w32 true, .w32, (by
    dsimp only [Spec.TensorLayout.of, HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
    simp only [Spec.Layout.Expr.add_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
      Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Width.bytes,
      Spec.Lowering.load_bind_decode_pointer, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.toInt,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq,
      C.hint_1192, Nat.cast_zero, Nat.cast_ofNat, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceAdd, Int.reduceLT, Int.reduceToNat, ite_true, ite_false]),
    rfl, rfl, (by rw [hstart]; simp only [Nat.cast_zero, zero_mul, sub_zero]), Or.inl trivial⟩

end StructuralProofs

end FA_3.FlashAttnBwdSm90.«0b2555204f».Structural
