import FA3.FlashAttnBwdSm90.sm90_4a765dea3e.Internal.Structural.DqCore

/-! Write-target and causal loop-trip lemmas for `FA-3/FlashAttnBwdSm90` (`«4a765dea3e»`). -/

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

theorem dq_accum_write_target {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (C : BwdCtx L M₀ sz)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {b h mBlock k : ℤ}
    (hb : 0 ≤ b ∧ b < sz.B) (hh : 0 ≤ h ∧ h < ((sz.Hk * sz.G : ℕ) : ℤ))
    (hm : 0 ≤ mBlock ∧ mBlock < sz.NM) (hk : 0 ≤ k ∧ k < 8192)
    {start : ℤ}
    (hstart : start = (paramInt L 64 .w64 + (b * paramInt L 96 .w64 + h * paramInt L 88 .w64 + mBlock * 8192 + k) * 4) % 2 ^ 64) :
    let iL : ℤ := k / 2 % 2 * 8 + k / 16 % 8 + k / 128 % 4 * 16
    let dL : ℤ := k % 2 + k / 4 % 4 * 2 + k / 512 % 8 * 8 + k / 4096 % 2 * 64
    let idx : List ℤ := [b, h, iL + mBlock * 64, dL]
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
  have hrt_all := wgmma_roundtrip_64x128_noswap k hk.1 hk.2
  have hiL_rng : 0 ≤ iL ∧ iL < 64 := ⟨hrt_all.1, hrt_all.2.1⟩
  have hdL_rng : 0 ≤ dL ∧ dL < 128 := ⟨hrt_all.2.2.1, hrt_all.2.2.2.1⟩
  have hrt_eq : iL % 64 / 16 * 128 + iL % 8 * 16 + dL % 64 % 8 / 2 * 4 + iL % 16 / 8 * 2 +
      dL % 64 % 2 + dL % 64 / 8 * 512 + (iL / 64 + 1 * (dL / 64)) * 4096 = k := hrt_all.2.2.2.2
  clear hrt_all
  change ∃ view, layout.outputs[0]? = some view ∧ ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape), view.f_layout = some f_layout ∧
      ((∀ j : ℕ, j < 1 → view.shape.InShape (bumpLast [b, h, iL + mBlock * 64, dL] j) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast [b, h, iL + mBlock * 64, dL] j →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0)) ∨
      (view.hasBuffer binding params L ∧ ∀ j : ℕ, j < 1 → ¬ view.shape.InShape (bumpLast [b, h, iL + mBlock * 64, dL] j) ∧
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
  by_cases hin : iLv + mBlock * 64 < (sz.seqlen_q ⟨b.toNat, hb_fin⟩ : ℤ) ∧ dLv < (sz.D : ℤ)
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
    have he' : e.toInts = [b, h, iLv + mBlock * 64, dLv] := he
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
    have hi_div : (ei.val : ℤ) / 64 = mBlock := by clear hrt_eq; omega
    have hi_mod : (ei.val : ℤ) % 64 = iLv := by clear hrt_eq; omega
    have hd_eq : (ed.val : ℤ) = dLv := by clear hrt_eq; omega
    have hwg : (ei.val : ℤ) % 64 % 64 / 16 * 128 + (ei.val : ℤ) % 64 % 8 * 16 +
        (ed.val : ℤ) % 64 % 8 / 2 * 4 + (ei.val : ℤ) % 64 % 16 / 8 * 2 +
        (ed.val : ℤ) % 64 % 2 + (ed.val : ℤ) % 64 / 8 * 512 +
        ((ei.val : ℤ) % 64 / 64 + 1 * ((ed.val : ℤ) / 64)) * 4096 = k := by
      rw [hi_mod, hd_eq]; exact hrt_eq
    rw [hi_div, hwg, heb, heh, hstart]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have hmod := mod64_signed64_stride 4 (paramInt L 64 .w64) (paramInt L 88 .w64) (paramInt L 96 .w64) h b (mBlock * 8192 + k)
    rw [show (h * signedBits .w64 (paramInt L 88 .w64) + b * signedBits .w64 (paramInt L 96 .w64) +
        mBlock * 8192 + k) = (h * signedBits .w64 (paramInt L 88 .w64) + b * signedBits .w64 (paramInt L 96 .w64) +
        (mBlock * 8192 + k)) by ring, hmod]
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
        b * signedBits .w64 (paramInt L 96 .w64) + (mBlock * 8192 + k)) * 4
      have hbcAt : (dqAccumView (𝕜 := 𝕜) sz).BufferCellAt params binding L [mBlock * 8192 + k, h, b] p .w32 := by
        left; refine ⟨"mainloop.mdQaccum", dqAccumView_buffer_eq, paramInt L 64 .w64, .float .fp32, hbase, rfl, _, hdims,
          List.Forall₂.cons ⟨by clear hrt_eq; omega, by clear hrt_eq; omega⟩ (List.Forall₂.cons ⟨hh.1, hh.2⟩
            (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), ?_⟩
        simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
        dsimp only [p]; ring
      have hbc : (dqAccumView (𝕜 := 𝕜) sz).BufferCell params binding L p .w32 := by
        left; exact ⟨"mainloop.mdQaccum", dqAccumView_buffer_eq, paramInt L 64 .w64, .float .fp32, hbase, rfl, _, hdims,
          [mBlock * 8192 + k, h, b],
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
              kv = (ei.val : ℤ) % 64 % 64 / 16 * 128 + (ei.val : ℤ) % 64 % 8 * 16 +
                (ed.val : ℤ) % 64 % 8 / 2 * 4 + (ei.val : ℤ) % 64 % 16 / 8 * 2 +
                (ed.val : ℤ) % 64 % 2 + (ed.val : ℤ) % 64 / 8 * 512 +
                ((ei.val : ℤ) % 64 / 64 + 1 * ((ed.val : ℤ) / 64)) * 4096 ∧
              0 ≤ kv ∧ kv < 8192 := by
            refine ⟨_, rfl, ?_⟩
            have hDle := C.hD_le
            have hi_m64 : (ei.val : ℤ) % 64 / 64 = 0 := Int.ediv_eq_zero_of_lt (by clear hrt_eq hq_eq; omega) (by clear hrt_eq hq_eq; omega)
            rw [hi_m64]
            have ha : 0 ≤ (ei.val : ℤ) % 64 % 64 / 16 ∧ (ei.val : ℤ) % 64 % 64 / 16 < 4 := by clear hrt_eq hq_eq; omega
            have hb' : 0 ≤ (ei.val : ℤ) % 64 % 8 ∧ (ei.val : ℤ) % 64 % 8 < 8 := by clear hrt_eq hq_eq; omega
            have hc : 0 ≤ (ed.val : ℤ) % 64 % 8 / 2 ∧ (ed.val : ℤ) % 64 % 8 / 2 < 4 := by clear hrt_eq hq_eq; omega
            have hd' : 0 ≤ (ei.val : ℤ) % 64 % 16 / 8 ∧ (ei.val : ℤ) % 64 % 16 / 8 < 2 := by clear hrt_eq hq_eq; omega
            have he' : 0 ≤ (ed.val : ℤ) % 64 % 2 ∧ (ed.val : ℤ) % 64 % 2 < 2 := by clear hrt_eq hq_eq; omega
            have hf : 0 ≤ (ed.val : ℤ) % 64 / 8 ∧ (ed.val : ℤ) % 64 / 8 < 8 := by clear hrt_eq hq_eq; omega
            have hg : 0 ≤ (ed.val : ℤ) / 64 ∧ (ed.val : ℤ) / 64 < 2 := by clear hrt_eq hq_eq; omega
            exact ⟨by linarith, by linarith⟩
          obtain ⟨kv, hkv_eq, hkv_rng⟩ := hkv_ex
          have hi_div_lt : (ei.val : ℤ) / 64 < (sz.NM : ℤ) := by
            have := C.hseqq_eq eb; have := C.hNM_eq; clear hrt_eq hq_eq hkv_eq; omega
          have heh_lt : (eh.val : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ) := by
            exact_mod_cast eh.isLt
          have hbcAt' : (dqAccumView (𝕜 := 𝕜) sz).BufferCellAt params binding L
              [(ei.val : ℤ) / 64 * 8192 + kv, (eh.val : ℤ), (eb.val : ℤ)] q .w32 := by
            left; refine ⟨"mainloop.mdQaccum", dqAccumView_buffer_eq, paramInt L 64 .w64, .float .fp32, hbase, rfl, _, hdims,
              List.Forall₂.cons ⟨by clear hrt_eq hq_eq hkv_eq; omega, by clear hrt_eq hq_eq hkv_eq; omega⟩
                (List.Forall₂.cons ⟨Int.natCast_nonneg _, heh_lt⟩
                (List.Forall₂.cons ⟨Int.natCast_nonneg _, by dsimp only; exact_mod_cast eb.isLt⟩ List.Forall₂.nil)), ?_⟩
            simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
            rw [hq_eq, hkv_eq]; ring
          have hne : [mBlock * 8192 + k, h, b] ≠ [(ei.val : ℤ) / 64 * 8192 + kv, (eh.val : ℤ), (eb.val : ℤ)] := by
            intro heq; simp only [List.cons.injEq, and_true] at heq
            obtain ⟨hlin, hheq, hbeq⟩ := heq
            have hm_eq : mBlock = (ei.val : ℤ) / 64 := by clear hrt_eq hq_eq hkv_eq; omega
            have hk_eq : k = kv := by clear hrt_eq hq_eq hkv_eq; omega
            have hei_m64_rng : 0 ≤ (ei.val : ℤ) % 64 ∧ (ei.val : ℤ) % 64 < 64 :=
              ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
            have hed_rng : 0 ≤ (ed.val : ℤ) ∧ (ed.val : ℤ) < 128 :=
              ⟨Int.natCast_nonneg _, by exact_mod_cast lt_of_lt_of_le ed.isLt C.hD_le⟩
            have hei_m64 : (ei.val : ℤ) % 64 % 64 = (ei.val : ℤ) % 64 :=
              Int.emod_eq_of_lt hei_m64_rng.1 hei_m64_rng.2
            obtain ⟨hiLv_eq, hdLv_eq⟩ := wgmma_64x128_noswap_inj hiL_rng hdL_rng hei_m64_rng hed_rng
              (by rw [hrt_eq, hk_eq, hkv_eq, hei_m64])
            have heb_eq : eb = ⟨b.toNat, hb_fin⟩ :=
              Fin.ext (by dsimp only; exact_mod_cast (show (eb.val : ℤ) = (b.toNat : ℤ) by rw [← hbeq, Int.toNat_of_nonneg hb.1]))
            subst heb_eq
            have hei_lt : (ei.val : ℤ) < (sz.seqlen_q ⟨b.toNat, hb_fin⟩ : ℤ) := by exact_mod_cast ei.isLt
            have hed_lt : (ed.val : ℤ) < (sz.D : ℤ) := by exact_mod_cast ed.isLt
            exact hin ⟨by rw [hiLv_eq, hm_eq, mul_comm ((ei.val : ℤ) / 64) 64, Int.emod_add_mul_ediv]; exact hei_lt, by rw [hdLv_eq]; exact hed_lt⟩
          exact hob.2 _ _ p q .w32 hbcAt hbcAt' hne
        · have hne_buf := bwd_other_outputs_ne_dqaccum hlay hk0 ho'
          exact ((hob.1 p .w32 hbc).2.2 k' o ho' hne_buf).1 e q wo hcell

theorem dq_loop_trips {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat}
    (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid) :
    let E := eval_lpt_core (t := t) C S none 0 none 0
    LoopSummary.TripsCounted (some { depth := 0, trips := t123, tripsHold := t124, site := 2139, entry := t106 })
      (cutThreadEnv cuts L cid t) M₀ ∧
    (HoldsIn (cutThreadEnv cuts L cid t) M₀ t106 → E.mMin + 2 ≤ (sz.NM : ℤ)) ∧
    ∀ iter, HoldsIn (cutThreadEnv cuts L cid t) M₀ t106 →
      LoopSummary.InIteration (some { depth := 0, trips := t123, tripsHold := t124, site := 2139, entry := t106 })
        (cutThreadEnv cuts L cid t) M₀ iter →
      (iter : ℤ) < ((sz.NM : ℤ) - E.mMin) / 2 ∧
      E.mMin + ((sz.NM : ℤ) - E.mMin) % 2 + 2 * (iter : ℤ) + 1 < (sz.NM : ℤ) := by
  intro E
  set env := cutThreadEnv cuts L cid t
  have henv_eq : cutIterBoxEnv cuts L cid t none 0 none 0 = env := by
    funext v; simp [env, cutIterBoxEnv, cutIterEnv, boxEnvAt, LoopSummary.envAt]
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hm_rng := E.hmMin_rng
  have ht5 : evalInt env M₀ t5 = some (sz.NM : ℤ) := by rw [← henv_eq]; exact E.ht5
  have ht12 : evalInt env M₀ t14 = some E.mMin := by rw [← henv_eq]; exact E.ht14
  have ht16_imp : HoldsIn env M₀ t16 → E.mMin < (sz.NM : ℤ) := fun h => E.ht16_imp (by rwa [henv_eq])
  have ht93 : evalInt env M₀ t105 = some (E.mMin + 1) := by
    have hadd := EvalMod.add (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht12 hm_rng.1 (by omega))
      (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega))
    unfold EvalMod at hadd; simp only [Width.bits] at hadd
    rw [t105, hadd]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht106_imp : HoldsIn env M₀ t106 → E.mMin + 2 ≤ (sz.NM : ℤ) := by
    intro h94
    obtain ⟨h14, hne⟩ := holdsIn_pbin_and_elim h94
    have hlt := ht16_imp h14
    have heq_ev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t5 t105) =
        some (if (sz.NM : ℤ) = E.mMin + 1 then 1 else 0) := by
      simpa [Cmp.eval] using evalInt_setp_eq_mod (bas := .s) (w := .w32)
        (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega))
        (EvalMod.of_evalInt (w := 32) ht93 (by omega) (by omega))
        (by omega) (by simp only [Width.bits]; omega) (by omega) (by simp only [Width.bits]; omega)
    have hnot := evalInt_pnot_ite heq_ev
    rw [holdsIn_ite_iff hnot] at hne; omega
  have ht109_of : E.mMin + 2 ≤ (sz.NM : ℤ) → evalInt env M₀ t109 = some (E.mMin + ((sz.NM : ℤ) - E.mMin) % 2) := by
    intro hge2
    have hsub : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w32 }) t5 t14) =
        some ((sz.NM : ℤ) - E.mMin) := by
      have hs := EvalMod.sub (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega))
        (EvalMod.of_evalInt (w := 32) ht12 hm_rng.1 (by omega))
      unfold EvalMod at hs; simp only [Width.bits] at hs
      rw [hs]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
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
    have ht15 : evalInt env M₀ t17 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) := by
      simpa [t17, Cmp.eval] using evalInt_setp_eq_mod (bas := .b) (w := .w32)
        (EvalMod.of_evalInt (w := 32) hand (by omega) (by omega))
        (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega))
        (by omega) (by simp only [Width.bits]; omega) (by omega) (by simp only [Width.bits]; omega)
    have ht16 : evalInt env M₀ t18 = some (if ((sz.NM : ℤ) - E.mMin) % 2 = 1 then 1 else 0) := by
      rw [t18, evalInt, SymTerm.evalVal, evalVal_of_evalInt ht15, evalVal_of_evalInt (evalInt_const env M₀ 0)]
      split_ifs <;> simp [Fn2.evalVal, Fn2.isData, Fn2.eval]
    have hnot16 := evalInt_pnot_ite ht16
    dsimp only [t109]
    by_cases hodd : ((sz.NM : ℤ) - E.mMin) % 2 = 1
    · rw [if_neg (by omega)] at hnot16
      rw [evalInt_selp_false hnot16 ht93, hodd]
    · rw [if_pos hodd] at hnot16
      have hev : ((sz.NM : ℤ) - E.mMin) % 2 = 0 := by omega
      rw [evalInt_selp_true hnot16 ht12, hev, add_zero]
  have ht123_of : E.mMin + 2 ≤ (sz.NM : ℤ) →
      evalInt env M₀ t120 = some (E.mMin + ((sz.NM : ℤ) - E.mMin) % 2 + 2) ∧
      evalInt env M₀ t122 = some (((sz.NM : ℤ) - E.mMin) / 2 - 1) ∧
      evalInt env M₀ t123 = some (((sz.NM : ℤ) - E.mMin) / 2) := by
    intro hge2
    have h97 := ht109_of hge2
    set m0 : ℤ := E.mMin + ((sz.NM : ℤ) - E.mMin) % 2
    have hm0_le : m0 + 2 ≤ (sz.NM : ℤ) := by dsimp only [m0]; omega
    have ht108 : evalInt env M₀ t120 = some (m0 + 2) := by
      have : evalInt env M₀ t120 = some (m0 + 2) := by structural_eval_dag
      exact this
    have ht109 : evalInt env M₀ t121 = some ((sz.NM : ℤ) - (m0 + 2) + 1) := by structural_eval_dag
    have hdiv : ((sz.NM : ℤ) - (m0 + 2) + 1) / 2 = ((sz.NM : ℤ) - E.mMin) / 2 - 1 := by
      dsimp only [m0]; omega
    have ht110 : evalInt env M₀ t122 = some (((sz.NM : ℤ) - E.mMin) / 2 - 1) := by
      have hq : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.s, width := Width.w64 }) t121 (SymTerm.const 2)) =
          some (((sz.NM : ℤ) - (m0 + 2) + 1) / 2) := by structural_eval_dag
      rw [t122, evalInt, SymTerm.evalVal, evalVal_of_evalInt (evalInt_const env M₀ 0), evalVal_of_evalInt hq]
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, toSigned, IBin.eval, Width.bits, hdiv]
      split_ifs <;> omega
    have ht111 : evalInt env M₀ t123 = some (((sz.NM : ℤ) - E.mMin) / 2) := by
      have : evalInt env M₀ t123 = some ((((sz.NM : ℤ) - E.mMin) / 2 - 1) + 1) := by structural_eval_dag
      rw [this]; congr 1; omega
    exact ⟨ht108, ht110, ht111⟩
  refine ⟨?_, ht106_imp, ?_⟩
  · intro h94
    have hge2 := ht106_imp h94
    obtain ⟨h108, h110, _⟩ := ht123_of hge2
    have h112 : evalInt env M₀ t124 = some 1 := by
      have hmul : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 })
          (SymTerm.const 2) t122) (2 * (((sz.NM : ℤ) - E.mMin) / 2 - 1)) :=
        EvalCong.mulLo (t := { basic := .s, width := .w64 })
          (EvalCong.of_evalMod (EvalMod.const 64 env M₀ (z := 2) (by omega) (by omega)))
          (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 64) h110 (by omega) (by omega)))
      have hadd := EvalMod.add (t := { basic := .s, width := .w64 })
        (EvalMod.of_evalInt (w := 64) h108 (by omega) (by omega)) hmul
      have hle := evalInt_setp_s_range (c := .le) (w := .w64) hadd
        (EvalMod.const 64 env M₀ (z := 2147483647) (by omega) (by omega))
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
      simpa [t124, Cmp.eval, show E.mMin + ((sz.NM : ℤ) - E.mMin) % 2 + 2 + 2 * (((sz.NM : ℤ) - E.mMin) / 2 - 1) ≤ 2147483647 by omega] using hle
    exact (holdsIn_iff_evalInt h112).mpr rfl
  · intro iter h94 ⟨n, hn, hlt⟩
    have hge2 := ht106_imp h94
    obtain ⟨_, _, h111⟩ := ht123_of hge2
    rw [h111, Option.some.injEq] at hn; subst hn
    exact ⟨by omega, by omega⟩

theorem read_loop_trips {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat}
    (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid) :
    let E := eval_lpt_core (t := t) C S none 0 none 0
    LoopSummary.TripsCounted (some { depth := 0, trips := t254, tripsHold := t257, site := 1768, entry := t244 })
      (cutThreadEnv cuts L cid t) M₀ ∧
    (HoldsIn (cutThreadEnv cuts L cid t) M₀ t244 → E.mMin + 3 ≤ (sz.NM : ℤ)) ∧
    ∀ iter, HoldsIn (cutThreadEnv cuts L cid t) M₀ t244 →
      LoopSummary.InIteration (some { depth := 0, trips := t254, tripsHold := t257, site := 1768, entry := t244 })
        (cutThreadEnv cuts L cid t) M₀ iter →
      (iter : ℤ) < ((sz.NM : ℤ) - E.mMin - 1) / 2 ∧
      E.mMin + 2 * (iter : ℤ) + 2 < (sz.NM : ℤ) := by
  intro E
  set env := cutThreadEnv cuts L cid t
  have henv_eq : cutIterBoxEnv cuts L cid t none 0 none 0 = env := by
    funext v; simp [env, cutIterBoxEnv, cutIterEnv, boxEnvAt, LoopSummary.envAt]
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hm_rng := E.hmMin_rng
  have ht5 : evalInt env M₀ t5 = some (sz.NM : ℤ) := by rw [← henv_eq]; exact E.ht5
  have ht12 : evalInt env M₀ t14 = some E.mMin := by rw [← henv_eq]; exact E.ht14
  have ht16_imp : HoldsIn env M₀ t16 → E.mMin < (sz.NM : ℤ) := fun h => E.ht16_imp (by rwa [henv_eq])
  have ht241_imp : HoldsIn env M₀ t241 → E.mMin + 2 ≤ (sz.NM : ℤ) := by
    intro h211
    obtain ⟨h14, hnot210⟩ := holdsIn_pbin_and_elim h211
    have hlt := ht16_imp h14
    have ht209 : EvalMod 32 env M₀ t239 ((sz.NM : ℤ) - 1) := by
      have hcm1 : EvalMod 32 env M₀ (SymTerm.const 4294967295) (-1) := by
        unfold EvalMod; rw [evalInt_const]; rfl
      have hadd := EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega)) hcm1
      simpa [t239, sub_eq_add_neg, Width.bits] using hadd
    have ht210 : evalInt env M₀ t240 = some (if E.mMin ≥ (sz.NM : ℤ) - 1 then 1 else 0) := by
      simpa [t240, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32)
        (EvalMod.of_evalInt (w := 32) ht12 hm_rng.1 (by omega)) ht209
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
    have hnot := evalInt_pnot_ite ht210
    rw [holdsIn_ite_iff hnot] at hnot210; omega
  have ht244_imp : HoldsIn env M₀ t244 → E.mMin + 3 ≤ (sz.NM : ℤ) := by
    intro h214
    obtain ⟨h211, hnot213⟩ := holdsIn_pbin_and_elim h214
    have hge2 := ht241_imp h211
    have ht212 : EvalMod 32 env M₀ t242 ((sz.NM : ℤ) - 2) := by
      have hcm2 : EvalMod 32 env M₀ (SymTerm.const 4294967294) (-2) := by
        unfold EvalMod; rw [evalInt_const]; rfl
      have hadd := EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega)) hcm2
      simpa [t242, sub_eq_add_neg, Width.bits] using hadd
    have ht213 : evalInt env M₀ t243 = some (if (sz.NM : ℤ) - 2 = E.mMin then 1 else 0) := by
      simpa [t243, Cmp.eval] using evalInt_setp_eq_mod (bas := .s) (w := .w32)
        ht212 (EvalMod.of_evalInt (w := 32) ht12 hm_rng.1 (by omega))
        (by omega) (by simp only [Width.bits]; omega) (by omega) (by simp only [Width.bits]; omega)
    have hnot := evalInt_pnot_ite ht213
    rw [holdsIn_ite_iff hnot] at hnot213; omega
  have ht252_of : E.mMin + 3 ≤ (sz.NM : ℤ) →
      evalInt env M₀ t252 = some ((sz.NM : ℤ) - E.mMin - 1 - ((sz.NM : ℤ) - E.mMin - 1) % 2 - 2) ∧
      evalInt env M₀ t253 = some (((sz.NM : ℤ) - E.mMin - 1) / 2 - 1) ∧
      evalInt env M₀ t254 = some (((sz.NM : ℤ) - E.mMin - 1) / 2) := by
    intro hge3
    have hnot12 : EvalMod 32 env M₀ (SymTerm.app1 (Fn1.iun IUn.not { basic := Basic.b, width := Width.w32 }) t14) (-E.mMin - 1) := by
      unfold EvalMod; rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht12]
      simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits]
    have ht221 : evalInt env M₀ t250 = some ((sz.NM : ℤ) - E.mMin - 1) := by
      have hadd := EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega)) hnot12
      unfold EvalMod at hadd; simp only [Width.bits] at hadd
      rw [t250, hadd]; congr 1
      rw [show (sz.NM : ℤ) + (-E.mMin - 1) = (sz.NM : ℤ) - E.mMin - 1 by ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht222 : evalInt env M₀ t251 = some (((sz.NM : ℤ) - E.mMin - 1) % 2) := by
      rw [t251, evalInt, SymTerm.evalVal, evalVal_of_evalInt ht221, evalVal_of_evalInt (evalInt_const env M₀ 1)]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ite_false,
        Fn2.eval, ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]
      have hmod : ((sz.NM : ℤ) - E.mMin - 1) % 2 ^ 32 = (sz.NM : ℤ) - E.mMin - 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]
      have h1 : (1 : ℤ) % 2 ^ 32 = 1 := by norm_num
      rw [h1, show ((1 : ℤ).toNat) = 1 from rfl, Nat.and_one_is_mod]
      have hcast : ((((sz.NM : ℤ) - E.mMin - 1).toNat % 2 : ℕ) : ℤ) = ((sz.NM : ℤ) - E.mMin - 1) % 2 := by omega
      rw [hcast]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht223 : evalInt env M₀ t252 = some ((sz.NM : ℤ) - E.mMin - 1 - ((sz.NM : ℤ) - E.mMin - 1) % 2 - 2) := by
      have : evalInt env M₀ t252 = some (((sz.NM : ℤ) - E.mMin - 1 - ((sz.NM : ℤ) - E.mMin - 1) % 2 + 4294967294) % 2 ^ 32) := by
        structural_eval_dag
      rw [this]; congr 1; omega
    have ht224 : evalInt env M₀ t253 = some (((sz.NM : ℤ) - E.mMin - 1) / 2 - 1) := by
      have : evalInt env M₀ t253 = some (((sz.NM : ℤ) - E.mMin - 1 - ((sz.NM : ℤ) - E.mMin - 1) % 2 - 2) / 2) := by
        structural_eval_dag
      rw [this]; congr 1; omega
    have ht225 : evalInt env M₀ t254 = some (((sz.NM : ℤ) - E.mMin - 1) / 2) := by
      have : evalInt env M₀ t254 = some ((((sz.NM : ℤ) - E.mMin - 1) / 2 - 1) + 1) := by structural_eval_dag
      rw [this]; congr 1; omega
    exact ⟨ht223, ht224, ht225⟩
  refine ⟨?_, ht244_imp, ?_⟩
  · intro h214
    have hge3 := ht244_imp h214
    obtain ⟨h223, h224, _⟩ := ht252_of hge3
    set x : ℤ := (sz.NM : ℤ) - E.mMin - 1 - ((sz.NM : ℤ) - E.mMin - 1) % 2 - 2
    have h223m : EvalMod 64 env M₀ t252 x := EvalMod.of_evalInt h223 (by omega) (by omega)
    have h224m : EvalMod 64 env M₀ t253 (x / 2) := by
      have hx2 : ((sz.NM : ℤ) - E.mMin - 1) / 2 - 1 = x / 2 := by dsimp only [x]; omega
      rw [hx2] at h224; exact EvalMod.of_evalInt h224 (by omega) (by omega)
    have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w64 }) t252 (SymTerm.const 0)) = some 1 := by
      simpa [Cmp.eval, show x ≥ 0 by omega] using evalInt_setp_s_range (c := .ge) (w := .w64) h223m
        (EvalMod.const 64 env M₀ (z := 0) (by omega) (by omega))
        (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]) (by simp [Width.bits])
    have hrem : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.rem { basic := Basic.s, width := Width.w64 }) t252 (SymTerm.const 2)) = some 0 := by
      have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.rem { basic := Basic.s, width := Width.w64 }) t252 (SymTerm.const 2)) = some (x % 2) := by
        structural_eval_dag
      rw [this]; congr 1; dsimp only [x]; omega
    have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.rem { basic := Basic.s, width := Width.w64 }) t252 (SymTerm.const 2)) (SymTerm.const 0)) = some 1 := by
      have hrm : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.rem { basic := Basic.s, width := Width.w64 }) t252 (SymTerm.const 2)) 0 := by
        unfold EvalMod; rw [hrem]; rfl
      simpa using evalInt_setp_eq_mod (bas := .s) (w := .w64) hrm
        (EvalMod.const 64 env M₀ (z := 0) (by omega) (by omega))
        (by omega) (by simp [Width.bits]) (by omega) (by simp [Width.bits])
    have hmul : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 })
        (SymTerm.const (-2)) t253) ((-2) * (x / 2)) :=
      EvalCong.mulLo (t := { basic := .s, width := .w64 })
        (EvalCong.of_evalInt (evalInt_const env M₀ (-2))) (EvalCong.of_evalMod h224m)
    have hsum : EvalMod 64 env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t252
        (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-2)) t253)) (x + (-2) * (x / 2)) :=
      EvalMod.add (t := { basic := .s, width := .w64 }) h223m hmul
    have hsum0 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t252
        (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-2)) t253)) = some 0 := by
      unfold EvalMod at hsum; rw [hsum]; congr 1; dsimp only [x]; omega
    have hc3 : evalInt env M₀ t256 = some 1 := by
      unfold t256; rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hsum0]
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval,
        ITy.read, Cmp.eval, toSigned, Width.bits, Option.map_some, ↓reduceIte]
      norm_num
    exact (holdsIn_iff_evalInt (evalInt_pbin_and_one (evalInt_pbin_and_one hc1 hc2) hc3)).mpr rfl
  · intro iter h214 ⟨n, hn, hlt⟩
    have hge3 := ht244_imp h214
    obtain ⟨_, _, h225⟩ := ht252_of hge3
    rw [h225, Option.some.injEq] at hn; subst hn
    exact ⟨by omega, by omega⟩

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

end FA_3.FlashAttnBwdSm90.«4a765dea3e».Structural
