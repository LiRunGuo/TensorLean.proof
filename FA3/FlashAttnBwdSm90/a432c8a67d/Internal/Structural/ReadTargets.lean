import FA3.FlashAttnBwdSm90.a432c8a67d.Internal.Structural.Core

/-! Read-target and causal tail-term helper lemmas for `FA-3/FlashAttnBwdSm90` (`a432c8a67d`). -/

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

theorem lse_dpsum_read_target {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (C : BwdCtx L M₀ sz) (isDpsum : Bool)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {b h i start : ℤ}
    (hb : 0 ≤ b ∧ b < sz.B) (hh : 0 ≤ h ∧ h < (sz.Hk : ℤ)) (hi : 0 ≤ i ∧ i < (sz.NM : ℤ) * 64)
    (hstart : start = (paramInt L (if isDpsum then 936 else 896) .w64 +
      (b * paramInt L (if isDpsum then 952 else 928) .w64 +
       h * paramInt L (if isDpsum then 944 else 920) .w64 + i) * 4) % 2 ^ 64) :
    ∃ view, layout.inputs[if isDpsum then 12 else 11]? = some view ∧ ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape), view.f_layout = some f_layout ∧
      ∀ j : ℕ, j < 1 → ((view.hasBuffer binding params L ∧
          ∃ p w_t, view.BufferCell params binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
            start = (p - j * w_t.bytes) % 2 ^ 64) ∨
        view.shape.InShape (bumpLast [b, h, i] j)) ∧
      ∀ e : view.shape.Index, e.toInts = bumpLast [b, h, i] j →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0 ∧ (∃ f, target = .float f) ∧
            ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s_st, i_in)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  obtain ⟨r904, hr904, hs904⟩ := Option.map_eq_some_iff.mp C.hshLSE.1
  obtain ⟨r908, hr908, hs908⟩ := Option.map_eq_some_iff.mp C.hshLSE.2.1
  obtain ⟨r912, hr912, hs912⟩ := Option.map_eq_some_iff.mp C.hshLSE.2.2
  let bufName : String := if isDpsum then "mainloop.mdPsum" else "mainloop.mLSE"
  let offBase : Nat := if isDpsum then 936 else 896
  let offH : Nat := if isDpsum then 944 else 920
  let offB : Nat := if isDpsum then 952 else 928
  cases isDpsum <;> (
    simp only [bufName, offBase, offH, offB, Bool.false_eq_true, ite_true, ite_false] at hstart ⊢
    refine ⟨_, rfl, _, rfl, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; simp only [bumpLast_zero]
    have hdims : bufferDims binding params L bufName =
        some [((sz.NM : ℤ) * 64, 1),
              ((sz.Hk : ℤ), signedBits .w64 (paramInt L offH .w64)),
              ((sz.B : ℤ), signedBits .w64 (paramInt L offB .w64))] := by
      unfold bufferDims
      have hrank : ((List.range 8).takeWhile fun k => (binding (bufName ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
        simp only [bufName, Bool.false_eq_true, ite_true, ite_false, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
          toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
          show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
          show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
          show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
          String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
      rw [hrank]
      simp only [bufName, offH, offB, Bool.false_eq_true, ite_true, ite_false, OfNat.ofNat_ne_zero, ↓reduceIte,
        List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil,
        toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
        String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
        Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
        hr904, hr908, hr912, hs904, hs908, hs912, C.hint_920, C.hint_928, C.hint_944, C.hint_952,
        Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]
    have hbase : srcVar binding params L bufName = some (.pointer (paramInt L offBase .w64) (.float .fp32)) := by
      simp only [bufName, offBase, Bool.false_eq_true, ite_true, ite_false, reduceSrcVarFast, srcVarFromOpt, params, List.find?,
        String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add,
        Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
        Spec.Lowering.load_bind_decode_pointer, Option.bind_eq_bind, Option.bind_some, C.hint_896, C.hint_936,
        Option.map_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]
    refine ⟨Or.inl ⟨by
        dsimp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer]
        simp only [bufName, Bool.false_eq_true, ite_true, ite_false] at hdims
        simp only [String.reduceAppend, reduceBindingIsSome, hdims, Option.isSome_some, Bool.and_self],
      _, .w32, Or.inl ⟨bufName, rfl, _, _, hbase, rfl, _, hdims, [i, h, b],
        List.Forall₂.cons ⟨hi.1, hi.2⟩ (List.Forall₂.cons ⟨hh.1, hh.2⟩ (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), rfl⟩,
      rfl, ?_⟩, ?_⟩
    · { rw [hstart]; simp only [Nat.cast_zero, Nat.cast_ofNat, zero_mul, sub_zero, List.zipWith, List.sum_cons, List.sum_nil,
          Width.bytes, mul_one, add_zero]
        have hmod := mod64_signed64_stride 4 (paramInt L offBase .w64) (paramInt L offH .w64) (paramInt L offB .w64) h b i
        simp only [offBase, offH, offB, Bool.false_eq_true, ite_true, ite_false] at hmod ⊢
        try (rw [show (paramInt L 896 .w64 + (i + (h * signedBits .w64 (paramInt L 920 .w64) + b * signedBits .w64 (paramInt L 928 .w64))) * 4) =
            paramInt L 896 .w64 + (h * signedBits .w64 (paramInt L 920 .w64) + b * signedBits .w64 (paramInt L 928 .w64) + i) * 4 by ring])
        try (rw [show (paramInt L 936 .w64 + (i + (h * signedBits .w64 (paramInt L 944 .w64) + b * signedBits .w64 (paramInt L 952 .w64))) * 4) =
            paramInt L 936 .w64 + (h * signedBits .w64 (paramInt L 944 .w64) + b * signedBits .w64 (paramInt L 952 .w64) + i) * 4 by ring])
        rw [hmod]; congr 1; ring }
    · { intro e he; rcases e with ⟨eb, eh, ei, ⟨⟩⟩
        simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
        rcases he with ⟨rfl, rfl, rfl⟩
        refine ⟨_, .float .fp32, .w32,
          (by
            dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, HasShape.shape,
              Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
            simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.mul_eq,
              Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
              expr_get_lit1, expr_get_lit2, String.reduceAppend,
              Spec.Lowering.eval, reduceBindingIsSome, reduceSrcVarFast, srcVarFromOpt, params, List.find?,
              String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
              Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32,
              Width.bytes, Spec.Lowering.load_bind_decode_int,
              Spec.Lowering.load_bind_decode_pointer, Spec.Lowering.intOp, Spec.Lowering.SrcValue.add,
              Spec.Lowering.SrcValue.mul, Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some,
              Option.pure_def, Option.map_some, C.hint_896, C.hint_920, C.hint_928, C.hint_936, C.hint_944, C.hint_952,
              Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false]; rfl),
          by decide, rfl,
          (by
            rw [hstart]; simp only [Nat.cast_zero, zero_mul, sub_zero]
            have hmod := mod64_signed64_stride 4 (paramInt L offBase .w64) (paramInt L offH .w64) (paramInt L offB .w64) (eh.val : ℤ) (eb.val : ℤ) (ei.val : ℤ)
            simp only [offBase, offH, offB, Bool.false_eq_true, ite_true, ite_false] at hmod ⊢
            try (rw [show (ei.val : ℤ) + (eh.val : ℤ) * signedBits .w64 (paramInt L 920 .w64) + (eb.val : ℤ) * signedBits .w64 (paramInt L 928 .w64) =
                (eh.val : ℤ) * signedBits .w64 (paramInt L 920 .w64) + (eb.val : ℤ) * signedBits .w64 (paramInt L 928 .w64) + (ei.val : ℤ) by ring])
            try (rw [show (ei.val : ℤ) + (eh.val : ℤ) * signedBits .w64 (paramInt L 944 .w64) + (eb.val : ℤ) * signedBits .w64 (paramInt L 952 .w64) =
                (eh.val : ℤ) * signedBits .w64 (paramInt L 944 .w64) + (eb.val : ℤ) * signedBits .w64 (paramInt L 952 .w64) + (ei.val : ℤ) by ring])
            rw [hmod]; congr 1; ring),
          Or.inl trivial⟩ })

theorem tma_read_target {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (C : BwdCtx L M₀ sz) (kind : Fin 4)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {m : TensorMap} {s0 s1 s2 : Nat}
    (htf : TMap4Facts L
      (match kind with | ⟨0, _⟩ => 128 | ⟨1, _⟩ => 512 | ⟨2, _⟩ => 704 | ⟨3, _⟩ => 320)
      (match kind with | ⟨0, _⟩ => sz.D | ⟨1, _⟩ => sz.D | ⟨2, _⟩ => sz.Dv | ⟨3, _⟩ => sz.Dv)
      (match kind with | ⟨0, _⟩ => sz.seqlen_q ⟨0, C.hB_pos⟩ | ⟨1, _⟩ => sz.seqlen_k ⟨0, C.hB_pos⟩
                       | ⟨2, _⟩ => sz.seqlen_k ⟨0, C.hB_pos⟩ | ⟨3, _⟩ => sz.seqlen_q ⟨0, C.hB_pos⟩)
      (match kind with | ⟨0, _⟩ => sz.Hk * sz.G | ⟨1, _⟩ => sz.Hk | ⟨2, _⟩ => sz.Hk | ⟨3, _⟩ => sz.Hk * sz.G)
      sz.B m s0 s1 s2)
    {b row h d start : ℤ}
    (hb : 0 ≤ b ∧ b < sz.B)
    (hrow : 0 ≤ row ∧ row < (match kind with | ⟨0, _⟩ => sz.seqlen_q ⟨0, C.hB_pos⟩ | ⟨1, _⟩ => sz.seqlen_k ⟨0, C.hB_pos⟩
                                             | ⟨2, _⟩ => sz.seqlen_k ⟨0, C.hB_pos⟩ | ⟨3, _⟩ => sz.seqlen_q ⟨0, C.hB_pos⟩))
    (hh : 0 ≤ h ∧ h < (match kind with | ⟨0, _⟩ => (sz.Hk : ℤ) | ⟨1, _⟩ => sz.Hk | ⟨2, _⟩ => sz.Hk | ⟨3, _⟩ => (sz.Hk : ℤ)))
    (hd : 0 ≤ d ∧ d < (match kind with | ⟨0, _⟩ => sz.D | ⟨1, _⟩ => sz.D | ⟨2, _⟩ => sz.Dv | ⟨3, _⟩ => sz.Dv))
    (hstart : start = (m.base + d * 2 + row * ((s0 : ℤ) / 2 * 2) + h * ((s1 : ℤ) / 2 * 2) + b * ((s2 : ℤ) / 2 * 2)) % 2 ^ 64) :
    ∃ view, layout.inputs[match kind with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 10]? = some view ∧
      ∃ (f_layout : Spec.Shape.Tensor Layout.Expr view.shape), view.f_layout = some f_layout ∧
      ∀ k : ℕ, k < 1 → ((view.hasBuffer binding params L ∧
          ∃ p w_t, view.BufferCell params binding L p w_t ∧ 1 * w_t.bytes = 2 ∧
            start = (p - k * w_t.bytes) % 2 ^ 64) ∨
        view.shape.InShape (bumpLast [b, row, h, d] k)) ∧
      ∀ e : view.shape.Index, e.toInts = bumpLast [b, row, h, d] k →
        ∃ p target w_t, eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) = some (.pointer p target) ∧
          target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 2 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
          (1 = 1 ∨ (p - k * w_t.bytes) % 2 = 0 ∧ (∃ f, target = .float f) ∧
            ∃ x : ExtReal 𝕜, (⌞view.shape.at (view.tensor (s_st, i_in)) e⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  have hb_fin : b.toNat < sz.B := by omega
  have hsq_b : (sz.seqlen_q ⟨b.toNat, hb_fin⟩ : ℤ) = (sz.seqlen_q ⟨0, C.hB_pos⟩ : ℤ) := by
    rw [C.hseqq_eq ⟨b.toNat, hb_fin⟩, C.hseqq_eq ⟨0, C.hB_pos⟩]
  have hsk_b : (sz.seqlen_k ⟨b.toNat, hb_fin⟩ : ℤ) = (sz.seqlen_k ⟨0, C.hB_pos⟩ : ℤ) := C.hseqk_eq ⟨b.toNat, hb_fin⟩
  fin_cases kind <;> (
    dsimp only at htf hrow hh hd ⊢
    refine ⟨_, rfl, _, rfl, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp only [bumpLast_zero]
    refine ⟨Or.inr ⟨⟨hb.1, hb.2⟩, ⟨hrow.1, by omega⟩, ⟨hh.1, by (try rw [C.hG_eq1, mul_one]); exact hh.2⟩, ⟨hd.1, hd.2⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨eb, er, eh, ed, ⟨⟩⟩
    simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
    rcases he with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨(m.base : ℤ) + ((eb.val : ℤ) * ((s2 : ℤ) / 2) + (er.val : ℤ) * ((s0 : ℤ) / 2) +
        (eh.val : ℤ) * ((s1 : ℤ) / 2) + (ed.val : ℤ)) * 2, .float .bf16, .w16,
      (by
        dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.of, HasShape.shape,
          Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
        simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.mul_eq,
          Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
          expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
          Spec.Lowering.eval, reduceBindingIsSome, reduceSrcVarFast, srcVarFromOpt, params, List.find?,
          String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
          htf.htmap, htf.hstr, List.getElem?_cons_zero, List.getElem?_cons_succ, htf.helem,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
          Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul, Spec.Lowering.SrcValue.toInt,
          Width.bytes, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16,
          Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false, Option.some.injEq, SrcValue.pointer.injEq, and_true, Int.natCast_ediv]
        try ring),
      by decide, rfl,
      (by
        rw [hstart]; simp only [Nat.cast_zero, zero_mul, sub_zero]
        exact mod64_tma4_bf16_addr m.base (ed.val : ℤ) (er.val : ℤ) (eh.val : ℤ) (eb.val : ℤ) s0 s1 s2 (by have := htf.hs0m; omega) (by have := htf.hs1m; omega) (by have := htf.hs2m; omega)),
      Or.inl trivial⟩)

theorem read_tail_terms {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat}
    (C : BwdCtx L M₀ sz) (S : LptSched L sz cuts cid)
    (boxElems : Option Nat) (boxElem : Nat) :
    let env := cutIterBoxEnv cuts L cid t none 0 boxElems boxElem
    let E := eval_lpt_core (t := t) C S none 0 boxElems boxElem
    (HoldsIn env M₀ t14 →
      evalInt env M₀ t1271 = some (((sz.NM : ℤ) - 1) * 64) ∧
      evalInt env M₀ t1273 = some (((sz.NM : ℤ) - 1) * 64)) ∧
    (HoldsIn env M₀ t1252 →
      E.mMin + 2 ≤ (sz.NM : ℤ) ∧
      ((sz.NM : ℤ) - E.mMin) % 2 = 0 ∧
      evalInt env M₀ t1257 = some (((sz.NM : ℤ) - 2) * 64) ∧
      evalInt env M₀ t1267 = some (((sz.NM : ℤ) - 1) * 64) ∧
      evalInt env M₀ t1361 = some (((sz.NM : ℤ) - 2 - E.mMin) * 64) ∧
      (∀ z : ℤ, 0 ≤ z → z < 64 → evalInt env M₀ (.var .boxElem) = some z →
        evalInt env M₀ (SymTerm.app3 Fn3.selp t1259 t1221 t1266) = some (((sz.NM : ℤ) - 2) * 64 + z) ∧
        evalInt env M₀ t1270 = some (((sz.NM : ℤ) - 1) * 64 + z))) := by
  intro env E
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hm_rng := E.hmMin_rng
  have ht5 := E.ht5; have ht12 := E.ht12; have ht43 := E.ht43; have ht44 := E.ht44
  have ht1220 : evalInt env M₀ t1220 = some (E.mMin * 64) := by structural_eval_dag
  have ht1222 : evalInt env M₀ t1222 = some ((sz.NM : ℤ) - 1) := by
    have hcm1 : EvalMod 32 env M₀ (SymTerm.const 4294967295) (-1) := by
      unfold EvalMod; rw [evalInt_const]; rfl
    have hadd := EvalMod.add (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega)) hcm1
    unfold EvalMod at hadd; simp only [Width.bits] at hadd
    rw [t1222, hadd]; congr 1
    rw [show (sz.NM : ℤ) + (-1) = (sz.NM : ℤ) - 1 by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht1223 : evalInt env M₀ t1223 = some (if E.mMin ≥ (sz.NM : ℤ) - 1 then 1 else 0) := by
    simpa [t1223, Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32)
      (EvalMod.of_evalInt (w := 32) ht12 hm_rng.1 (by omega))
      (EvalMod.of_evalInt (w := 32) ht1222 (by omega) (by omega))
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
      (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have hpart1 : HoldsIn env M₀ t14 →
      evalInt env M₀ t1271 = some (((sz.NM : ℤ) - 1) * 64) ∧
      evalInt env M₀ t1273 = some (((sz.NM : ℤ) - 1) * 64) := by
    intro h14
    have hlt := E.ht14_imp h14
    have hsel210 : evalInt env M₀ (SymTerm.app3 Fn3.selp t1223 t12 t1222) = some ((sz.NM : ℤ) - 1) := by
      by_cases hge : E.mMin ≥ (sz.NM : ℤ) - 1
      · rw [if_pos hge] at ht1223
        rw [evalInt_selp_true ht1223 ht12]; congr 1; omega
      · rw [if_neg hge] at ht1223
        exact evalInt_selp_false ht1223 ht1222
    have ht1271 : evalInt env M₀ t1271 = some (((sz.NM : ℤ) - 1) * 64) := by structural_eval_dag
    have hge42 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 }) t43 t1222) =
        some (if E.mMin ≥ (sz.NM : ℤ) - 1 then 1 else 0) := by
      simpa [Cmp.eval] using evalInt_setp_s_range (c := .ge) (w := .w32)
        (EvalMod.of_evalInt (w := 32) ht43 hm_rng.1 (by omega))
        (EvalMod.of_evalInt (w := 32) ht1222 (by omega) (by omega))
        (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
        (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hsel42 : evalInt env M₀ (SymTerm.app3 Fn3.selp
        (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 }) t43 t1222) t43 t1222) =
        some ((sz.NM : ℤ) - 1) := by
      by_cases hge : E.mMin ≥ (sz.NM : ℤ) - 1
      · rw [if_pos hge] at hge42
        rw [evalInt_selp_true hge42 ht43]; congr 1; omega
      · rw [if_neg hge] at hge42
        exact evalInt_selp_false hge42 ht1222
    have ht1273 : evalInt env M₀ t1273 = some (((sz.NM : ℤ) - 1) * 64) := by structural_eval_dag
    exact ⟨ht1271, ht1273⟩
  refine ⟨hpart1, ?_⟩
  intro h239
  obtain ⟨h211, hnot_eq0⟩ := holdsIn_pbin_and_elim h239
  obtain ⟨h14, hnot210⟩ := holdsIn_pbin_and_elim h211
  have hlt := E.ht14_imp h14
  have hge2 : E.mMin + 2 ≤ (sz.NM : ℤ) := by
    have hv := evalInt_pnot_ite ht1223
    rw [holdsIn_ite_iff hv] at hnot210; omega
  have hnot12 : EvalMod 32 env M₀ (SymTerm.app1 (Fn1.iun IUn.not { basic := Basic.b, width := Width.w32 }) t12) (-E.mMin - 1) := by
    unfold EvalMod; rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht12]
    simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits]
  have ht1234 : evalInt env M₀ t1234 = some ((sz.NM : ℤ) - E.mMin - 1) := by
    have hadd := EvalMod.add (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega)) hnot12
    unfold EvalMod at hadd; simp only [Width.bits] at hadd
    rw [t1234, hadd]; congr 1
    rw [show (sz.NM : ℤ) + (-E.mMin - 1) = (sz.NM : ℤ) - E.mMin - 1 by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht1235 : evalInt env M₀ t1235 = some (((sz.NM : ℤ) - E.mMin - 1) % 2) := by
    rw [t1235, evalInt, SymTerm.evalVal, evalVal_of_evalInt ht1234, evalVal_of_evalInt (evalInt_const env M₀ 1)]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ite_false,
      Fn2.eval, ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]
    have hmod : ((sz.NM : ℤ) - E.mMin - 1) % 2 ^ 32 = (sz.NM : ℤ) - E.mMin - 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have h1 : (1 : ℤ) % 2 ^ 32 = 1 := by norm_num
    rw [h1, show ((1 : ℤ).toNat) = 1 from rfl, Nat.and_one_is_mod]
    have hcast : ((((sz.NM : ℤ) - E.mMin - 1).toNat % 2 : ℕ) : ℤ) = ((sz.NM : ℤ) - E.mMin - 1) % 2 := by omega
    rw [hcast]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have heven : ((sz.NM : ℤ) - E.mMin) % 2 = 0 := by
    have heq0 : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t1235 (SymTerm.const 0)) =
        some (if ((sz.NM : ℤ) - E.mMin - 1) % 2 = 0 then 1 else 0) := by
      simpa [Cmp.eval] using evalInt_setp_eq_mod (bas := .s) (w := .w32)
        (EvalMod.of_evalInt (w := 32) ht1235 (by omega) (by omega))
        (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega))
        (by omega) (by simp only [Width.bits]; omega) (by omega) (by simp only [Width.bits]; omega)
    have hv := evalInt_pnot_ite heq0
    rw [holdsIn_ite_iff hv] at hnot_eq0; omega
  have ht1225 : evalInt env M₀ t1225 = some ((sz.NM : ℤ) - 2) := by
    have hcm2 : EvalMod 32 env M₀ (SymTerm.const 4294967294) (-2) := by
      unfold EvalMod; rw [evalInt_const]; rfl
    have hadd := EvalMod.add (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega)) hcm2
    unfold EvalMod at hadd; simp only [Width.bits] at hadd
    rw [t1225, hadd]; congr 1
    rw [show (sz.NM : ℤ) + (-2) = (sz.NM : ℤ) - 2 by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht1226 : evalInt env M₀ t1226 = some (if (sz.NM : ℤ) - 2 = E.mMin then 1 else 0) := by
    simpa [t1226, Cmp.eval] using evalInt_setp_eq_mod (bas := .s) (w := .w32)
      (EvalMod.of_evalInt (w := 32) ht1225 (by omega) (by omega))
      (EvalMod.of_evalInt (w := 32) ht12 hm_rng.1 (by omega))
      (by omega) (by simp [Width.bits]; omega) (by omega) (by simp [Width.bits]; omega)
  have ht1259 : evalInt env M₀ t1259 = some (if (sz.NM : ℤ) - 2 = E.mMin then 1 else 0) := by
    simpa [t1259, Cmp.eval] using evalInt_setp_eq_mod (bas := .s) (w := .w32)
      (EvalMod.of_evalInt (w := 32) ht1225 (by omega) (by omega))
      (EvalMod.of_evalInt (w := 32) ht43 hm_rng.1 (by omega))
      (by omega) (by simp [Width.bits]; omega) (by omega) (by simp [Width.bits]; omega)
  have hsel244 : evalInt env M₀ (SymTerm.app3 Fn3.selp t1226 t12 t1256) = some ((sz.NM : ℤ) - 2) := by
    by_cases heq2 : (sz.NM : ℤ) - 2 = E.mMin
    · rw [if_pos heq2] at ht1226
      rw [evalInt_selp_true ht1226 ht12]; congr 1; omega
    · rw [if_neg heq2] at ht1226
      have hge4 : E.mMin + 4 ≤ (sz.NM : ℤ) := by omega
      have ht1236 : evalInt env M₀ t1236 = some ((sz.NM : ℤ) - E.mMin - 4) := by
        have : evalInt env M₀ t1236 = some ((((sz.NM : ℤ) - E.mMin - 1) - ((sz.NM : ℤ) - E.mMin - 1) % 2 + 4294967294) % 2 ^ 32) := by
          structural_eval_dag
        rw [this]; congr 1; omega
      have ht1237 : evalInt env M₀ t1237 = some (((sz.NM : ℤ) - E.mMin) / 2 - 2) := by
        have : evalInt env M₀ t1237 = some (((sz.NM : ℤ) - E.mMin - 4) / 2) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht1238 : evalInt env M₀ t1238 = some (((sz.NM : ℤ) - E.mMin) / 2 - 1) := by
        have : evalInt env M₀ t1238 = some ((((sz.NM : ℤ) - E.mMin) / 2 - 2) + 1) := by structural_eval_dag
        rw [this]; congr 1; omega
      have ht1254 : evalInt env M₀ t1254 = some (((sz.NM : ℤ) - E.mMin) / 2 - 2) := by
        have : evalInt env M₀ t1254 = some (((((sz.NM : ℤ) - E.mMin) / 2 - 1) - 1) % 2 ^ 64) := by structural_eval_dag
        rw [this]; congr 1; omega
      have hge1_ev : evalInt env M₀ (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.u, width := Width.w64 }) t1254 (SymTerm.const 1)) =
          some (if 1 ≤ ((sz.NM : ℤ) - E.mMin) / 2 - 2 then 1 else 0) := by
        rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht1254, evalVal_of_evalInt (evalInt_const env M₀ 1)]
        simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
          Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
      have ht1256 : evalInt env M₀ t1256 = some ((sz.NM : ℤ) - 2) := by
        by_cases h1 : 1 ≤ ((sz.NM : ℤ) - E.mMin) / 2 - 2
        · rw [if_pos h1] at hge1_ev
          have ht1255 : evalInt env M₀ t1255 = some ((sz.NM : ℤ) - 6) := by
            have hsub1 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.u, width := Width.w64 }) t1254 (SymTerm.const 1)) =
                some (((sz.NM : ℤ) - E.mMin) / 2 - 3) := by
              have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.u, width := Width.w64 }) t1254 (SymTerm.const 1)) =
                  some (((((sz.NM : ℤ) - E.mMin) / 2 - 2) - 1) % 2 ^ 64) := by structural_eval_dag
              rw [this]; congr 1; omega
            have : evalInt env M₀ t1255 = some ((E.mMin + ((((sz.NM : ℤ) - E.mMin) / 2 - 3) * 2)) % 2 ^ 32) := by
              structural_eval_dag
            rw [this]; congr 1; omega
          have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t1255 (SymTerm.const 2)) =
              some ((sz.NM : ℤ) - 4) := by
            have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t1255 (SymTerm.const 2)) =
                some ((((sz.NM : ℤ) - 6) + 2) % 2 ^ 32) := by structural_eval_dag
            rw [this]; congr 1; omega
          have hsel' := evalInt_selp_true (b := t12) hge1_ev hbr
          have : evalInt env M₀ t1256 = some ((((sz.NM : ℤ) - 4) + 2) % 2 ^ 32) := by
            rw [t1256]; exact EvalMod.add (t := { basic := .s, width := .w32 })
              (EvalMod.of_evalInt (w := 32) hsel' (by omega) (by omega))
              (EvalMod.const 32 env M₀ (z := 2) (by omega) (by omega))
          rw [this]; congr 1; omega
        · rw [if_neg h1] at hge1_ev
          have hsel' := evalInt_selp_false (a := SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t1255 (SymTerm.const 2)) hge1_ev ht12
          have : evalInt env M₀ t1256 = some ((E.mMin + 2) % 2 ^ 32) := by
            rw [t1256]; exact EvalMod.add (t := { basic := .s, width := .w32 })
              (EvalMod.of_evalInt (w := 32) hsel' hm_rng.1 (by omega))
              (EvalMod.const 32 env M₀ (z := 2) (by omega) (by omega))
          rw [this]; congr 1; omega
      exact evalInt_selp_false ht1226 ht1256
  have ht1257 : evalInt env M₀ t1257 = some (((sz.NM : ℤ) - 2) * 64) := by structural_eval_dag
  have ht1267 : evalInt env M₀ t1267 = some (((sz.NM : ℤ) - 1) * 64) := by
    have hadd := EvalMod.add (t := { basic := .s, width := .w32 })
      (EvalMod.of_evalInt (w := 32) ht1257 (by omega) (by omega))
      (EvalMod.const 32 env M₀ (z := 64) (by omega) (by omega))
    unfold EvalMod at hadd; simp only [Width.bits] at hadd
    rw [t1267, hadd]; congr 1
    rw [show ((sz.NM : ℤ) - 2) * 64 + 64 = ((sz.NM : ℤ) - 1) * 64 by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hge4_t251 : E.mMin + 4 ≤ (sz.NM : ℤ) → evalInt env M₀ t1264 = some (((sz.NM : ℤ) - E.mMin) / 2 - 2) := by
    intro hge4
    have hnot42 : EvalMod 32 env M₀ (SymTerm.app1 (Fn1.iun IUn.not { basic := Basic.b, width := Width.w32 }) t43) (-E.mMin - 1) := by
      unfold EvalMod; rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht43]
      simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits]
    have ht1260 : evalInt env M₀ t1260 = some ((sz.NM : ℤ) - E.mMin - 1) := by
      have hadd := EvalMod.add (t := { basic := .s, width := .w32 })
        (EvalMod.of_evalInt (w := 32) ht5 (by omega) (by omega)) hnot42
      unfold EvalMod at hadd; simp only [Width.bits] at hadd
      rw [t1260, hadd]; congr 1
      rw [show (sz.NM : ℤ) + (-E.mMin - 1) = (sz.NM : ℤ) - E.mMin - 1 by ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have h247_and : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) t1260 (SymTerm.const 1)) =
        some (((sz.NM : ℤ) - E.mMin - 1) % 2) := by
      rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt ht1260, evalVal_of_evalInt (evalInt_const env M₀ 1)]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ite_false,
        Fn2.eval, ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]
      have hmod : ((sz.NM : ℤ) - E.mMin - 1) % 2 ^ 32 = (sz.NM : ℤ) - E.mMin - 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]
      have h1 : (1 : ℤ) % 2 ^ 32 = 1 := by norm_num
      rw [h1, show ((1 : ℤ).toNat) = 1 from rfl, Nat.and_one_is_mod]
      have hcast : ((((sz.NM : ℤ) - E.mMin - 1).toNat % 2 : ℕ) : ℤ) = ((sz.NM : ℤ) - E.mMin - 1) % 2 := by omega
      rw [hcast]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht1261 : evalInt env M₀ t1261 = some ((sz.NM : ℤ) - E.mMin - 4) := by
      have : evalInt env M₀ t1261 = some ((((sz.NM : ℤ) - E.mMin - 1) - ((sz.NM : ℤ) - E.mMin - 1) % 2 + 4294967294) % 2 ^ 32) := by
        structural_eval_dag
      rw [this]; congr 1; omega
    have ht1262 : evalInt env M₀ t1262 = some (((sz.NM : ℤ) - E.mMin) / 2 - 2) := by
      have : evalInt env M₀ t1262 = some (((sz.NM : ℤ) - E.mMin - 4) / 2) := by structural_eval_dag
      rw [this]; congr 1; omega
    have h250_lhs : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t1262 (SymTerm.const 1)) (SymTerm.const 1)) =
        some (((sz.NM : ℤ) - E.mMin) / 2 - 2) := by
      have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t1262 (SymTerm.const 1)) (SymTerm.const 1)) =
          some (((((sz.NM : ℤ) - E.mMin) / 2 - 2 + 1) - 1) % 2 ^ 64) := by structural_eval_dag
      rw [this]; congr 1; omega
    have ht1263 : evalInt env M₀ t1263 = some (if 1 ≤ ((sz.NM : ℤ) - E.mMin) / 2 - 2 then 1 else 0) := by
      rw [t1263, evalInt, SymTerm.evalVal, evalVal_of_evalInt h250_lhs, evalVal_of_evalInt (evalInt_const env M₀ 1)]
      simp only [Option.bind_eq_bind, Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits,
        Cmp.eval, decide_eq_true_eq, reduceCtorEq, ite_false, Option.map_some, Option.some.injEq]
    by_cases h1 : 1 ≤ ((sz.NM : ℤ) - E.mMin) / 2 - 2
    · rw [if_pos h1] at ht1263; exact evalInt_selp_true ht1263 ht1262
    · rw [if_neg h1] at ht1263
      rw [t1264, evalInt_selp_false ht1263 (evalInt_const env M₀ 0)]; congr 1; omega
  have ht1361 : evalInt env M₀ t1361 = some (((sz.NM : ℤ) - 2 - E.mMin) * 64) := by
    have hsel365 : evalInt env M₀ (SymTerm.app3 Fn3.selp t1259 (SymTerm.const 0)
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) t1264)) =
        some (((sz.NM : ℤ) - 2 - E.mMin) / 2) := by
      by_cases heq2 : (sz.NM : ℤ) - 2 = E.mMin
      · rw [if_pos heq2] at ht1259
        rw [evalInt_selp_true ht1259 (evalInt_const env M₀ 0)]; congr 1; omega
      · rw [if_neg heq2] at ht1259
        have h251 := hge4_t251 (by omega)
        have hadd : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) t1264) =
            some (((sz.NM : ℤ) - 2 - E.mMin) / 2) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) t1264) =
              some (1 + (((sz.NM : ℤ) - E.mMin) / 2 - 2)) := by structural_eval_dag
          rw [this]; congr 1; omega
        exact evalInt_selp_false ht1259 hadd
    have : evalInt env M₀ t1361 = some ((((sz.NM : ℤ) - 2 - E.mMin) / 2) * 128) := by
      rw [t1361]
      have hmul := EvalCong.mulLo (t := { basic := .s, width := .w64 })
        (EvalCong.of_evalMod (EvalMod.of_evalInt (w := 64) hsel365 (by omega) (by omega)))
        (EvalCong.of_evalMod (EvalMod.const 64 env M₀ (z := 128) (by omega) (by omega)))
      unfold EvalMod at hmul; simp only [Width.bits] at hmul
      rw [hmul]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [this]; congr 1; omega
  refine ⟨hge2, heven, ht1257, ht1267, ht1361, ?_⟩
  intro z hz0 hz64 hbox_ev
  have ht1221 : evalInt env M₀ t1221 = some (E.mMin * 64 + z) := by structural_eval_dag
  refine ⟨?_, ?_⟩
  · by_cases heq2 : (sz.NM : ℤ) - 2 = E.mMin
    · rw [if_pos heq2] at ht1259
      rw [evalInt_selp_true ht1259 ht1221]; congr 1; omega
    · rw [if_neg heq2] at ht1259
      have h251 := hge4_t251 (by omega)
      have ht1265 : evalInt env M₀ t1265 = some ((((sz.NM : ℤ) - E.mMin) / 2 - 2) * 128) := by structural_eval_dag
      have ht1266 : evalInt env M₀ t1266 = some (((sz.NM : ℤ) - 2) * 64 + z) := by
        have : evalInt env M₀ t1266 = some (128 + E.mMin * 64 + ((((sz.NM : ℤ) - E.mMin) / 2 - 2) * 128) + z) := by
          structural_eval_dag
        rw [this]; congr 1; omega
      exact evalInt_selp_false ht1259 ht1266
  · by_cases heq2 : (sz.NM : ℤ) - 2 = E.mMin
    · rw [if_pos heq2] at ht1259
      have hbr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) t1220)
          (.var .boxElem)) = some (((sz.NM : ℤ) - 1) * 64 + z) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) t1220)
            (.var .boxElem)) = some (64 + E.mMin * 64 + z) := by structural_eval_dag
        rw [this]; congr 1; omega
      exact evalInt_selp_true ht1259 hbr
    · rw [if_neg heq2] at ht1259
      have h251 := hge4_t251 (by omega)
      have ht1265 : evalInt env M₀ t1265 = some ((((sz.NM : ℤ) - E.mMin) / 2 - 2) * 128) := by structural_eval_dag
      have ht1269 : evalInt env M₀ t1269 = some (((sz.NM : ℤ) - 1) * 64 + z) := by
        have : evalInt env M₀ t1269 = some (192 + E.mMin * 64 + ((((sz.NM : ℤ) - E.mMin) / 2 - 2) * 128) + z) := by
          structural_eval_dag
        rw [this]; congr 1; omega
      exact evalInt_selp_false ht1259 ht1269

end StructuralProofs

end FA_3.FlashAttnBwdSm90.a432c8a67d.Structural
