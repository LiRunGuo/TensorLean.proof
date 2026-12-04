import FA3.FlashAttnBwdSm90.sm90_56970d1c5e.Internal.Structural.Core

/-! Read-target and tail-term helper lemmas for `FA-3/FlashAttnBwdSm90` (`56970d1c5e`). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb0EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«56970d1c5e».Structural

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
    (hb : 0 ≤ b ∧ b < sz.B) (hh : 0 ≤ h ∧ h < ((sz.Hk * sz.G : ℕ) : ℤ)) (hi : 0 ≤ i ∧ i < (sz.NM : ℤ) * 80)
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
        some [((sz.NM : ℤ) * 80, 1),
              (((sz.Hk * sz.G : ℕ) : ℤ), signedBits .w64 (paramInt L offH .w64)),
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
    (hh : 0 ≤ h ∧ h < (match kind with | ⟨0, _⟩ => ((sz.Hk * sz.G : ℕ) : ℤ) | ⟨1, _⟩ => sz.Hk | ⟨2, _⟩ => sz.Hk | ⟨3, _⟩ => ((sz.Hk * sz.G : ℕ) : ℤ)))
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
    refine ⟨Or.inr ⟨⟨hb.1, hb.2⟩, ⟨hrow.1, by omega⟩, ⟨hh.1, by omega⟩, ⟨hd.1, hd.2⟩, trivial⟩, ?_⟩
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

theorem read_tail_terms {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz) {env : Var → Option (Val 𝕜)}
    (hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32)) :
    evalInt env M₀ t39 = some (sz.NM : ℤ) ∧
    (81 ≤ paramInt L 0 .w32 →
      evalInt env M₀ t178 = some (((sz.NM : ℤ) - 1) % 2) ∧
      evalInt env M₀ t200 = some (if paramInt L 0 .w32 < 161 then 0 else ((sz.NM : ℤ) - 1) / 2) ∧
      evalInt env M₀ t198 = some (if paramInt L 0 .w32 < 161 then 0 else (((sz.NM : ℤ) - 1) / 2) * 160)) ∧
    evalInt env M₀ t206 = some (((sz.NM : ℤ) - 1) * 80) ∧
    evalInt env M₀ t326 = some (((sz.NM : ℤ) - 1) * 80) ∧
    (∀ z : ℤ, 0 ≤ z → z < 80 → evalInt env M₀ (.var .boxElem) = some z →
      evalInt env M₀ t211 = some (((sz.NM : ℤ) - 1) * 80 + z)) := by
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have ht35 : evalInt env M₀ t39 = some (sz.NM : ℤ) := by
    have : evalInt env M₀ t39 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht193 : evalInt env M₀ t177 = some (max ((sz.NM : ℤ) - 1) 1) := by
    have ht35m : EvalMod 32 env M₀ t39 (sz.NM : ℤ) := by
      unfold EvalMod; rw [ht35]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    have hcm1 : EvalMod 32 env M₀ (SymTerm.const 4294967295) (-1) := by
      unfold EvalMod; rw [evalInt_const]; rfl
    have hsub : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t39) (SymTerm.const 4294967295)) ((sz.NM : ℤ) + (-1)) :=
      EvalMod.add (t := { basic := .s, width := .w32 }) ht35m hcm1
    have hmax := evalInt_max_s32 hsub (EvalMod.const 32 env M₀ (z := 1) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
    unfold EvalMod at hmax
    have hmax' : evalInt env M₀ t177 = some ((max ((sz.NM : ℤ) + -1) 1) % 2 ^ 32) := hmax
    rw [hmax']; congr 1; rw [show max ((sz.NM : ℤ) + -1) 1 = max ((sz.NM : ℤ) - 1) 1 by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht194_all : evalInt env M₀ t178 = some ((max ((sz.NM : ℤ) - 1) 1) % 2) := by
    structural_eval_dag
  have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
    unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
    simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
  have ht187 : evalInt env M₀ t171 = some (if paramInt L 0 .w32 < 161 then 1 else 0) := by
    simpa [t171, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 161) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
  have ht194m : EvalMod 32 env M₀ t178 ((max ((sz.NM : ℤ) - 1) 1) % 2) := by
    unfold EvalMod; rw [ht194_all]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  have ht211 : evalInt env M₀ t195 = some (if (max ((sz.NM : ℤ) - 1) 1) % 2 = 0 then 1 else 0) :=
    evalInt_setp_eq_mod ht194m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
  have ht195_of : 161 ≤ paramInt L 0 .w32 → evalInt env M₀ t179 = some ((sz.NM : ℤ) - 1 - ((sz.NM : ℤ) - 1) % 2 - 2) := by
    intro h161
    have : evalInt env M₀ t179 = some (((max ((sz.NM : ℤ) - 1) 1) - (max ((sz.NM : ℤ) - 1) 1) % 2 + 4294967294) % 2 ^ 32) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht196_of : 161 ≤ paramInt L 0 .w32 → evalInt env M₀ t180 = some (((sz.NM : ℤ) - 1 - ((sz.NM : ℤ) - 1) % 2 - 2) / 2) := by
    intro h161
    have h195 := ht195_of h161
    have : evalInt env M₀ t180 = some (((sz.NM : ℤ) - 1 - ((sz.NM : ℤ) - 1) % 2 - 2) / 2) := by structural_eval_dag
    exact this
  have ht197_of : 161 ≤ paramInt L 0 .w32 → evalInt env M₀ t181 = some (((sz.NM : ℤ) - 1) / 2) := by
    intro h161; have h196 := ht196_of h161
    have : evalInt env M₀ t181 = some (((sz.NM : ℤ) - 1 - ((sz.NM : ℤ) - 1) % 2 - 2) / 2 + 1) := by structural_eval_dag
    rw [this]; congr 1; omega
  have ht216_all : evalInt env M₀ t200 = some (if paramInt L 0 .w32 < 161 then 0 else ((sz.NM : ℤ) - 1) / 2) := by
    by_cases h161 : paramInt L 0 .w32 < 161
    · rw [if_pos h161] at ht187 ⊢; exact evalInt_selp_true ht187 (evalInt_const env M₀ 0)
    · rw [if_neg h161] at ht187 ⊢
      have h196 := ht196_of (by omega)
      have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t180)) = some (((sz.NM : ℤ) - 1) / 2) := by
        have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t180)) =
            some (1 + ((sz.NM : ℤ) - 1 - ((sz.NM : ℤ) - 1) % 2 - 2) / 2) := by structural_eval_dag
        rw [this]; congr 1; omega
      exact evalInt_selp_false ht187 hfb
  have ht214_all : evalInt env M₀ t198 = some (if paramInt L 0 .w32 < 161 then 0 else (((sz.NM : ℤ) - 1) / 2) * 160) := by
    have hsel : evalInt env M₀ (SymTerm.app3 (Fn3.selp) (t171) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t181) (SymTerm.const 2))) =
        some (if paramInt L 0 .w32 < 161 then 0 else (((sz.NM : ℤ) - 1) / 2) * 2) := by
      by_cases h161 : paramInt L 0 .w32 < 161
      · rw [if_pos h161] at ht187 ⊢; exact evalInt_selp_true ht187 (evalInt_const env M₀ 0)
      · rw [if_neg h161] at ht187 ⊢
        have h197 := ht197_of (by omega)
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t181) (SymTerm.const 2)) = some ((((sz.NM : ℤ) - 1) / 2) * 2) := by
          structural_eval_dag
        exact evalInt_selp_false ht187 hfb
    have : evalInt env M₀ t198 = some ((if paramInt L 0 .w32 < 161 then 0 else (((sz.NM : ℤ) - 1) / 2) * 2) * 80) := by
      structural_eval_dag
    rw [this]; congr 1; split_ifs <;> omega
  have ht222 : evalInt env M₀ t206 = some (((sz.NM : ℤ) - 1) * 80) := by
    by_cases h81 : paramInt L 0 .w32 < 81
    · rw [if_pos h81] at ht2
      rw [show ((sz.NM : ℤ) - 1) * 80 = 0 by omega]
      exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
    · rw [if_neg h81] at ht2
      have hinner : evalInt env M₀ (SymTerm.app3 (Fn3.selp) (t195) (SymTerm.app3 (Fn3.selp) (t171) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t205) (SymTerm.const 160))) (t202)) =
          some (((sz.NM : ℤ) - 1) * 80) := by
        by_cases hpar : (max ((sz.NM : ℤ) - 1) 1) % 2 = 0
        · rw [if_pos hpar] at ht211
          have hbranch : evalInt env M₀ (SymTerm.app3 (Fn3.selp) (t171) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t205) (SymTerm.const 160))) =
              some (((sz.NM : ℤ) - 1) * 80) := by
            by_cases h161 : paramInt L 0 .w32 < 161
            · omega
            · rw [if_neg h161] at ht187
              have h197 := ht197_of (by omega)
              have hNM3 : 3 ≤ (sz.NM : ℤ) := by omega
              have hsub197 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (t181) (SymTerm.const 1)) =
                  some (((sz.NM : ℤ) - 1) / 2 - 1) := by
                have h197m : EvalMod 64 env M₀ t181 (((sz.NM : ℤ) - 1) / 2) := by
                  unfold EvalMod; rw [h197]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
                have hs := EvalMod.sub (t := { basic := .b, width := .w64 }) h197m (EvalMod.const 64 env M₀ (z := 1) (by omega) (by omega))
                unfold EvalMod at hs; simp only [Width.bits] at hs; rw [hs]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
              have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t205) (SymTerm.const 160)) = some (((sz.NM : ℤ) - 1) * 80) := by
                have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t205) (SymTerm.const 160)) =
                    some (((((sz.NM : ℤ) - 1) / 2 - 1) * 2) * 80 + 160) := by structural_eval_dag
                rw [this]; congr 1; omega
              exact evalInt_selp_false ht187 hfb
          exact evalInt_selp_true ht211 hbranch
        · rw [if_neg hpar] at ht211
          have h218 : evalInt env M₀ t202 = some (((sz.NM : ℤ) - 1) * 80) := by
            have : evalInt env M₀ t202 = some ((if paramInt L 0 .w32 < 161 then 0 else (((sz.NM : ℤ) - 1) / 2) * 160) + 80) := by structural_eval_dag
            rw [this]; congr 1; split_ifs <;> omega
          exact evalInt_selp_false ht211 h218
      exact evalInt_selp_false ht2 hinner
  have ht326 : evalInt env M₀ t326 = some (((sz.NM : ℤ) - 1) * 80) := by
    have hsel_par : evalInt env M₀ (SymTerm.app3 (Fn3.selp) (t195) (SymTerm.const 0) (SymTerm.const 1)) =
        some (if (max ((sz.NM : ℤ) - 1) 1) % 2 = 0 then 0 else 1) := by
      by_cases hpar : (max ((sz.NM : ℤ) - 1) 1) % 2 = 0
      · rw [if_pos hpar] at ht211 ⊢; exact evalInt_selp_true ht211 (evalInt_const env M₀ 0)
      · rw [if_neg hpar] at ht211 ⊢; exact evalInt_selp_false ht211 (evalInt_const env M₀ 1)
    have hsel_81 : evalInt env M₀ (SymTerm.app3 (Fn3.selp) (t2) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t209) (SymTerm.app3 (Fn3.selp) (t195) (SymTerm.const 0) (SymTerm.const 1)))) =
        some ((sz.NM : ℤ) - 1) := by
      by_cases h81 : paramInt L 0 .w32 < 81
      · rw [if_pos h81] at ht2
        rw [show (sz.NM : ℤ) - 1 = 0 by omega]; exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
      · rw [if_neg h81] at ht2
        have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t209) (SymTerm.app3 (Fn3.selp) (t195) (SymTerm.const 0) (SymTerm.const 1))) =
            some ((sz.NM : ℤ) - 1) := by
          have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t209) (SymTerm.app3 (Fn3.selp) (t195) (SymTerm.const 0) (SymTerm.const 1))) =
              some ((if paramInt L 0 .w32 < 161 then 0 else ((sz.NM : ℤ) - 1) / 2) * 2 + (if (max ((sz.NM : ℤ) - 1) 1) % 2 = 0 then 0 else 1)) := by structural_eval_dag
          rw [this]; congr 1; split_ifs <;> omega
        exact evalInt_selp_false ht2 hfb
    have : evalInt env M₀ t326 = some (((sz.NM : ℤ) - 1) * 80) := by structural_eval_dag
    exact this
  refine ⟨ht35, ?_, ht222, ht326, ?_⟩
  · intro h81
    refine ⟨?_, ht216_all, ht214_all⟩
    rw [ht194_all]; congr 1; omega
  · intro z hz0 hzl hbox_ev
    have ht194m64 : EvalMod 64 env M₀ t178 ((max ((sz.NM : ℤ) - 1) 1) % 2) := by
      unfold EvalMod; rw [ht194_all]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    have hcond : evalInt env M₀ (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t178) (SymTerm.const 0)) =
        some (if (max ((sz.NM : ℤ) - 1) 1) % 2 = 0 then 1 else 0) :=
      evalInt_setp_eq_mod ht194m64 (EvalMod.const 64 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
    by_cases hpar : (max ((sz.NM : ℤ) - 1) 1) % 2 = 0
    · rw [if_pos hpar] at hcond
      have hsel0 : evalInt env M₀ (SymTerm.app3 (Fn3.selp) (t2) (SymTerm.const 0) (t200)) =
          some (if paramInt L 0 .w32 < 81 then 0 else if paramInt L 0 .w32 < 161 then 0 else ((sz.NM : ℤ) - 1) / 2) := by
        by_cases h81 : paramInt L 0 .w32 < 81
        · rw [if_pos h81] at ht2 ⊢; exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
        · rw [if_neg h81] at ht2 ⊢; exact evalInt_selp_false ht2 ht216_all
      have h224 : evalInt env M₀ t208 = some (((sz.NM : ℤ) - 1) * 80 + z) := by
        have : evalInt env M₀ t208 = some ((if paramInt L 0 .w32 < 81 then 0 else if paramInt L 0 .w32 < 161 then 0 else ((sz.NM : ℤ) - 1) / 2) * 160 + z) := by
          structural_eval_dag
        rw [this]; congr 1; split_ifs <;> omega
      exact evalInt_selp_true hcond h224
    · rw [if_neg hpar] at hcond
      have hsel1 : evalInt env M₀ (SymTerm.app3 (Fn3.selp) (t2) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t209))) =
          some ((sz.NM : ℤ) - 1) := by
        by_cases h81 : paramInt L 0 .w32 < 81
        · rw [if_pos h81] at ht2; rw [show (sz.NM : ℤ) - 1 = 0 by omega]; exact evalInt_selp_true ht2 (evalInt_const env M₀ 0)
        · rw [if_neg h81] at ht2
          have hfb : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t209)) = some ((sz.NM : ℤ) - 1) := by
            have : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t209)) =
                some (1 + (if paramInt L 0 .w32 < 161 then 0 else ((sz.NM : ℤ) - 1) / 2) * 2) := by structural_eval_dag
            rw [this]; congr 1; split_ifs <;> omega
          exact evalInt_selp_false ht2 hfb
      have h226z : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t210) (SymTerm.var (Var.boxElem))) =
          some (((sz.NM : ℤ) - 1) * 80 + z) := by structural_eval_dag
      exact evalInt_selp_false hcond h226z

theorem tail_read_t212_guards {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {env : Var → Option (Val 𝕜)}
    (C : BwdCtx L M₀ sz)
    (hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32))
    (h212 : HoldsIn env M₀ t196) :
    81 ≤ paramInt L 0 .w32 ∧ ((sz.NM : ℤ) - 1) % 2 = 1 := by
  have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
  have hp0m : EvalMod 32 env M₀ (.var (.param 0 .w32)) (paramInt L 0 .w32) := by
    unfold EvalMod; rw [hp0]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  have h186 : HoldsIn env M₀ t170 := (holdsIn_pbin_and_elim h212).1
  have ht3 : HoldsIn env M₀ t3 := (holdsIn_pbin_and_elim h186).2
  have ht2 : evalInt env M₀ t2 = some (if paramInt L 0 .w32 < 81 then 1 else 0) := by
    simpa [t2, Cmp.eval] using evalInt_setp_s_range (c := .lt) (w := .w32) hp0m (EvalMod.const 32 env M₀ (z := 81) (by omega) (by omega)) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
  have hv := evalInt_pnot_ite ht2
  dsimp only [t3] at ht3
  have h81 : 81 ≤ paramInt L 0 .w32 := by rw [holdsIn_ite_iff hv] at ht3; omega
  obtain ⟨_, h81_all, _, _, _⟩ := read_tail_terms C hp0
  obtain ⟨ht194, _, _⟩ := h81_all h81
  have hnp211 : HoldsIn env M₀ (SymTerm.app1 (Fn1.pnot) t195) := (holdsIn_pbin_and_elim h212).2
  have h194m : EvalMod 32 env M₀ t178 (((sz.NM : ℤ) - 1) % 2) := by
    unfold EvalMod; rw [ht194]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  have h211 : evalInt env M₀ t195 = some (if ((sz.NM : ℤ) - 1) % 2 = 0 then 1 else 0) :=
    evalInt_setp_eq_mod h194m (EvalMod.const 32 env M₀ (z := 0) (by omega) (by omega)) (by omega) (by simp [Width.bits]; try omega) (by omega) (by simp [Width.bits]; try omega)
  have hv2 := evalInt_pnot_ite h211
  have hodd : ((sz.NM : ℤ) - 1) % 2 = 1 := by rw [holdsIn_ite_iff hv2] at hnp211; omega
  exact ⟨h81, hodd⟩




theorem eval_main_head_k {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz) {env : Var → Option (Val 𝕜)} {cid : Dim3}
    (hcy : (cid.y : ℤ) < ((sz.Hk * sz.G : ℕ) : ℤ)) (hcy16 : (cid.y : ℤ) < 2 ^ 16)
    (hcidy : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ))
    (hp104 : evalInt env M₀ (.var (.param 104 .w32)) = some (sz.G : ℤ))
    (hp108 : evalInt env M₀ (.var (.param 108 .w32)) = some (paramInt L 108 .w32))
    (hp112 : evalInt env M₀ (.var (.param 112 .w32)) = some (paramInt L 112 .w32)) :
    evalInt env M₀ t248 = some ((cid.y : ℤ) / (sz.G : ℤ)) ∧
    0 ≤ (cid.y : ℤ) / (sz.G : ℤ) ∧ (cid.y : ℤ) / (sz.G : ℤ) < sz.Hk := by
  have hG_pos : 0 < (sz.G : ℤ) := by
    by_contra h
    have h0 : sz.G = 0 := by omega
    rw [h0, Nat.mul_zero] at hcy; omega
  have hq := evalInt_fastDivmod_quot hp104 hp108 hp112 hcidy
    hG_pos C.hG_lt31 C.hp108_rng.1 C.hp108_rng.2 C.hp112_nn C.hfd_main_s
    (Int.natCast_nonneg _) (by omega) C.hfd_main
  have hdiv_lt : (cid.y : ℤ) / (sz.G : ℤ) < sz.Hk := by
    rw [Int.ediv_lt_iff_lt_mul hG_pos]
    push_cast at hcy; linarith
  exact ⟨hq, Int.ediv_nonneg (Int.natCast_nonneg _) (by omega), hdiv_lt⟩

end StructuralProofs

end FA_3.FlashAttnBwdSm90.«56970d1c5e».Structural
