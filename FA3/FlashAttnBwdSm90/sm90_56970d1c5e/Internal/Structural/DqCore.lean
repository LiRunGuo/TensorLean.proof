import FA3.FlashAttnBwdSm90.sm90_56970d1c5e.Internal.Structural.Ctx

/-! Cut and dQaccum view lemmas for `FA-3/FlashAttnBwdSm90` (`56970d1c5e`). -/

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


theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k)
      (i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro L M₀ sz s_st i_in cuts hL hT hM hSp hpre _hcuts cl hcl
  have C := extract_bwd_ctx hL hT hM hSp hpre
  have h1 : ∀ cid t, InGrid L summary.ntid cid t →
      evalInt (cutThreadEnv cuts L cid t) M₀ t330 = some (sz.NM : ℤ) ∧
      evalInt (cutThreadEnv cuts L cid t) M₀ t39 = some (sz.NM : ℤ) ∧
      HoldsIn (cutThreadEnv cuts L cid t) M₀ t332 := by
    intro cid t _hgrid
    set env := cutThreadEnv cuts L cid t
    have h0_pos := C.hseqq_pos; have h0_le := C.hseqq_le; have hNM := C.hNM_eq
    have hp0 : evalInt env M₀ (.var (.param 0 .w32)) = some (paramInt L 0 .w32) := by
      simp [env, evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, launchEnv, C.hload_0]
    have ht35 : evalInt env M₀ t39 = some (sz.NM : ℤ) := by
      have : evalInt env M₀ t39 = some ((paramInt L 0 .w32 + 80 - 1) / 80) := by structural_eval_dag
      rw [this]; congr 1; omega
    have hmd := magic_div80_exact (n := paramInt L 0 .w32 + 79) (by omega) (by omega)
    dsimp only at hmd
    have ht329 : evalInt env M₀ t329 = some ((paramInt L 0 .w32 + 79) * 1717986919 / 4294967296) := by
      have h79 : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.const 79)) (paramInt L 0 .w32 + 79) := by
        structural_eval_dag
      have hmul := evalInt_mulHi_s32 h79 (EvalMod.const 32 env M₀ (z := 1717986919) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
      unfold EvalMod at hmul
      have hmul' : evalInt env M₀ t329 = some (((paramInt L 0 .w32 + 79) * 1717986919 / 2 ^ 32) % 2 ^ 32) := hmul
      rw [hmul']; congr 1
      have h0 : 0 ≤ (paramInt L 0 .w32 + 79) * 1717986919 / 2 ^ 32 := by omega
      have h1 : (paramInt L 0 .w32 + 79) * 1717986919 / 2 ^ 32 < 2 ^ 32 := by omega
      rw [Int.emod_eq_of_lt h0 h1]; norm_num
    have ht330 : evalInt env M₀ t330 = some (sz.NM : ℤ) := by
      have h329m : EvalMod 32 env M₀ t329 ((paramInt L 0 .w32 + 79) * 1717986919 / 4294967296) := by
        unfold EvalMod; rw [ht329]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have hsh1 := evalInt_shr_s (w := .w32) (k := 5) (by decide) h329m (by simp [Width.bits]; try omega) (by simp [Width.bits]; try omega)
      have hsh2 := evalInt_shr_u_exact (w := .w32) (k := 31) (by decide) ht329 (by omega) (by simp [Width.bits]; try omega)
      have hsh2m : EvalMod 32 env M₀ (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t329) (SymTerm.const (31 : ℕ)))
          (((paramInt L 0 .w32 + 79) * 1717986919 / 4294967296) / 2 ^ 31) := by
        unfold EvalMod; rw [hsh2]; congr 1; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have hadd := EvalMod.add (t := { basic := Basic.s, width := Width.w32 }) hsh1 hsh2m
      unfold EvalMod at hadd
      have hadd' : evalInt env M₀ t330 = some (((paramInt L 0 .w32 + 79) * 1717986919 / 4294967296 / 2 ^ 5 +
          (paramInt L 0 .w32 + 79) * 1717986919 / 4294967296 / 2 ^ 31) % 2 ^ 32) := hadd
      rw [hadd']; congr 1
      have hmd' : (paramInt L 0 .w32 + 79) * 1717986919 / 4294967296 / 2 ^ 5 +
          (paramInt L 0 .w32 + 79) * 1717986919 / 4294967296 / 2 ^ 31 = (sz.NM : ℤ) := by
        have h1 : (2 : ℤ) ^ 32 = 4294967296 := by norm_num
        have h2 : (2 : ℤ) ^ 5 = 32 := by norm_num
        rw [h1] at hmd; rw [h2]; omega
      rw [hmd']; exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht332 : HoldsIn env M₀ t332 := by
      have ht331 : evalInt env M₀ t331 = some (sz.NM : ℤ) := by structural_eval_dag
      have h332 : evalInt env M₀ t332 = some 1 := by
        have hc1 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.le) (SymTerm.const 0) t331) = some 1 := by
          simpa [Cmp.eval, show (0 : ℤ) ≤ (sz.NM : ℤ) by omega] using
            evalInt_zcmp (c := .le) (evalInt_const env M₀ 0) ht331
        have hc2 : evalInt env M₀ (SymTerm.app2 (Fn2.zcmp Cmp.eq) t331 t39) = some 1 := by
          simpa [Cmp.eval] using evalInt_zcmp (c := .eq) ht331 ht35
        exact evalInt_pbin_and_one hc1 hc2
      exact (holdsIn_iff_evalInt h332).mpr rfl
    exact ⟨ht330, ht35, ht332⟩
  have hcl_common : ∀ {site : Nat} {runs : SymTerm},
      summary.CutLineHoldsAt L M₀ cuts
        { site := site, width := .w32, call := t39, runs := runs, rawVals := [t330], rawHolds := [t332] } := by
    intro site runs cid t hgrid _hruns
    obtain ⟨h330, h35, h332⟩ := h1 cid t hgrid
    refine ⟨?_, ?_⟩
    · intro _hvc v hv; rcases List.mem_singleton.mp hv with rfl
      have := C.hseqq_le; have := C.hNM_eq
      exact ⟨(sz.NM : ℤ), h330, by omega, by simp [Width.bits]; omega⟩
    · intro h hmem; rcases List.mem_singleton.mp hmem with rfl; exact h332
  change cl ∈ summary.cutLines at hcl; dsimp only [summary] at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcl_common

theorem dq_accum_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz) (b : Fin sz.B) (h : Fin (sz.Hk * sz.G)) (i : Fin (sz.seqlen_q b)) (d : Fin sz.D) :
    eval binding params L M₀
      (Layout.Expr.var "mainloop.mdQaccum" +
        (↑↑h * (Layout.Expr.var "mainloop.stride_dQaccum")[1] +
          ↑↑b * (Layout.Expr.var "mainloop.stride_dQaccum")[2] +
          ↑↑i / Layout.Expr.var "kBlockM" *
            (Layout.Expr.var "kBlockM" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2]) +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") % ↑64 / ↑16 * ↑128 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") % ↑8 * ↑16 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d %
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
              ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")) % ↑8 / ↑2 * ↑4 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") % ↑16 / ↑8 * ↑2 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d %
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
              ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")) % ↑2 +
          (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d %
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
              ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")) / ↑8 * ↑512 +
          ((Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑d) (↑↑i % Layout.Expr.var "kBlockM") / ↑64 +
            (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
              (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] (Layout.Expr.var "kBlockM") / ↑64 *
              ((Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite (↑↑i % Layout.Expr.var "kBlockM") ↑↑d /
                (Layout.Expr.var "CollectiveMainloop.dQ_swapAB").ite
                  (Layout.Expr.var "kBlockM" / Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")
                  ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                    (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                      Layout.Expr.var "CollectiveMainloop.AtomLayoutMdQ")))) *
            (Layout.Expr.var "kBlockM" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
              Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups"))) =
      some (.pointer
        (paramInt L 64 .w64 +
          ((h.val : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
            (b.val : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
            ((i.val : ℤ) / 80) * 10240 +
            ((d.val : ℤ) % 64 / 16 * 128 + (d.val : ℤ) % 8 * 16 +
              (i.val : ℤ) % 80 % 8 / 2 * 4 + (d.val : ℤ) % 16 / 8 * 2 +
              (i.val : ℤ) % 80 % 2 + (i.val : ℤ) % 80 / 8 * 512 +
              ((d.val : ℤ) / 64 + 2 * ((i.val : ℤ) % 80 / 80)) * 5120)) * 4)
        (.float .fp32)) := by
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq, Spec.Layout.Expr.mod_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes,
    Spec.Lowering.load_bind_decode_int, Spec.Lowering.load_bind_decode_pointer,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul,
    Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.map_some, Option.some.injEq, C.hint_64, C.hint_88, C.hint_96,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceLT, Int.reduceToNat,
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 80),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 128),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 10240),
    show ((80 : ℤ) = 0) = False from by decide, show ((64 : ℤ) = 0) = False from by decide,
    show ((16 : ℤ) = 0) = False from by decide, show ((8 : ℤ) = 0) = False from by decide,
    show ((2 : ℤ) = 0) = False from by decide, show ((1 : ℤ) = 0) = False from by decide,
    show ((128 : ℤ) = 0) = False from by decide,
    not_false_eq_true, ne_eq, decide_eq_true_eq, ite_true, ite_false]
  have hi_m80_m80 : ((i.val : ℤ) % 80).tmod 80 = (i.val : ℤ) % 80 := by
    rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact Int.emod_eq_of_lt (by omega) (by omega)
  simp only [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
    hi_m80_m80,
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 16),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (i.val : ℤ) % 80),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (i.val : ℤ) % 80),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (i.val : ℤ) % 80 % 8),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 80),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 128),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 10240),
    Int.reduceDiv, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  ring

theorem dq_accum_buffer_dims {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    bufferDims binding params L "mainloop.mdQaccum" =
      some [((sz.NM : ℤ) * 80 * 128, 1),
            (((sz.Hk * sz.G : ℕ) : ℤ), signedBits .w64 (paramInt L 88 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 96 .w64))] := by
  obtain ⟨r72, hr72, hs72⟩ := Option.map_eq_some_iff.mp C.hshQacc.1
  obtain ⟨r76, hr76, hs76⟩ := Option.map_eq_some_iff.mp C.hshQacc.2.1
  obtain ⟨r80, hr80, hs80⟩ := Option.map_eq_some_iff.mp C.hshQacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("mainloop.mdQaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr72, hr76, hr80, hs72, hs76, hs80, C.hint_88, C.hint_96,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

def bwdLayout (sz : Sizes) :
    Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz) :=
  ((FlashAttnBwdSm90_spec sz.B sz.Hk sz.G sz.D sz.Dv sz.NM sz.NN sz.seqlen_q sz.seqlen_k).Layout).get (by rfl)

def dqAccumView (sz : Sizes) :
    TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)) :=
  (bwdLayout (𝕜 := 𝕜) sz).outputs.head (by dsimp [bwdLayout, FlashAttnBwdSm90_spec]; exact List.cons_ne_nil _ _)

theorem dq_accum_srcVar {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    srcVar binding params L "mainloop.mdQaccum" = some (.pointer (paramInt L 64 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, C.hint_64, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dqAccumView_hasBuffer {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    (dqAccumView (𝕜 := 𝕜) sz).hasBuffer binding params L = true := by
  have hdims := dq_accum_buffer_dims C
  dsimp only [dqAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.head]
  simp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer,
    String.reduceAppend, reduceBindingIsSome, hdims, Option.isSome_some, Bool.and_self]

theorem dqAccumView_buffer_eq {sz : Sizes} :
    (dqAccumView (𝕜 := 𝕜) sz).buffer = some "mainloop.mdQaccum" := rfl

theorem dqAccumView_cellAt_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz)
    {e : (dqAccumView (𝕜 := 𝕜) sz).shape.Index} {q : ℤ} {wo : Width}
    (hcell : (dqAccumView (𝕜 := 𝕜) sz).CellAt params binding L M₀ e q wo) :
    ∃ (eb : Fin sz.B) (eh : Fin (sz.Hk * sz.G)) (ei : Fin (sz.seqlen_q eb)) (ed : Fin sz.D),
      wo = .w32 ∧
      q = paramInt L 64 .w64 +
        ((eh.val : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
         (eb.val : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
         (ei.val : ℤ) / 80 * 10240 +
         (ed.val : ℤ) % 64 / 16 * 128 +
         (ed.val : ℤ) % 8 * 16 +
         (ei.val : ℤ) % 80 % 8 / 2 * 4 +
         (ed.val : ℤ) % 16 / 8 * 2 +
         (ei.val : ℤ) % 80 % 2 +
         (ei.val : ℤ) % 80 / 8 * 512 +
         ((ed.val : ℤ) / 64 + 2 * ((ei.val : ℤ) % 80 / 80)) * 5120) * 4 := by
  unfold dqAccumView bwdLayout at e hcell
  dsimp only [FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.head,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape] at e hcell
  rcases hcell with ⟨fl', hfl', target', hev', hwt'⟩
  rcases Option.some.inj hfl' with rfl
  rcases e with ⟨eb, eh, ei, ed, ⟨⟩⟩
  dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq] at hev'
  have h_ev := dq_accum_eval C eb eh ei ed
  simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev hev'
  rw [h_ev, Option.some.injEq] at hev'
  injection hev' with hq_eq htar_eq; subst htar_eq
  simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Option.some.injEq] at hwt'
  exact ⟨eb, eh, ei, ed, hwt'.symm, by rw [← hq_eq]; ring⟩

theorem bwd_layout_outputs_0_eq {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    layout.outputs[0]? = some (dqAccumView (𝕜 := 𝕜) sz) := by
  dsimp only [MemSpec.of, memSpec] at hlay
  rcases Option.some.inj hlay with rfl
  rfl

theorem bwd_other_outputs_ne_dqaccum {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k' : ℕ} (hk0 : k' ≠ 0)
    {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))}
    (ho' : layout.outputs[k']? = some o) :
    o.buffer ≠ some "mainloop.mdQaccum" := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  dsimp only [Spec.Layout.outputs, GetElem?.getElem?] at ho'
  rcases k' with _ | _ | _ | _ | _ | _ | _ | _ | k'
  · exact absurd rfl hk0
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'
    rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_nil] at ho'; cases ho'


theorem dk_accum_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz) (b : Fin sz.B) (g : Fin sz.Hk) (j : Fin (sz.seqlen_k b)) (d : Fin sz.D) :
    eval binding params L M₀
      (Layout.Expr.var "epilogue.mdKaccum" +
        (↑↑g * (Layout.Expr.var "epilogue.stride_dKaccum")[1] +
          ↑↑b * (Layout.Expr.var "epilogue.stride_dKaccum")[2] +
          ↑↑j / Layout.Expr.var "kBlockN" *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2]) +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑64 / ↑16 * ↑128 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑8 * ↑16 +
          ↑↑d % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑8 / ↑2 * ↑4 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑16 / ↑8 * ↑2 +
          ↑↑d % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑2 +
          ↑↑d % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) / ↑8 * ↑512 +
          (↑↑j % Layout.Expr.var "kBlockN" / ↑64 +
            Layout.Expr.var "kBlockN" / ↑64 *
              (↑↑d / ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")))) *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
              Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups"))) =
      some (.pointer
        (paramInt L 1088 .w64 +
          ((g.val : ℤ) * signedBits .w64 (paramInt L 1112 .w64) +
            (b.val : ℤ) * signedBits .w64 (paramInt L 1120 .w64) +
            ((j.val : ℤ) / 128) * 16384 +
            ((j.val : ℤ) % 128 % 64 / 16 * 128 + (j.val : ℤ) % 128 % 8 * 16 +
              (d.val : ℤ) % 128 % 8 / 2 * 4 + (j.val : ℤ) % 128 % 16 / 8 * 2 +
              (d.val : ℤ) % 128 % 2 + (d.val : ℤ) % 128 / 8 * 512 +
              ((j.val : ℤ) % 128 / 64 + 2 * ((d.val : ℤ) / 128)) * 8192)) * 4)
        (.float .fp32)) := by
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq, Spec.Layout.Expr.mod_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes,
    Spec.Lowering.load_bind_decode_int, Spec.Lowering.load_bind_decode_pointer,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul,
    Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.map_some, Option.some.injEq, C.hint_1088, C.hint_1112, C.hint_1120,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceLT, Int.reduceToNat,
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 128),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 16384),
    show ((128 : ℤ) = 0) = False from by decide, show ((64 : ℤ) = 0) = False from by decide,
    show ((16 : ℤ) = 0) = False from by decide, show ((8 : ℤ) = 0) = False from by decide,
    show ((2 : ℤ) = 0) = False from by decide, show ((1 : ℤ) = 0) = False from by decide,
    not_false_eq_true, ne_eq, decide_eq_true_eq, ite_true, ite_false]
  simp only [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 16),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (d.val : ℤ) % 128 % 8),
    Int.reduceDiv, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  ring

theorem dv_accum_eval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (C : BwdCtx L M₀ sz) (b : Fin sz.B) (g : Fin sz.Hk) (j : Fin (sz.seqlen_k b)) (e : Fin sz.Dv) :
    eval binding params L M₀
      (Layout.Expr.var "epilogue.mdVaccum" +
        (↑↑g * (Layout.Expr.var "epilogue.stride_dVaccum")[1] +
          ↑↑b * (Layout.Expr.var "epilogue.stride_dVaccum")[2] +
          ↑↑j / Layout.Expr.var "kBlockN" *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2]) +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑64 / ↑16 * ↑128 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑8 * ↑16 +
          ↑↑e % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑8 / ↑2 * ↑4 +
          ↑↑j % Layout.Expr.var "kBlockN" % ↑16 / ↑8 * ↑2 +
          ↑↑e % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) % ↑2 +
          ↑↑e % ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
            (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
              Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")) / ↑8 * ↑512 +
          (↑↑j % Layout.Expr.var "kBlockN" / ↑64 +
            Layout.Expr.var "kBlockN" / ↑64 *
              (↑↑e / ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
                (Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups" /
                  Layout.Expr.var "CollectiveMainloop.AtomLayoutNdKV")))) *
            (Layout.Expr.var "kBlockN" * (Layout.Expr.var "CollectiveMainloop.TileShape_MNK")[2] /
              Layout.Expr.var "CollectiveMainloop.NumMmaWarpGroups"))) =
      some (.pointer
        (paramInt L 1128 .w64 +
          ((g.val : ℤ) * signedBits .w64 (paramInt L 1152 .w64) +
            (b.val : ℤ) * signedBits .w64 (paramInt L 1160 .w64) +
            ((j.val : ℤ) / 128) * 16384 +
            ((j.val : ℤ) % 128 % 64 / 16 * 128 + (j.val : ℤ) % 128 % 8 * 16 +
              (e.val : ℤ) % 128 % 8 / 2 * 4 + (j.val : ℤ) % 128 % 16 / 8 * 2 +
              (e.val : ℤ) % 128 % 2 + (e.val : ℤ) % 128 / 8 * 512 +
              ((j.val : ℤ) % 128 / 64 + 2 * ((e.val : ℤ) / 128)) * 8192)) * 4)
        (.float .fp32)) := by
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq, Spec.Layout.Expr.mod_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes,
    Spec.Lowering.load_bind_decode_int, Spec.Lowering.load_bind_decode_pointer,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul,
    Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.map_some, Option.some.injEq, C.hint_1128, C.hint_1152, C.hint_1160,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceLT, Int.reduceToNat,
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 128),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
    Int.tdiv_eq_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 16384),
    show ((128 : ℤ) = 0) = False from by decide, show ((64 : ℤ) = 0) = False from by decide,
    show ((16 : ℤ) = 0) = False from by decide, show ((8 : ℤ) = 0) = False from by decide,
    show ((2 : ℤ) = 0) = False from by decide, show ((1 : ℤ) = 0) = False from by decide,
    not_false_eq_true, ne_eq, decide_eq_true_eq, ite_true, ite_false]
  simp only [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 64),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) % 128 % 16),
    Int.tmod_eq_emod_of_nonneg (by omega : (0 : ℤ) ≤ (e.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (e.val : ℤ) % 128),
    Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (e.val : ℤ) % 128 % 8),
    Int.reduceDiv, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  ring

theorem dk_accum_buffer_dims {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    bufferDims binding params L "epilogue.mdKaccum" =
      some [((sz.NN : ℤ) * 128 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1112 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1120 .w64))] := by
  obtain ⟨r0, hr0, hs0⟩ := Option.map_eq_some_iff.mp C.hshKacc.1
  obtain ⟨r1, hr1, hs1⟩ := Option.map_eq_some_iff.mp C.hshKacc.2.1
  obtain ⟨r2, hr2, hs2⟩ := Option.map_eq_some_iff.mp C.hshKacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("epilogue.mdKaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr0, hr1, hr2, hs0, hs1, hs2, C.hint_1112, C.hint_1120,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dv_accum_buffer_dims {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    bufferDims binding params L "epilogue.mdVaccum" =
      some [((sz.NN : ℤ) * 128 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1152 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1160 .w64))] := by
  obtain ⟨r0, hr0, hs0⟩ := Option.map_eq_some_iff.mp C.hshVacc.1
  obtain ⟨r1, hr1, hs1⟩ := Option.map_eq_some_iff.mp C.hshVacc.2.1
  obtain ⟨r2, hr2, hs2⟩ := Option.map_eq_some_iff.mp C.hshVacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("epilogue.mdVaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr0, hr1, hr2, hs0, hs1, hs2, C.hint_1152, C.hint_1160,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

def dkAccumView (sz : Sizes) :
    TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)) :=
  (bwdLayout (𝕜 := 𝕜) sz).outputs.tail.head (by dsimp [bwdLayout, FlashAttnBwdSm90_spec]; exact List.cons_ne_nil _ _)

def dvAccumView (sz : Sizes) :
    TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)) :=
  (bwdLayout (𝕜 := 𝕜) sz).outputs.tail.tail.head (by dsimp [bwdLayout, FlashAttnBwdSm90_spec]; exact List.cons_ne_nil _ _)

theorem dk_accum_srcVar {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    srcVar binding params L "epilogue.mdKaccum" = some (.pointer (paramInt L 1088 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, C.hint_1088, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dv_accum_srcVar {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    srcVar binding params L "epilogue.mdVaccum" = some (.pointer (paramInt L 1128 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, C.hint_1128, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

theorem dkAccumView_hasBuffer {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    (dkAccumView (𝕜 := 𝕜) sz).hasBuffer binding params L = true := by
  have hdims := dk_accum_buffer_dims C
  dsimp only [dkAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head]
  simp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer,
    String.reduceAppend, reduceBindingIsSome, hdims, Option.isSome_some, Bool.and_self]

theorem dvAccumView_hasBuffer {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz) :
    (dvAccumView (𝕜 := 𝕜) sz).hasBuffer binding params L = true := by
  have hdims := dv_accum_buffer_dims C
  dsimp only [dvAccumView, bwdLayout, FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head]
  simp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer,
    String.reduceAppend, reduceBindingIsSome, hdims, Option.isSome_some, Bool.and_self]

theorem dkAccumView_buffer_eq {sz : Sizes} : (dkAccumView (𝕜 := 𝕜) sz).buffer = some "epilogue.mdKaccum" := rfl
theorem dvAccumView_buffer_eq {sz : Sizes} : (dvAccumView (𝕜 := 𝕜) sz).buffer = some "epilogue.mdVaccum" := rfl

theorem bwd_layout_outputs_1_eq {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    layout.outputs[1]? = some (dkAccumView (𝕜 := 𝕜) sz) := by
  dsimp only [MemSpec.of, memSpec] at hlay; rcases Option.some.inj hlay with rfl; rfl

theorem bwd_layout_outputs_2_eq {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    layout.outputs[2]? = some (dvAccumView (𝕜 := 𝕜) sz) := by
  dsimp only [MemSpec.of, memSpec] at hlay; rcases Option.some.inj hlay with rfl; rfl

theorem dkAccumView_cellAt_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz)
    {e : (dkAccumView (𝕜 := 𝕜) sz).shape.Index} {q : ℤ} {wo : Width}
    (hcell : (dkAccumView (𝕜 := 𝕜) sz).CellAt params binding L M₀ e q wo) :
    ∃ (eb : Fin sz.B) (eg : Fin sz.Hk) (ej : Fin (sz.seqlen_k eb)) (ed : Fin sz.D),
      wo = .w32 ∧
      q = paramInt L 1088 .w64 +
        ((eg.val : ℤ) * signedBits .w64 (paramInt L 1112 .w64) +
         (eb.val : ℤ) * signedBits .w64 (paramInt L 1120 .w64) +
         (ej.val : ℤ) / 128 * 16384 +
         (ej.val : ℤ) % 128 % 64 / 16 * 128 +
         (ej.val : ℤ) % 128 % 8 * 16 +
         (ed.val : ℤ) % 128 % 8 / 2 * 4 +
         (ej.val : ℤ) % 128 % 16 / 8 * 2 +
         (ed.val : ℤ) % 128 % 2 +
         (ed.val : ℤ) % 128 / 8 * 512 +
         ((ej.val : ℤ) % 128 / 64 + 2 * ((ed.val : ℤ) / 128)) * 8192) * 4 := by
  unfold dkAccumView bwdLayout at e hcell
  dsimp only [FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape] at e hcell
  rcases hcell with ⟨fl', hfl', target', hev', hwt'⟩
  rcases Option.some.inj hfl' with rfl
  rcases e with ⟨eb, eg, ej, ed, ⟨⟩⟩
  dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq] at hev'
  have h_ev := dk_accum_eval C eb eg ej ed
  simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev hev'
  rw [h_ev, Option.some.injEq] at hev'
  injection hev' with hq_eq htar_eq; subst htar_eq
  simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Option.some.injEq] at hwt'
  exact ⟨eb, eg, ej, ed, hwt'.symm, by rw [← hq_eq]; ring⟩

theorem dvAccumView_cellAt_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (C : BwdCtx L M₀ sz)
    {e : (dvAccumView (𝕜 := 𝕜) sz).shape.Index} {q : ℤ} {wo : Width}
    (hcell : (dvAccumView (𝕜 := 𝕜) sz).CellAt params binding L M₀ e q wo) :
    ∃ (eb : Fin sz.B) (eg : Fin sz.Hk) (ej : Fin (sz.seqlen_k eb)) (ed : Fin sz.Dv),
      wo = .w32 ∧
      q = paramInt L 1128 .w64 +
        ((eg.val : ℤ) * signedBits .w64 (paramInt L 1152 .w64) +
         (eb.val : ℤ) * signedBits .w64 (paramInt L 1160 .w64) +
         (ej.val : ℤ) / 128 * 16384 +
         (ej.val : ℤ) % 128 % 64 / 16 * 128 +
         (ej.val : ℤ) % 128 % 8 * 16 +
         (ed.val : ℤ) % 128 % 8 / 2 * 4 +
         (ej.val : ℤ) % 128 % 16 / 8 * 2 +
         (ed.val : ℤ) % 128 % 2 +
         (ed.val : ℤ) % 128 / 8 * 512 +
         ((ej.val : ℤ) % 128 / 64 + 2 * ((ed.val : ℤ) / 128)) * 8192) * 4 := by
  unfold dvAccumView bwdLayout at e hcell
  dsimp only [FlashAttnBwdSm90_spec, Option.get, Spec.Layout.outputs, List.tail, List.head,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape] at e hcell
  rcases hcell with ⟨fl', hfl', target', hev', hwt'⟩
  rcases Option.some.inj hfl' with rfl
  rcases e with ⟨eb, eg, ej, ed, ⟨⟩⟩
  dsimp only [Spec.TensorLayout.shape, Spec.TensorLayout.var, GetElem.getElem, Spec.Shape.at, cast_eq] at hev'
  have h_ev := dv_accum_eval C eb eg ej ed
  simp only [GetElem.getElem, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq] at h_ev hev'
  rw [h_ev, Option.some.injEq] at hev'
  injection hev' with hq_eq htar_eq; subst htar_eq
  simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32, Option.some.injEq] at hwt'
  exact ⟨eb, eg, ej, ed, hwt'.symm, by rw [← hq_eq]; ring⟩

theorem bwd_other_outputs_ne_dkaccum {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k' : ℕ} (hk1 : k' ≠ 1)
    {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))}
    (ho' : layout.outputs[k']? = some o) :
    o.buffer ≠ some "epilogue.mdKaccum" := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  dsimp only [Spec.Layout.outputs, GetElem?.getElem?] at ho'
  rcases k' with _ | _ | _ | _ | _ | _ | _ | _ | k'
  · simp only [List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · exact absurd rfl hk1
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_nil] at ho'; cases ho'

theorem bwd_other_outputs_ne_dvaccum {sz : Sizes}
    {layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k' : ℕ} (hk2 : k' ≠ 2)
    {o : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))}
    (ho' : layout.outputs[k']? = some o) :
    o.buffer ≠ some "epilogue.mdVaccum" := by
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  dsimp only [Spec.Layout.outputs, GetElem?.getElem?] at ho'
  rcases k' with _ | _ | _ | _ | _ | _ | _ | _ | k'
  · simp only [List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · exact absurd rfl hk2
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]; decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; rcases Option.some.inj ho' with rfl; intro h; cases h
  · simp only [List.getElem?_cons_succ, List.getElem?_nil] at ho'; cases ho'

end StructuralProofs

end FA_3.FlashAttnBwdSm90.«56970d1c5e».Structural
