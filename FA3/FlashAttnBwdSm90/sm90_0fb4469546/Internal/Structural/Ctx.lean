import FA3.FlashAttnBwdSm90.sm90_0fb4469546.Internal.Structural.Summary
import FA3.FlashAttnBwdSm90.Common
import ProofCore

/-! Context extraction for `FA-3/FlashAttnBwdSm90` (`0fb4469546`). for `FA-3/FlashAttnBwdSm90` (`0fb4469546`). -/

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«0fb4469546».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]


structure BwdCtx (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hntid     : L.ntid = some ⟨384, 1, 1⟩
  hB_pos    : 0 < sz.B
  hHk_pos   : 0 < sz.Hk
  hG_eq1    : sz.G = 1
  hD_le     : sz.D ≤ 128
  hDv_le    : sz.Dv ≤ 128
  hNM_B_H_le : sz.NM * sz.B * (sz.Hk * sz.G) ≤ 2 ^ 31
  hgx       : L.nctaid.x = sz.NN
  hgy       : L.nctaid.y = sz.Hk
  hgz       : L.nctaid.z = sz.B
  hload_0   : MemRead.load L.param 0 .w32 = some (.int (paramInt L 0 .w32))
  hload_8   : MemRead.load L.param 8 .w32 = some (.int (paramInt L 8 .w32))
  hload_64  : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hload_88  : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hload_96  : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hload_104 : MemRead.load L.param 104 .w32 = some (.int (paramInt L 104 .w32))
  hload_108 : MemRead.load L.param 108 .w32 = some (.int (paramInt L 108 .w32))
  hload_112 : MemRead.load L.param 112 .w32 = some (.int (paramInt L 112 .w32))
  hload_896 : MemRead.load L.param 896 .w64 = some (.int (paramInt L 896 .w64))
  hload_920 : MemRead.load L.param 920 .w64 = some (.int (paramInt L 920 .w64))
  hload_928 : MemRead.load L.param 928 .w64 = some (.int (paramInt L 928 .w64))
  hload_936 : MemRead.load L.param 936 .w64 = some (.int (paramInt L 936 .w64))
  hload_944 : MemRead.load L.param 944 .w64 = some (.int (paramInt L 944 .w64))
  hload_952 : MemRead.load L.param 952 .w64 = some (.int (paramInt L 952 .w64))
  hload_992 : MemRead.load L.param 992 .w32 = some (.int (paramInt L 992 .w32))
  hload_1000 : MemRead.load L.param 1000 .w64 = some (.int (paramInt L 1000 .w64))
  hint_0    : MemRead.intAt? L.param 0 .w32 = some (paramInt L 0 .w32)
  hint_64   : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hint_88   : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hint_96   : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hint_104  : MemRead.intAt? L.param 104 .w32 = some (paramInt L 104 .w32)
  hint_896  : MemRead.intAt? L.param 896 .w64 = some (paramInt L 896 .w64)
  hint_920  : MemRead.intAt? L.param 920 .w64 = some (paramInt L 920 .w64)
  hint_928  : MemRead.intAt? L.param 928 .w64 = some (paramInt L 928 .w64)
  hint_936  : MemRead.intAt? L.param 936 .w64 = some (paramInt L 936 .w64)
  hint_944  : MemRead.intAt? L.param 944 .w64 = some (paramInt L 944 .w64)
  hint_952  : MemRead.intAt? L.param 952 .w64 = some (paramInt L 952 .w64)
  hint_1000 : MemRead.intAt? L.param 1000 .w64 = some (paramInt L 1000 .w64)
  hp8_eq    : paramInt L 8 .w32 = (sz.Hk : ℤ)
  hp992_eq  : paramInt L 992 .w32 = (sz.B : ℤ)
  hseqq_eq  : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 0 .w32
  hseqq_pos : 0 < paramInt L 0 .w32
  hseqq_le  : paramInt L 0 .w32 ≤ 1048576
  hseqk_eq  : ∀ b : Fin sz.B, (sz.seqlen_k b : ℤ) = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)
  hseqk_pos : 0 < sz.seqlen_k ⟨0, hB_pos⟩
  hseqk_le  : sz.seqlen_k ⟨0, hB_pos⟩ ≤ 1048576
  hNM_eq    : (sz.NM : ℤ) = (paramInt L 0 .w32 + 79) / 80
  hNN_eq    : (sz.NN : ℤ) = ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 127) / 128
  hp104_eq1 : paramInt L 104 .w32 = 1
  hshQacc   : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 80 * 128) ∧
              (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) ∧
              (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ)
  hshLSE    : (MemRead.intAt? L.param 904 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 80) ∧
              (MemRead.intAt? L.param 908 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) ∧
              (MemRead.intAt? L.param 912 .w32).map (signedBits .w32) = some (sz.B : ℤ)
  htmQ      : ∃ m s0 s1 s2, TMap4Facts L 128 sz.D (sz.seqlen_q ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2
  htmdO     : ∃ m s0 s1 s2, TMap4Facts L 320 sz.Dv (sz.seqlen_q ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2
  htmK      : ∃ m s0 s1 s2, TMap4Facts L 512 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2
  htmV      : ∃ m s0 s1 s2, TMap4Facts L 704 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2
  htmdK     : ∃ m s0 s1 s2, TMap4Facts L 1216 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2
  htmdV     : ∃ m s0 s1 s2, TMap4Facts L 1408 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2
  hobuf     : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀

theorem hp0_ne : params ≠ [] := by simp [params]
abbrev ptxParam0 : Param := params.head hp0_ne
theorem hp0_mem : ptxParam0 ∈ params := List.head_mem hp0_ne
theorem hp0_find : params.find? (fun q => q.name == ptxParam0.name) = some ptxParam0 := by
  cases hp : params with | nil => exact absurd hp hp0_ne | cons p ps => simp [ptxParam0, hp, List.find?]
theorem hp0_off : ptxParam0.offset = 0 := rfl

private theorem eval_tmap_dim {L : Launch 𝕜} {M₀ : Mem 𝕜} {name full : String} {off : Nat} {k : Nat} {m : TensorMap}
    (hm : L.tmaps off = some m)
    (hfull : (Layout.Expr.get (Layout.Expr.var (name ++ ".dim")) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.tensorMap ptxParam0.name off (.dim k) (.int .w32 false))) :
    eval binding params L M₀ ((Layout.Expr.var (name ++ ".dim")).get (Layout.Expr.lit k)) =
      (m.dims[k]?).map (fun x : ℕ => SrcValue.int (x : ℤ)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var (name ++ ".dim")).get (Layout.Expr.lit (k : ℤ))) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  simp only [srcVar, hb, hp0_find, hp0_off, Nat.zero_add, hm, Option.bind_eq_bind, Option.bind_some,
    Option.map_eq_map, ite_true]
  cases m.dims[k]? <;> rfl

theorem extract_bwd_ctx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L) (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀) :
    BwdCtx L M₀ sz := by
  have isIntParam_w_addr : ∀ (off : Nat) (w : Width) (k : Nat) (wr : WriteEventSummary),
      summary.writes[k]? = some wr → usesParamAsInt off w true wr.addr = true → summary.isIntParam off w = true := by
    intro off w k wr hget h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]; left; left; right
    rw [List.any_eq_true]; exact ⟨wr, List.mem_of_getElem? hget, by simp [h]⟩
  have isIntParam_w_guard : ∀ (off : Nat) (w : Width) (k : Nat) (wr : WriteEventSummary),
      summary.writes[k]? = some wr → usesParamAsInt off w true wr.guard = true → summary.isIntParam off w = true := by
    intro off w k wr hget h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]; left; left; right
    rw [List.any_eq_true]; exact ⟨wr, List.mem_of_getElem? hget, by simp [h]⟩
  have isIntParam_r_addr : ∀ (off : Nat) (w : Width) (k : Nat) (r : ReadEventSummary),
      summary.reads[k]? = some r → usesParamAsInt off w true r.addr = true → summary.isIntParam off w = true := by
    intro off w k r hget h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]; left; left; left
    rw [List.any_eq_true]; exact ⟨r, List.mem_of_getElem? hget, by simp [h]⟩
  have isIntParam_cut_val : ∀ (off : Nat) (w : Width) (k : Nat) (cl : CutLineSummary) (v : SymTerm),
      summary.cutLines[k]? = some cl → v ∈ cl.rawVals → usesParamAsInt off w true v = true →
      summary.isIntParam off w = true := by
    intro off w k cl v hget hv h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true]; left; right
    rw [List.any_eq_true]; refine ⟨cl, List.mem_of_getElem? hget, ?_⟩
    simp [List.any_eq_true]; left; right; exact ⟨v, hv, h⟩
  have hpOf : ∀ off w, (off, w) ∈ summary.params → summary.isIntParam off w = true →
      MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
      MemRead.intAt? L.param off w = some (paramInt L off w) ∧
      0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
    intro off w hmem hint
    rcases hL.2.2.2.2.2 (off, w) hmem with ⟨hfit, h0, hlt⟩ | ⟨hni, _⟩
    · exact ⟨load_param_of_fits hfit, intAt?_param hfit, h0, hlt⟩
    · exact absurd (hint.symm.trans hni) (by decide)
  have p0   := hpOf 0   .w32 (by simp [summary]) (isIntParam_w_guard 0   .w32 0 _ rfl (by decide))
  have p8   := hpOf 8   .w32 (by simp [summary]) (isIntParam_cut_val 8   .w32 3 _ t370 rfl (by simp) (by decide))
  have p64  := hpOf 64  .w64 (by simp [summary]) (isIntParam_w_addr  64  .w64 0 _ rfl (by decide))
  have p88  := hpOf 88  .w64 (by simp [summary]) (isIntParam_w_addr  88  .w64 0 _ rfl (by decide))
  have p96  := hpOf 96  .w64 (by simp [summary]) (isIntParam_w_addr  96  .w64 0 _ rfl (by decide))
  have p104 := hpOf 104 .w32 (by simp [summary]) (isIntParam_r_addr  104 .w32 13 _ rfl (by decide))
  have p108 := hpOf 108 .w32 (by simp [summary]) (isIntParam_r_addr  108 .w32 13 _ rfl (by decide))
  have p112 := hpOf 112 .w32 (by simp [summary]) (isIntParam_r_addr  112 .w32 13 _ rfl (by decide))
  have p896 := hpOf 896 .w64 (by simp [summary]) (isIntParam_r_addr  896 .w64 0 _ rfl (by decide))
  have p920 := hpOf 920 .w64 (by simp [summary]) (isIntParam_r_addr  920 .w64 0 _ rfl (by decide))
  have p928 := hpOf 928 .w64 (by simp [summary]) (isIntParam_r_addr  928 .w64 0 _ rfl (by decide))
  have p936 := hpOf 936 .w64 (by simp [summary]) (isIntParam_r_addr  936 .w64 1 _ rfl (by decide))
  have p944 := hpOf 944 .w64 (by simp [summary]) (isIntParam_r_addr  944 .w64 1 _ rfl (by decide))
  have p952 := hpOf 952 .w64 (by simp [summary]) (isIntParam_r_addr  952 .w64 1 _ rfl (by decide))
  have p992 := hpOf 992 .w32 (by simp [summary]) (isIntParam_cut_val 992 .w32 3 _ t370 rfl (by simp) (by decide))
  have p1000 := hpOf 1000 .w64 (by simp [summary]) (isIntParam_w_addr 1000 .w64 2 _ rfl (by decide))
  have hdescs : DescsLaid params binding tensorDescs L := hSp.2.2.2.1
  have hobuf : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀ :=
    (hSp.2.2.2.2.2 sz s_st i_in hpre).2.2.2.2.2.2
  rcases hpre.1 with ⟨_, _, _, hNM_B_H_le, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsq_bound, hsk_bound⟩
  have hlower := hpre.2
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnBwdSm90_spec, Spec.Lowering.lower] at hlower
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_hq, _hk, _hv, hv_seqq, hv_seqk, _hsc, _hscl2, _hscap, _hwl, _hwr,
    _hdo, _hlse, _hdpsum, _hdqacc, _hdkacc, _hdvacc, _hdk, _hdv,
    _hsemq, _hsemkv, hv_pos, _htile, _hvarlen, _hcausal,
    hv_B, hv_Hk, hv_G, hv_D, hv_Dv, hv_NM, hv_NN,
    hv_shapes, _hdkvacc_sh, hv_dkv_sh, hv_epout, _halign, hv_tma_dkv, hv_tma_in, hv_dle,
    _hfdm1, _hfdm2, _hfdm3, _hhw, _hsched, _hfdm4, _hscb, hv_g, _hblk⟩
  clear _hq _hk _hv _hsc _hscl2 _hscap _hwl _hwr _hdo _hlse _hdpsum _hdqacc _hdkacc _hdvacc
    _hdk _hdv _hsemq _hsemkv _htile _hvarlen _hcausal _hdkvacc_sh _halign
    _hfdm1 _hfdm2 _hfdm3 _hhw _hsched _hfdm4 _hscb _hblk
  simp only [Spec.Lowering.Tolerance.holds_none, Spec.Shape.forall_index_scalar,
    Spec.Shape.forall_index_dim, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true,
    Spec.Lowering.absent_nat, Spec.Lowering.absent_bool, Bool.false_eq_true, ite_false,
    Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.srcValue_nat, Spec.Lowering.srcValue_bool,
    Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
    Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.div_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_dle hv_pos hv_g hv_shapes hv_dkv_sh hv_epout hv_tma_dkv hv_tma_in
  dsimp only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Layout.Expr.ofExtents]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_dle hv_pos hv_g hv_shapes hv_dkv_sh hv_epout hv_tma_dkv hv_tma_in
  simp only [expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
    Option.isSome_some, ite_true, ite_false, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.add_zero, zero_add,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq,
    Spec.Lowering.SrcValue.int.injEq, Spec.Lowering.SrcValue.toInt,
    Spec.Lowering.intOp, Spec.Lowering.cmpOp,
    Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.mul,
    reduceCtorEq, false_and, or_false, exists_false, ne_eq, not_true_eq_false,
    PtxSem.Semantics.Launch.sreg, Spec.Lowering.ite_one_zero_eq_one,
    Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceEq, Int.reduceLT, Int.reduceLE, Int.reduceToNat,
    p0.2.1, p104.2.1]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_g
  obtain ⟨r992, hr992, hs992⟩ := opt_map_signed_eq_int hv_B
  obtain ⟨r24, hr24, hs24⟩ := opt_map_signed_eq_int hv_Hk
  obtain ⟨r4, hr4, hs4⟩ := opt_map_signed_eq_int hv_D
  obtain ⟨r36, hr36, hs36⟩ := opt_map_signed_eq_int hv_Dv
  have hG_s : signedBits .w32 (paramInt L 104 .w32) = (sz.G : ℤ) := hv_G
  obtain ⟨hG_lt31, hG_raw⟩ := signedBits_eq_of_nonneg p104.2.2.1 p104.2.2.2 (Nat.cast_nonneg _) hG_s
  simp only [hr992, hr24, hr4, hr36, hs992, hs24, hs4, hs36, Option.map_some, Option.bind_some,
    Option.some.injEq, SrcValue.int.injEq, SrcValue.toInt, reduceCtorEq, false_and, exists_false,
    or_false, ne_eq, not_true_eq_false, ite_true, ite_false] at hv_g hv_NN hv_NM
  simp only [ite_true] at hv_pos hv_dle
  structural_split_ands hv_pos => [hpos0, hpos1, hpos2, hpos3]
  structural_split_ands hv_dle => [hdle0, hdle1]
  have ev_lit0 : eval binding params L M₀ (Layout.Expr.lit 0) = some (.int 0) := rfl
  have ev_tile2 : eval binding params L M₀ ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK").get (Layout.Expr.lit 2)) = some (.int 128) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, String.reduceAppend, ite_true]
  have ev_Q0_raw : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 0)) =
      some (.int (signedBits .w32 (paramInt L 0 .w32))) := by
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p0.2.1, Option.map_some]
  have ev_Q1 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 1)) =
      some (.int (sz.D : ℤ)) := by
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr4, Option.map_some, hs4]
  have ev_V1 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_V").get (Layout.Expr.lit 1)) =
      some (.int (sz.Dv : ℤ)) := by
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr36, Option.map_some, hs36]
  have ev_K2 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 2)) =
      some (.int (sz.Hk : ℤ)) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr24, Option.map_some, hs24]
  have ev_B : eval binding params L M₀ (Layout.Expr.var "mainloop.num_batch") = some (.int (sz.B : ℤ)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr992, Option.map_some, hs992]
  have hseqq_s_pos : 0 < signedBits .w32 (paramInt L 0 .w32) := loweredEvalNz_lt_int hpos0 ev_lit0 ev_Q0_raw
  have hseqq_eq_raw : signedBits .w32 (paramInt L 0 .w32) = paramInt L 0 .w32 := by
    unfold signedBits at hseqq_s_pos ⊢; split_ifs at hseqq_s_pos ⊢ <;> omega
  have hseqq_pos : 0 < paramInt L 0 .w32 := by omega
  have hD_le : sz.D ≤ 128 := by have := loweredEvalNz_le_int hdle0 ev_Q1 ev_tile2; omega
  have hDv_le : sz.Dv ≤ 128 := by have := loweredEvalNz_le_int hdle1 ev_V1 ev_tile2; omega
  have hHk_pos : 0 < sz.Hk := by have := loweredEvalNz_lt_int hpos3 ev_lit0 ev_K2; omega
  have ⟨r12, hr12, hr12_pos⟩ : ∃ r12, MemRead.intAt? L.param 12 .w32 = some r12 ∧ 0 < signedBits .w32 r12 := by
    obtain ⟨v, hv, z, hzv, hnz⟩ := hpos1
    simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.cmpOp, Spec.Lowering.intOp, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, SrcValue.toInt] at hv
    cases h12 : MemRead.intAt? L.param 12 .w32 with
    | none => simp [h12] at hv
    | some r12 =>
      simp only [h12, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hv
      subst hv; simp only [SrcValue.toInt, Option.some.injEq] at hzv
      split_ifs at hzv with hlt
      · exact ⟨r12, rfl, hlt⟩
      · omega
  have ⟨r16, hr16, hr16_pos⟩ : ∃ r16, MemRead.intAt? L.param 16 .w32 = some r16 ∧ 0 < signedBits .w32 r16 := by
    obtain ⟨v, hv, z, hzv, hnz⟩ := hpos2
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.cmpOp, Spec.Lowering.intOp, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, SrcValue.toInt] at hv
    cases h16 : MemRead.intAt? L.param 16 .w32 with
    | none => simp [h16] at hv
    | some r16 =>
      simp only [h16, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hv
      subst hv; simp only [SrcValue.toInt, Option.some.injEq] at hzv
      split_ifs at hzv with hlt
      · exact ⟨r16, rfl, hlt⟩
      · omega
  have hNM_eq : (sz.NM : ℤ) = (paramInt L 0 .w32 + 79) / 80 := by
    rw [hseqq_eq_raw] at hv_NM
    have htd : (paramInt L 0 .w32 + 80 - 1).tdiv 80 = (paramInt L 0 .w32 + 79) / 80 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hNN_eq_r16 : (sz.NN : ℤ) = (signedBits .w32 r16 + 127) / 128 := by
    simp only [hr16, Option.map_some, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false] at hv_NN
    have htd : (signedBits .w32 r16 + 128 - 1).tdiv 128 = (signedBits .w32 r16 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hgx : L.nctaid.x = sz.NN := by
    have hgx' := hv_g.1
    simp only [hr16, Option.map_some, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, ne_eq, not_true_eq_false, ite_false] at hgx'
    have htd : (signedBits .w32 r16 + 128 - 1).tdiv 128 = (signedBits .w32 r16 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    split_ifs at hgx' with heq
    · omega
    · simp at hgx'
  have hgz : L.nctaid.z = sz.B := by
    have hgz' := hv_g.2.2
    split_ifs at hgz' with heq
    · omega
    · simp at hgz'
  simp only [ite_true] at hv_epout
  obtain ⟨hep1, _⟩ := loweredHolds_and_nz hv_epout
  have hptr_dK_nz : ∃ p, MemRead.intAt? L.param 1088 .w64 = some p ∧ p ≠ 0 := by
    obtain ⟨v, hv, z, hzv, hnz⟩ := hep1
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hv
    cases h1088 : MemRead.intAt? L.param 1088 .w64 with
    | none => simp [h1088, Option.bind_eq_bind] at hv; subst hv; simp [SrcValue.toInt] at hzv; omega
    | some p =>
      simp only [h1088, Option.map_some, Option.bind_some, SrcValue.toInt] at hv
      split_ifs at hv with hp
      · exact ⟨p, rfl, hp⟩
      · simp [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt] at hv; subst hv; simp [SrcValue.toInt] at hzv; omega
  obtain ⟨p_dK, hp_dK, hp_dK_nz⟩ := hptr_dK_nz
  have hdkv_cond : LoweredEvalNz binding params L M₀ (Layout.Expr.var "epilogue.ptr_dK") :=
    ⟨.pointer p_dK (.float .bf16), by
      simp only [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
        String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
        Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_false, hp_dK, Option.map_some],
      p_dK, rfl, hp_dK_nz⟩
  have hvarlen_zero : eval binding params L M₀ (Layout.Expr.var "Varlen") = some (.int 0) := by
    simp only [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt]
  have hv_dkv_sh' := loweredHolds_ite_nz hdkv_cond hv_dkv_sh
  have hv_tma_dkv' := loweredHolds_ite_zero hvarlen_zero (loweredHolds_ite_nz hdkv_cond hv_tma_dkv)
  clear hv_dkv_sh hv_tma_dkv hv_epout
  simp only [ite_true] at hv_dkv_sh' hv_tma_dkv' hv_shapes hv_tma_in
  structural_split_ands hv_dkv_sh' => [hQ2_eq_K2, hshdK0, hshdK1, hshdK2, hshdK3, hshdV0, hshdV1, hshdV2, hshdV3]
  structural_split_ands hv_shapes => [hQ2_mul, hQ3_eq_B, hshK1, hshK3, hshV0, hshV2, hshV3,
    hshdO0, hshdO1, hshdO2, hshdO3, hshLSE0, hshLSE1, hshLSE2, hshQacc0, hshQacc1, hshQacc2, _, _]
  obtain ⟨r8, hr8, hs8⟩ : ∃ r8, MemRead.intAt? L.param 8 .w32 = some r8 ∧ signedBits .w32 r8 = (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hQ2_eq_K2 ev_K2
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    exact intAt_signed_of_eq hva hza
  have ev_Q2 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 2)) =
      some (.int (sz.Hk : ℤ)) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr8, Option.map_some, hs8]
  have hG_eq1 : sz.G = 1 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hQ2_mul
    rw [ev_Q2] at hva; rcases Option.some.inj hva with rfl
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr24, p104.2.1, Option.map_some, hs24, hG_s] at hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have hmul : sz.Hk * 1 = sz.Hk * sz.G := by
      have h1 : (sz.Hk : ℤ) = (sz.Hk : ℤ) * (sz.G : ℤ) := by rw [← hza] at hzb; exact hzb.symm
      have h2 : (sz.Hk : ℤ) * 1 = (sz.Hk : ℤ) * (sz.G : ℤ) := by rw [mul_one]; exact h1
      exact_mod_cast h2
    exact (Nat.mul_left_cancel hHk_pos hmul).symm
  have hp104_eq1 : paramInt L 104 .w32 = 1 := by omega
  have hB_pos : 0 < sz.B := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hQ3_eq_B ev_B
    simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr12, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza; omega
  have hgy : L.nctaid.y = sz.Hk := by
    have hgy' := hv_g.2.1
    simp only [hr8, Option.map_some, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, ne_eq, not_true_eq_false, ite_false, hs8] at hgy'
    split_ifs at hgy' with heq
    · omega
    · simp at hgy'
  have hseqq_eq : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 0 .w32 := by
    intro b; have hb := hv_seqq ⟨b, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil,
      Nat.cast_zero, ev_Q0_raw, hseqq_eq_raw, Option.some.injEq, SrcValue.int.injEq, reduceCtorEq,
      false_and, exists_false, or_false] at hb
    exact hb.symm
  have ev_K0_raw : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 0)) =
      some (.int (signedBits .w32 r16)) := by
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr16, Option.map_some]
  have hseqk_r16 : ∀ b : Fin sz.B, (sz.seqlen_k b : ℤ) = signedBits .w32 r16 := by
    intro b; have hb := hv_seqk ⟨b, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil,
      Nat.cast_zero, ev_K0_raw, Option.some.injEq, SrcValue.int.injEq, reduceCtorEq,
      false_and, exists_false, or_false] at hb
    exact hb.symm
  have hseqk0_eq : (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) = signedBits .w32 r16 := hseqk_r16 ⟨0, hB_pos⟩
  have hseqq0_eq : (sz.seqlen_q ⟨0, hB_pos⟩ : ℤ) = paramInt L 0 .w32 := hseqq_eq ⟨0, hB_pos⟩
  have hseqq_le : paramInt L 0 .w32 ≤ 1048576 := by have := (hsq_bound ⟨0, hB_pos⟩).2; omega
  have hseqk_pos : 0 < sz.seqlen_k ⟨0, hB_pos⟩ := by omega
  have hseqk_le : sz.seqlen_k ⟨0, hB_pos⟩ ≤ 1048576 := (hsk_bound ⟨0, hB_pos⟩).2
  have ev_Q0 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 0)) =
      some (.int (sz.seqlen_q ⟨0, hB_pos⟩ : ℤ)) := by rw [ev_Q0_raw, hseqq_eq_raw, ← hseqq0_eq]
  have ev_K0 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 0)) =
      some (.int (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)) := by rw [ev_K0_raw, ← hseqk0_eq]
  obtain ⟨r904, hr904, hs904⟩ : ∃ r904, MemRead.intAt? L.param 904 .w32 = some r904 ∧
      signedBits .w32 r904 = (sz.NM : ℤ) * 80 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hshLSE0
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub,
      Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p0.2.1, Option.map_some, hseqq_eq_raw] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    have htd : (paramInt L 0 .w32 + 80 - 1).tdiv 80 = (paramInt L 0 .w32 + 79) / 80 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by omega⟩
  have hshLSE0_eq : (MemRead.intAt? L.param 904 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 80) := by
    simp [hr904, hs904]
  have hshLSE1_eq : (MemRead.intAt? L.param 908 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshLSE1 ev_Q2
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, String.reduceAppend, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshLSE2_eq : (MemRead.intAt? L.param 912 .w32).map (signedBits .w32) = some (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshLSE2 ev_B
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, String.reduceAppend, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshQacc0_eq : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 80 * 128) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hshQacc0
    simp only [expr_get_lit0, expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, String.reduceAppend, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr904, Option.map_some, hs904] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs, hzb]
  have hshQacc1_eq : (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshQacc1 ev_Q2
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, String.reduceAppend, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshQacc2_eq : (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshQacc2 ev_B
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, String.reduceAppend, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have desc_of : ∀ (name : String) (off : Nat) (box : List Nat),
      (∃ td, (name, td) ∈ tensorDescs ∧ td.box = box) →
      ∀ ptxName, ptxName = ptxParam0.name → binding name = some (.tensorMap ptxName off .base (.pointer (.float .bf16))) →
      ∃ m, L.tmaps off = some m ∧ m.elem = .w16 ∧ m.box = box := by
    intro name off box ⟨td, hmem, htd⟩ ptxName hpn hbind
    obtain ⟨m, hm, helem, hbox, _⟩ := hdescs (name, td) hmem ptxName off (.float .bf16) hbind ptxParam0 hp0_mem hpn.symm
    rw [hp0_off, Nat.zero_add] at hm
    simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16, Option.some.injEq] at helem
    exact ⟨m, hm, helem.symm, hbox.trans htd⟩
  structural_split_ands hv_tma_in => [tQ0, tQ1, tQ2, tQ3, tdO0, tdO1, tdO2, tdO3, tK0, tK1, tK2, tK3, tV0, tV1, tV2, tV3]
  structural_split_ands hv_tma_dkv' => [_, _, _, _, _, _, _, _, tdK0, tdK1, tdK2, tdK3, tdV0, tdV1, tdV2, tdV3]
  have htmQ : ∃ m s0 s1 s2, TMap4Facts L 128 sz.D (sz.seqlen_q ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "mainloop.tma_load_Q" 128 [64, 80, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "mainloop.tma_load_Q") (full := "mainloop.tma_load_Q.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "mainloop.tma_load_Q") (full := "mainloop.tma_load_Q.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "mainloop.tma_load_Q") (full := "mainloop.tma_load_Q.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "mainloop.tma_load_Q") (full := "mainloop.tma_load_Q.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq tQ0 ev0 ev_Q1) (tmap_dim_of_eq tQ1 ev1 ev_Q0)
      (tmap_dim_of_eq tQ2 ev2 ev_Q2) (tmap_dim_of_eq2 tQ3 hQ3_eq_B ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf⟩
  have htmdO : ∃ m s0 s1 s2, TMap4Facts L 320 sz.Dv (sz.seqlen_q ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "mainloop.tma_load_dO" 320 [64, 80, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "mainloop.tma_load_dO") (full := "mainloop.tma_load_dO.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "mainloop.tma_load_dO") (full := "mainloop.tma_load_dO.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "mainloop.tma_load_dO") (full := "mainloop.tma_load_dO.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "mainloop.tma_load_dO") (full := "mainloop.tma_load_dO.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tdO0 hshdO1 ev0 ev_V1) (tmap_dim_of_eq2 tdO1 hshdO0 ev1 ev_Q0)
      (tmap_dim_of_eq2 tdO2 hshdO2 ev2 ev_Q2) (tmap_dim_of_eq2 tdO3 hshdO3 ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf⟩
  have htmK : ∃ m s0 s1 s2, TMap4Facts L 512 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "mainloop.tma_load_K" 512 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "mainloop.tma_load_K") (full := "mainloop.tma_load_K.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "mainloop.tma_load_K") (full := "mainloop.tma_load_K.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "mainloop.tma_load_K") (full := "mainloop.tma_load_K.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "mainloop.tma_load_K") (full := "mainloop.tma_load_K.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tK0 hshK1 ev0 ev_Q1) (tmap_dim_of_eq tK1 ev1 ev_K0)
      (tmap_dim_of_eq tK2 ev2 ev_K2) (tmap_dim_of_eq2 tK3 hshK3 ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf⟩
  have htmV : ∃ m s0 s1 s2, TMap4Facts L 704 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "mainloop.tma_load_V" 704 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "mainloop.tma_load_V") (full := "mainloop.tma_load_V.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "mainloop.tma_load_V") (full := "mainloop.tma_load_V.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "mainloop.tma_load_V") (full := "mainloop.tma_load_V.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "mainloop.tma_load_V") (full := "mainloop.tma_load_V.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq tV0 ev0 ev_V1) (tmap_dim_of_eq2 tV1 hshV0 ev1 ev_K0)
      (tmap_dim_of_eq2 tV2 hshV2 ev2 ev_K2) (tmap_dim_of_eq2 tV3 hshV3 ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf⟩
  have htmdK : ∃ m s0 s1 s2, TMap4Facts L 1216 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "epilogue.tma_store_dK" 1216 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tdK0 hshdK1 ev0 ev_Q1) (tmap_dim_of_eq2 tdK1 hshdK0 ev1 ev_K0)
      (tmap_dim_of_eq2 tdK2 hshdK2 ev2 ev_Q2) (tmap_dim_of_eq2 tdK3 hshdK3 ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf⟩
  have htmdV : ∃ m s0 s1 s2, TMap4Facts L 1408 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "epilogue.tma_store_dV" 1408 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tdV0 hshdV1 ev0 ev_V1) (tmap_dim_of_eq2 tdV1 hshdV0 ev1 ev_K0)
      (tmap_dim_of_eq2 tdV2 hshdV2 ev2 ev_Q2) (tmap_dim_of_eq2 tdV3 hshdV3 ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf⟩
  have hp8_eq : paramInt L 8 .w32 = (sz.Hk : ℤ) := by
    rw [p8.2.1, Option.some.injEq] at hr8; subst hr8
    exact (signedBits_eq_of_nonneg p8.2.2.1 p8.2.2.2 (Nat.cast_nonneg _) hs8).2
  have hp992_eq : paramInt L 992 .w32 = (sz.B : ℤ) := by
    rw [p992.2.1, Option.some.injEq] at hr992; subst hr992
    exact (signedBits_eq_of_nonneg p992.2.2.1 p992.2.2.2 (Nat.cast_nonneg _) hs992).2
  exact {
    hntid := hL.1
    hB_pos, hHk_pos, hG_eq1, hD_le, hDv_le, hNM_B_H_le, hgx, hgy, hgz
    hload_0 := p0.1, hload_8 := p8.1, hload_64 := p64.1, hload_88 := p88.1, hload_96 := p96.1
    hload_104 := p104.1, hload_108 := p108.1, hload_112 := p112.1
    hload_896 := p896.1, hload_920 := p920.1, hload_928 := p928.1
    hload_936 := p936.1, hload_944 := p944.1, hload_952 := p952.1
    hload_992 := p992.1, hload_1000 := p1000.1
    hint_0 := p0.2.1, hint_64 := p64.2.1, hint_88 := p88.2.1, hint_96 := p96.2.1
    hint_104 := p104.2.1, hint_896 := p896.2.1, hint_920 := p920.2.1, hint_928 := p928.2.1
    hint_936 := p936.2.1, hint_944 := p944.2.1, hint_952 := p952.2.1, hint_1000 := p1000.2.1
    hp8_eq, hp992_eq
    hseqq_eq, hseqq_pos, hseqq_le
    hseqk_eq := fun b => by rw [hseqk_r16 b, hseqk0_eq]
    hseqk_pos, hseqk_le
    hNM_eq
    hNN_eq := by rw [hNN_eq_r16, hseqk0_eq]
    hp104_eq1
    hshQacc := ⟨hshQacc0_eq, hshQacc1_eq, hshQacc2_eq⟩
    hshLSE := ⟨hshLSE0_eq, hshLSE1_eq, hshLSE2_eq⟩
    htmQ, htmdO, htmK, htmV, htmdK, htmdV
    hobuf
  }

end StructuralProofs

end FA_3.FlashAttnBwdSm90.«0fb4469546».Structural
