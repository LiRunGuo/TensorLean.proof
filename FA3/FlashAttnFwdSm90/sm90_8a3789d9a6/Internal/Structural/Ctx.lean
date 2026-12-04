import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.Structural.Meta

/-! Context extraction and output-place invariance for `FA-3/FlashAttnFwdSm90` (`8a3789d9a6`). -/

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
open FA_3.FlashAttnFwdSm90.Common
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90 (FlashAttnFwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (FwdState BatchFwdIn)

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem hp0_ne : params ≠ [] := by simp [params]
abbrev ptxParam0 : Param := params.head hp0_ne
theorem hp0_mem : ptxParam0 ∈ params := List.head_mem hp0_ne
theorem hp0_find : params.find? (fun q => q.name == ptxParam0.name) = some ptxParam0 := by
  cases hp : params with | nil => exact absurd hp hp0_ne | cons p ps => simp [ptxParam0, hp, List.find?]
theorem hp0_off : ptxParam0.offset = 0 := rfl

structure FwdCtx (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hntid       : L.ntid = some ⟨384, 1, 1⟩
  hgx_pos     : 0 < L.nctaid.x
  hgy         : L.nctaid.y = 1
  hgz         : L.nctaid.z = 1
  hD_le       : sz.D ≤ 128
  hDv_le      : sz.Dv ≤ 128
  hB_eq       : (sz.B : ℤ) = paramInt L 20 .w32
  hH_eq       : (sz.Hk * sz.G : ℤ) = paramInt L 2292 .w32
  hseqq_eq    : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 1608 .w32
  hseqq_nn    : 0 ≤ paramInt L 1608 .w32
  hseqq_lt31  : paramInt L 1608 .w32 < 2 ^ 31
  hseqknew_z  : ∀ b : Fin sz.B, sz.seqlen_knew b = 0
  hnsplits_1  : ∀ b : Fin sz.B, sz.numSplits b = 1
  hcuq_0      : MemRead.intAt? L.param 1536 .w64 = some 0
  hseqused_0  : MemRead.intAt? L.param 1560 .w64 = some 0
  hnsplits_p1 : ∃ r, MemRead.intAt? L.param 1520 .w32 = some r ∧ signedBits .w32 r = 1
  hload_20    : MemRead.load L.param 20 .w32 = some (.int (paramInt L 20 .w32))
  hload_96    : MemRead.load L.param 96 .w32 = some (.int (paramInt L 96 .w32))
  hload_376   : MemRead.load L.param 376 .w64 = some (.int (paramInt L 376 .w64))
  hload_388   : MemRead.load L.param 388 .w32 = some (.int (paramInt L 388 .w32))
  hload_412   : MemRead.load L.param 412 .w32 = some (.int (paramInt L 412 .w32))
  hload_416   : MemRead.load L.param 416 .w32 = some (.int (paramInt L 416 .w32))
  hload_420   : MemRead.load L.param 420 .w32 = some (.int (paramInt L 420 .w32))
  hload_1608  : MemRead.load L.param 1608 .w32 = some (.int (paramInt L 1608 .w32))
  hload_1656  : MemRead.load L.param 1656 .w64 = some (.int (paramInt L 1656 .w64))
  hload_1792  : MemRead.load L.param 1792 .w64 = some (.int (paramInt L 1792 .w64))
  hload_1840  : MemRead.load L.param 1840 .w64 = some (.int (paramInt L 1840 .w64))
  hload_1848  : MemRead.load L.param 1848 .w64 = some (.int (paramInt L 1848 .w64))
  hload_2276  : MemRead.load L.param 2276 .w32 = some (.int (paramInt L 2276 .w32))
  hload_2280  : MemRead.load L.param 2280 .w32 = some (.int (paramInt L 2280 .w32))
  hload_2284  : MemRead.load L.param 2284 .w32 = some (.int (paramInt L 2284 .w32))
  hload_2288  : MemRead.load L.param 2288 .w32 = some (.int (paramInt L 2288 .w32))
  hload_2292  : MemRead.load L.param 2292 .w32 = some (.int (paramInt L 2292 .w32))
  hload_2296  : MemRead.load L.param 2296 .w32 = some (.int (paramInt L 2296 .w32))
  hload_2300  : MemRead.load L.param 2300 .w32 = some (.int (paramInt L 2300 .w32))
  hp1792_rng  : 0 ≤ paramInt L 1792 .w64 ∧ paramInt L 1792 .w64 < 2 ^ 64
  hp1840_rng  : 0 ≤ paramInt L 1840 .w64 ∧ paramInt L 1840 .w64 < 2 ^ 64
  hp1848_rng  : 0 ≤ paramInt L 1848 .w64 ∧ paramInt L 1848 .w64 < 2 ^ 64
  hint_1792   : MemRead.intAt? L.param 1792 .w64 = some (paramInt L 1792 .w64)
  hint_1800   : ∃ r, MemRead.intAt? L.param 1800 .w64 = some r ∧ signedBits .w64 r = signedBits .w64 (paramInt L 1840 .w64)
  hint_1808   : ∃ r, MemRead.intAt? L.param 1808 .w64 = some r ∧ signedBits .w64 r = signedBits .w64 (paramInt L 1848 .w64)
  hm_block    : paramInt L 2280 .w32 = (paramInt L 1608 .w32 + 127) / 128
  hm_block_r  : 0 ≤ paramInt L 2280 .w32 ∧ paramInt L 2280 .w32 < 2 ^ 31
  hhead_r     : 0 ≤ paramInt L 2292 .w32 ∧ paramInt L 2292 .w32 < 2 ^ 31
  hB_r        : 0 ≤ paramInt L 20 .w32 ∧ paramInt L 20 .w32 < 2 ^ 31
  htotal_eq   : paramInt L 2276 .w32 = paramInt L 2280 .w32 * paramInt L 2292 .w32 * paramInt L 20 .w32
  htotal_r    : 0 ≤ paramInt L 2276 .w32 ∧ paramInt L 2276 .w32 < 2 ^ 31
  htotal_sm   : paramInt L 2276 .w32 + (L.nctaid.x : ℤ) ≤ 2147483648
  hp2284_r    : 0 ≤ paramInt L 2284 .w32 ∧ paramInt L 2284 .w32 < 2 ^ 32
  hp2288_r    : 0 ≤ paramInt L 2288 .w32 ∧ paramInt L 2288 .w32 < 2 ^ 32
  hp2296_r    : 0 ≤ paramInt L 2296 .w32 ∧ paramInt L 2296 .w32 < 2 ^ 32
  hp2300_r    : 0 ≤ paramInt L 2300 .w32 ∧ paramInt L 2300 .w32 < 2 ^ 32
  hfd_mblock  : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 2280 .w32 →
      (if paramInt L 2280 .w32 = 1 then n else (n * paramInt L 2284 .w32 / 2 ^ 32) / 2 ^ (paramInt L 2288 .w32).toNat) =
        n / paramInt L 2280 .w32
  hfd_head    : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 2292 .w32 →
      (if paramInt L 2292 .w32 = 1 then n else (n * paramInt L 2296 .w32 / 2 ^ 32) / 2 ^ (paramInt L 2300 .w32).toNat) =
        n / paramInt L 2292 .w32
  hp376_rng   : 0 ≤ paramInt L 376 .w64 ∧ paramInt L 376 .w64 < 2 ^ 64
  hp96_s      : 0 ≤ paramInt L 96 .w32 ∧ paramInt L 96 .w32 < 2 ^ 31
  hp388_s     : 0 ≤ paramInt L 388 .w32 ∧ paramInt L 388 .w32 < 2 ^ 31
  hp412_r     : 0 ≤ paramInt L 412 .w32 ∧ paramInt L 412 .w32 < 2 ^ 31
  hp416_r     : 0 ≤ paramInt L 416 .w32 ∧ paramInt L 416 .w32 < 2 ^ 32
  hp420_r     : 0 ≤ paramInt L 420 .w32 ∧ paramInt L 420 .w32 < 2 ^ 32
  hklen_paged : paramInt L 376 .w64 ≠ 0 →
      0 < paramInt L 96 .w32 * paramInt L 388 .w32 ∧
      paramInt L 96 .w32 * paramInt L 388 .w32 + 223 < 2147483648 ∧
      paramInt L 412 .w32 = (paramInt L 96 .w32 + 223) / 224 ∧
      0 < paramInt L 412 .w32
  hklen_unpaged : paramInt L 376 .w64 = 0 →
      0 < paramInt L 96 .w32 ∧
      paramInt L 96 .w32 + 223 < 2147483648
  hfd_bnp     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 412 .w32 →
      (if paramInt L 412 .w32 = 1 then n else (n * paramInt L 416 .w32 / 2 ^ 32) / 2 ^ (paramInt L 420 .w32).toNat) =
        n / paramInt L 412 .w32
  htmaO       : ∃ m s0 s1 s2 s3 pO st0 st2 st3 st4,
      TMap5FactsW L .w16 1984 sz.Dv (paramInt L 1608 .w32).toNat (sz.Hk * sz.G) sz.B 1 m s0 s1 s2 s3 ∧
      MemRead.intAt? L.param 1600 .w64 = some pO ∧
      MemRead.intAt? L.param 1632 .w64 = some st0 ∧
      MemRead.intAt? L.param 1640 .w64 = some st2 ∧
      MemRead.intAt? L.param 1648 .w64 = some st3 ∧
      MemRead.intAt? L.param 1656 .w64 = some st4 ∧
      (m.base : ℤ) = pO ∧
      (s0 : ℤ) / 2 = signedBits .w64 st0 ∧
      (s1 : ℤ) / 2 = signedBits .w64 st2 ∧
      (s2 : ℤ) / 2 = signedBits .w64 st3 ∧
      (s3 : ℤ) / 2 = signedBits .w64 st4

private theorem eval_param_s32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {v : ℤ}
    (hb : binding name = some (.param ptxParam0.name off (.int .w32 true)))
    (hint : MemRead.intAt? L.param off .w32 = some v) :
    eval binding params L M₀ (.var name) = some (.int (signedBits .w32 v)) := by
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind,
    Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth,
    Spec.Lowering.load_bind_decode_int, hint, Option.map_some, ite_true]

private theorem eval_param_u32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {v : ℤ}
    (hb : binding name = some (.param ptxParam0.name off (.int .w32 false)))
    (hint : MemRead.intAt? L.param off .w32 = some v) :
    eval binding params L M₀ (.var name) = some (.int v) := by
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind,
    Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth,
    Spec.Lowering.load_bind_decode_int, hint, Option.map_some, Bool.false_eq_true]

private theorem eval_param_s64 {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {v : ℤ}
    (hb : binding name = some (.param ptxParam0.name off (.int .w64 true)))
    (hint : MemRead.intAt? L.param off .w64 = some v) :
    eval binding params L M₀ (.var name) = some (.int (signedBits .w64 v)) := by
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind,
    Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth,
    Spec.Lowering.load_bind_decode_int, hint, Option.map_some, ite_true]

private theorem eval_param_ptr {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M₀ : μ} {name : String} {off : Nat} {ty : SrcType} {v : ℤ}
    (hb : binding name = some (.param ptxParam0.name off (.pointer ty)))
    (hint : MemRead.intAt? L.param off .w64 = some v) :
    eval binding params L M₀ (.var name) = some (.pointer v ty) := by
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Option.bind_eq_bind, Option.bind_some,
    Spec.Lowering.read_eq, Option.bind_eq_bind, Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    hint, Option.map_some]

private theorem signedBits_w32_nonneg_lt {v : ℤ}
    (h0 : 0 ≤ v) (hlt : v < 2 ^ Width.w32.bits) (hnn : 0 ≤ signedBits .w32 v) :
    v < 2 ^ 31 ∧ signedBits .w32 v = v := by
  simp only [signedBits, Width.bits] at hnn hlt ⊢
  split_ifs at hnn ⊢ <;> omega

private theorem eval_add_ints {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M : μ} {a b : Layout.Expr} {x y : ℤ}
    (ha : eval binding params L M a = some (.int x))
    (hb : eval binding params L M b = some (.int y)) :
    eval binding params L M (.add a b) = some (.int (x + y)) := by
  rw [Spec.Lowering.eval, ha, hb]; rfl

private theorem eval_sub_ints {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M : μ} {a b : Layout.Expr} {x y : ℤ}
    (ha : eval binding params L M a = some (.int x))
    (hb : eval binding params L M b = some (.int y)) :
    eval binding params L M (.sub a b) = some (.int (x - y)) := by
  rw [Spec.Lowering.eval, ha, hb]; rfl

private theorem eval_mul_ints {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M : μ} {a b : Layout.Expr} {x y : ℤ}
    (ha : eval binding params L M a = some (.int x))
    (hb : eval binding params L M b = some (.int y)) :
    eval binding params L M (.mul a b) = some (.int (x * y)) := by
  rw [Spec.Lowering.eval, ha, hb]; rfl

private theorem eval_div_ints {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M : μ} {a b : Layout.Expr} {x y : ℤ}
    (ha : eval binding params L M a = some (.int x))
    (hb : eval binding params L M b = some (.int y)) (hy : y ≠ 0) :
    eval binding params L M (.div a b) = some (.int (x.tdiv y)) := by
  rw [Spec.Lowering.eval, ha, hb]
  simp only [Spec.Lowering.intOp, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    SrcValue.toInt, Option.some.injEq, hy, ite_false]

private theorem eval_lit_int {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M : μ} {z : ℤ} :
    eval binding params L M (.lit z) = some (.int z) := rfl

private theorem eval_param_s32_some {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {a : ℤ}
    (hb : binding name = some (.param ptxParam0.name off (.int .w32 true)))
    (h : (eval binding params L M₀ (.var name)).bind SrcValue.toInt = some a) :
    ∃ r, MemRead.intAt? L.param off .w32 = some r ∧ signedBits .w32 r = a := by
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind,
    Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth,
    Spec.Lowering.load_bind_decode_int, ite_true] at h
  cases hc : MemRead.intAt? L.param off .w32 with
  | none => simp [hc] at h
  | some r => simp [hc, SrcValue.toInt] at h; exact ⟨r, rfl, h⟩

private theorem eval_param_ptr_some {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {ty : SrcType} {a : ℤ}
    (hb : binding name = some (.param ptxParam0.name off (.pointer ty)))
    (h : (eval binding params L M₀ (.var name)).bind SrcValue.toInt = some a) :
    MemRead.intAt? L.param off .w64 = some a := by
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind,
    Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth,
    Spec.Lowering.load_bind_decode_pointer] at h
  cases hc : MemRead.intAt? L.param off .w64 with
  | none => simp [hc] at h
  | some v => simp [hc, SrcValue.toInt] at h; subst h; rfl

private theorem eval_var_eq_zero_ptr {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {ty : SrcType}
    (hb : binding name = some (.param ptxParam0.name off (.pointer ty)))
    (h : EvalTrue binding params L M₀ (.eq (.var name) 0)) :
    MemRead.intAt? L.param off .w64 = some 0 := by
  obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int h
  simp only [Spec.Lowering.eval, Spec.Layout.Expr.ofNat_eq, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
  subst ha2
  exact eval_param_ptr_some hb ha1

private theorem eval_tmap_dim {L : Launch 𝕜} {M₀ : Mem 𝕜} {full : String} {idx : Nat} {k : ℤ} {m : TensorMap}
    (hm : L.tmaps 1984 = some m)
    (hfull : (Layout.Expr.get (Layout.Expr.var "epilogue.tma_store_O.dim") (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.tensorMap ptxParam0.name 1984 (.dim idx) (.int .w32 false))) :
    eval binding params L M₀ ((Layout.Expr.var "epilogue.tma_store_O.dim").get (Layout.Expr.lit k)) =
      (m.dims[idx]?).map (fun x : ℕ => SrcValue.int (x : ℤ)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var "epilogue.tma_store_O.dim").get (Layout.Expr.lit k)) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  simp only [srcVar, hb, hp0_find, hp0_off, Nat.zero_add, hm, Option.bind_eq_bind, Option.bind_some,
    Option.map_eq_map, ite_true]
  cases m.dims[idx]? <;> rfl

private theorem eval_tmap_stride {L : Launch 𝕜} {M₀ : Mem 𝕜} {full : String} {idx : Nat} {k : ℤ} {m : TensorMap}
    (hm : L.tmaps 1984 = some m)
    (hfull : (Layout.Expr.get (Layout.Expr.var "epilogue.tma_store_O.stride") (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.tensorMap ptxParam0.name 1984 (.stride idx 2) (.int .w64 true))) :
    eval binding params L M₀ ((Layout.Expr.var "epilogue.tma_store_O.stride").get (Layout.Expr.lit k)) =
      (m.strides[idx]?).map (fun x : ℕ => SrcValue.int ((x / 2 : ℕ) : ℤ)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var "epilogue.tma_store_O.stride").get (Layout.Expr.lit k)) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  simp only [srcVar, hb, hp0_find, hp0_off, Nat.zero_add, hm, Option.bind_eq_bind, Option.bind_some,
    Option.map_eq_map, ite_true]
  cases m.strides[idx]? <;> rfl

private theorem eval_get_param_s32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {arr full : String} {k : ℤ} {off : Nat} {v : ℤ}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.param ptxParam0.name off (.int .w32 true)))
    (hint : MemRead.intAt? L.param off .w32 = some v) :
    eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      some (.int (signedBits .w32 v)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind, Option.bind_some,
    hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    hint, Option.map_some, ite_true]

private theorem eval_get_param_s64 {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M₀ : μ} {arr full : String} {k : ℤ} {off : Nat} {v : ℤ}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.param ptxParam0.name off (.int .w64 true)))
    (hint : MemRead.intAt? L.param off .w64 = some v) :
    eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      some (.int (signedBits .w64 v)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind, Option.bind_some,
    hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    hint, Option.map_some, ite_true]

private theorem eval_get_s32_some {L : Launch 𝕜} {M₀ : Mem 𝕜} {arr full : String} {k : ℤ} {off : Nat}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.param ptxParam0.name off (.int .w32 true)))
    {a : ℤ} (h : (eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k))).bind SrcValue.toInt = some a) :
    ∃ r, MemRead.intAt? L.param off .w32 = some r ∧ signedBits .w32 r = a := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget] at h
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind, Option.bind_some,
    hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int] at h
  cases hc : MemRead.intAt? L.param off .w32 with
  | none => simp [hc] at h
  | some r => simp [hc, SrcValue.toInt] at h; exact ⟨r, rfl, h⟩

private theorem eval_get_s64_some {L : Launch 𝕜} {M₀ : Mem 𝕜} {arr full : String} {k : ℤ} {off : Nat}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.param ptxParam0.name off (.int .w64 true)))
    {a : ℤ} (h : (eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k))).bind SrcValue.toInt = some a) :
    ∃ r, MemRead.intAt? L.param off .w64 = some r ∧ signedBits .w64 r = a := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget] at h
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind, Option.bind_some,
    hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int] at h
  cases hc : MemRead.intAt? L.param off .w64 with
  | none => simp [hc] at h
  | some r => simp [hc, SrcValue.toInt] at h; exact ⟨r, rfl, h⟩

private theorem eval_compile_int {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {z : ℤ}
    (hb : binding name = some (.compileTime z)) :
    (eval binding params L M₀ (.var name)).bind SrcValue.toInt = some z := by
  simp only [Spec.Lowering.eval, srcVar, hb, Option.bind_some, SrcValue.toInt]

private theorem eval_get_compile {L : Launch 𝕜} {M₀ : Mem 𝕜} {arr full : String} {k : ℤ} {z : ℤ}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.compileTime z)) :
    eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) = some (.int z) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]; simp only [srcVar, hb]

private theorem eval_ne_real_and {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} {r : ExtReal 𝕜} :
    eval binding params L M₀ (.and a b) ≠ some (.real r) := by
  dsimp only [Spec.Lowering.eval]
  cases ha : eval binding params L M₀ a with
  | none => simp
  | some va =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases hta : va.toInt with
    | none => simp [hta]
    | some za =>
      simp only [hta, Option.bind_some]
      split_ifs
      · simp
      · cases hb : eval binding params L M₀ b with
        | none => simp
        | some vb =>
          simp only [Option.bind_some]
          cases htb : vb.toInt <;> simp [htb]

private theorem eval_ne_real_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} {r : ExtReal 𝕜} :
    eval binding params L M₀ (.eq a b) ≠ some (.real r) := by
  dsimp only [Spec.Lowering.eval, Spec.Lowering.intOp]
  cases ha : eval binding params L M₀ a with
  | none => simp
  | some va =>
    cases hb : eval binding params L M₀ b with
    | none => simp
    | some vb =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases hta : va.toInt <;> cases htb : vb.toInt <;> simp [hta, htb]

private theorem eval_ne_real_le {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} {r : ExtReal 𝕜} :
    eval binding params L M₀ (.le a b) ≠ some (.real r) := by
  dsimp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp]
  cases ha : eval binding params L M₀ a with
  | none => simp
  | some va =>
    cases hb : eval binding params L M₀ b with
    | none => simp
    | some vb =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases hta : va.toInt <;> cases htb : vb.toInt <;>
        cases hra : va.toReal? <;> cases hrb : vb.toReal? <;> simp [hta, htb, hra, hrb]

private theorem eval_ne_real_lt {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} {r : ExtReal 𝕜} :
    eval binding params L M₀ (.lt a b) ≠ some (.real r) := by
  dsimp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp]
  cases ha : eval binding params L M₀ a with
  | none => simp
  | some va =>
    cases hb : eval binding params L M₀ b with
    | none => simp
    | some vb =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases hta : va.toInt <;> cases htb : vb.toInt <;>
        cases hra : va.toReal? <;> cases hrb : vb.toReal? <;> simp [hta, htb, hra, hrb]

private theorem eval_ne_real_lit {L : Launch 𝕜} {M₀ : Mem 𝕜} {z : ℤ} {r : ExtReal 𝕜} :
    eval binding params L M₀ (.lit z) ≠ some (.real r) := by
  simp [Spec.Lowering.eval]

private theorem eval_ne_real_ite {L : Launch 𝕜} {M₀ : Mem 𝕜} {c a b : Layout.Expr}
    (ha : ∀ r : ExtReal 𝕜, eval binding params L M₀ a ≠ some (.real r))
    (hb : ∀ r : ExtReal 𝕜, eval binding params L M₀ b ≠ some (.real r)) :
    ∀ r : ExtReal 𝕜, eval binding params L M₀ (.ite c a b) ≠ some (.real r) := by
  intro r
  dsimp only [Spec.Lowering.eval]
  cases hc : eval binding params L M₀ c with
  | none => exact hb r
  | some vc =>
    cases vc with
    | str s =>
      simp only
      split_ifs
      · exact hb r
      · exact ha r
    | int z =>
      simp only [SrcValue.toInt, Option.bind_eq_bind, Option.bind_some]
      split_ifs
      · exact ha r
      · exact hb r
    | pointer z ty =>
      simp only [SrcValue.toInt, Option.bind_eq_bind, Option.bind_some]
      split_ifs
      · exact ha r
      · exact hb r
    | real x =>
      simp [SrcValue.toInt]

private theorem eval_ne_real_param_s32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat}
    (hb : binding name = some (.param ptxParam0.name off (.int .w32 true))) :
    ∀ r : ExtReal 𝕜, eval binding params L M₀ (.var name) ≠ some (.real r) := by
  intro r
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind,
    Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth,
    Spec.Lowering.load_bind_decode_int]
  cases MemRead.intAt? L.param off .w32 <;> simp

private theorem eval_ne_real_get_s32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {arr full : String} {k : ℤ} {off : Nat}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.param ptxParam0.name off (.int .w32 true))) :
    ∀ r : ExtReal 𝕜, eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) ≠ some (.real r) := by
  intro r
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind, Option.bind_some,
    hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int]
  cases MemRead.intAt? L.param off .w32 <;> simp

private theorem eval_int_of_or_real {L : Launch 𝕜} {M₀ : Mem 𝕜} {e : Layout.Expr} {z : ℤ} {P : ExtReal 𝕜 → Prop}
    (h : eval binding params L M₀ e = some (.int z) ∨ ∃ r : ExtReal 𝕜, eval binding params L M₀ e = some (.real r) ∧ P r)
    (hne : ∀ r : ExtReal 𝕜, eval binding params L M₀ e ≠ some (.real r)) :
    eval binding params L M₀ e = some (.int z) :=
  h.elim id (fun ⟨r, hr, _⟩ => absurd hr (hne r))

private theorem holds_et {L : Launch 𝕜} {M₀ : Mem 𝕜} {e : Layout.Expr} {P : ExtReal 𝕜 → Prop}
    (h : eval binding params L M₀ e = some (.int 1) ∨ ∃ r : ExtReal 𝕜, eval binding params L M₀ e = some (.real r) ∧ P r)
    (hne : ∀ r : ExtReal 𝕜, eval binding params L M₀ e ≠ some (.real r)) :
    EvalTrue binding params L M₀ e :=
  evalTrue_of_eq_one (eval_int_of_or_real h hne)

theorem extract_fwd_ctx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k sz.seqlen_knew sz.numSplits}
    {i_in : BatchFwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.Ro sz.R2 sz.seqlen_q sz.seqlen_k sz.seqlen_knew sz.numSplits}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L) (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀) :
    FwdCtx L M₀ sz := by
  have isIntParam_w_guard : ∀ (off : Nat) (w : Width) (k : Nat) (wr : WriteEventSummary),
      summary.writes[k]? = some wr → usesParamAsInt off w true wr.guard = true → summary.isIntParam off w = true := by
    intro off w k wr hget h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]; left; left; right
    rw [List.any_eq_true]; exact ⟨wr, List.mem_of_getElem? hget, by simp [h]⟩
  have isIntParam_w_addr : ∀ (off : Nat) (w : Width) (k : Nat) (wr : WriteEventSummary),
      summary.writes[k]? = some wr → usesParamAsInt off w true wr.addr = true → summary.isIntParam off w = true := by
    intro off w k wr hget h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]; left; left; right
    rw [List.any_eq_true]; exact ⟨wr, List.mem_of_getElem? hget, by simp [h]⟩
  have isIntParam_w_idx : ∀ (off : Nat) (w : Width) (k j : Nat) (wr : WriteEventSummary) (t : SymTerm),
      summary.writes[k]? = some wr → wr.elem.indices[j]? = some t → usesParamAsInt off w true t = true → summary.isIntParam off w = true := by
    intro off w k j wr t hget htg h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]; left; left; right
    rw [List.any_eq_true]
    refine ⟨wr, List.mem_of_getElem? hget, ?_⟩
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]; left; right
    rw [List.any_eq_true]; exact ⟨t, List.mem_of_getElem? htg, h⟩
  have isIntParam_r_addr : ∀ (off : Nat) (w : Width) (k : Nat) (r : ReadEventSummary),
      summary.reads[k]? = some r → usesParamAsInt off w true r.addr = true → summary.isIntParam off w = true := by
    intro off w k r hget h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]; left; left; left
    rw [List.any_eq_true]; exact ⟨r, List.mem_of_getElem? hget, by simp [h]⟩
  have isIntParam_cut_rv : ∀ (off : Nat) (w : Width) (k j : Nat) (cl : CutLineSummary) (t : SymTerm),
      summary.cutLines[k]? = some cl → cl.rawVals[j]? = some t → usesParamAsInt off w true t = true → summary.isIntParam off w = true := by
    intro off w k j cl t hget htg h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true]; left; right
    rw [List.any_eq_true]
    refine ⟨cl, List.mem_of_getElem? hget, ?_⟩
    rw [Bool.or_eq_true, Bool.or_eq_true]; left; right
    rw [List.any_eq_true]; exact ⟨t, List.mem_of_getElem? htg, h⟩
  have isIntParam_cf : ∀ (off : Nat) (w : Width) (k : Nat) (t : SymTerm),
      summary.cutFacts[k]? = some t → usesParamAsInt off w true t = true → summary.isIntParam off w = true := by
    intro off w k t hget h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true]; right
    rw [List.any_eq_true]; exact ⟨t, List.mem_of_getElem? hget, h⟩
  have hpOf : ∀ off w (i : Nat), summary.params[i]? = some (off, w) → summary.isIntParam off w = true →
      MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
      MemRead.intAt? L.param off w = some (paramInt L off w) ∧
      0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
    intro off w i hmem hint
    rcases hL.2.2.2.2.2 (off, w) (List.mem_of_getElem? hmem) with ⟨hfit, h0, hlt⟩ | ⟨hni, _⟩
    · exact ⟨load_param_of_fits hfit, intAt?_param hfit, h0, hlt⟩
    · exact absurd (hint.symm.trans hni) (by decide)
  have p20   := hpOf 20   .w32 58 rfl (isIntParam_cf 20 .w32 5 _ rfl (by decide))
  have p96   := hpOf 96   .w32 5  rfl (isIntParam_cut_rv 96  .w32 2 0 _ _ rfl rfl (by decide))
  have p376  := hpOf 376  .w64 2  rfl (isIntParam_cut_rv 376 .w64 2 0 _ _ rfl rfl (by decide))
  have p388  := hpOf 388  .w32 4  rfl (isIntParam_cut_rv 388 .w32 2 0 _ _ rfl rfl (by decide))
  have p412  := hpOf 412  .w32 18 rfl (isIntParam_cut_rv 412 .w32 4 0 _ _ rfl rfl (by decide))
  have p416  := hpOf 416  .w32 19 rfl (isIntParam_cut_rv 416 .w32 4 0 _ _ rfl rfl (by decide))
  have p420  := hpOf 420  .w32 20 rfl (isIntParam_cut_rv 420 .w32 4 0 _ _ rfl rfl (by decide))
  have p1608 := hpOf 1608 .w32 21 rfl (isIntParam_w_guard 1608 .w32 0 _ rfl (by decide))
  have p1656 := hpOf 1656 .w64 25 rfl (isIntParam_w_idx 1656 .w64 12 4 _ _ rfl rfl (by decide))
  have p1792 := hpOf 1792 .w64 22 rfl (isIntParam_w_addr 1792 .w64 0 _ rfl (by decide))
  have p1840 := hpOf 1840 .w64 24 rfl (isIntParam_w_addr 1840 .w64 0 _ rfl (by decide))
  have p1848 := hpOf 1848 .w64 23 rfl (isIntParam_w_addr 1848 .w64 0 _ rfl (by decide))
  have p2276 := hpOf 2276 .w32 0  rfl (isIntParam_w_guard 2276 .w32 0 _ rfl (by decide))
  have p2280 := hpOf 2280 .w32 53 rfl (isIntParam_cut_rv 2280 .w32 0 0 _ _ rfl rfl (by decide))
  have p2284 := hpOf 2284 .w32 54 rfl (isIntParam_cut_rv 2284 .w32 0 0 _ _ rfl rfl (by decide))
  have p2288 := hpOf 2288 .w32 55 rfl (isIntParam_cut_rv 2288 .w32 0 0 _ _ rfl rfl (by decide))
  have p2292 := hpOf 2292 .w32 52 rfl (isIntParam_cut_rv 2292 .w32 0 0 _ _ rfl rfl (by decide))
  have p2296 := hpOf 2296 .w32 56 rfl (isIntParam_cut_rv 2296 .w32 0 0 _ _ rfl rfl (by decide))
  have p2300 := hpOf 2300 .w32 57 rfl (isIntParam_cut_rv 2300 .w32 0 0 _ _ rfl rfl (by decide))
  have hdescs : DescsLaid params binding tensorDescs L := hSp.2.2.2.1
  have hlower := hpre.2
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnFwdSm90_spec, Spec.Lowering.lower] at hlower
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_h0, _h1, hv_seqq, _h3, hv_seqknew, hv_nsplits, _h6, _h7, _h8, _h9,
    _h10, _h11, _h12, _h13, _h14, _h15, _h16, _h17, _h18, _h19,
    _h20, _h21, _h22, _h23, hv_B, hv_H, _h26, _h27, hv_D, hv_Dv,
    _h30, _h31, _h32, _h33, _h34, _h35, _h36, _h37, _h38, _h39,
    _h40, hv_k_nn, hv_klen, hv_dle, hv_shO, _h45, _h46, _h47, _h48, hv_tmaO,
    hv_strLSE, hv_packed, hv_divs, _h53, _h54, _h55, hv_fd_bnp, _h57, _h58, hv_varlen,
    _h60, _h61, hv_split1, _h63, _h64, hv_hw, hv_sched, _h67, _h68, _h69,
    hv_fd_sched, hv_sched_ovf, _h72, hv_grid, _h74⟩
  clear _h0 _h1 _h3 _h6 _h7 _h8 _h9 _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19
    _h20 _h21 _h22 _h23 _h26 _h27 _h30 _h31 _h32 _h33 _h34 _h35 _h36 _h37 _h38 _h39
    _h40 _h45 _h46 _h47 _h48 _h53 _h54 _h55 _h57 _h58 _h60 _h61 _h63 _h64 _h67 _h68 _h69 _h72 _h74
  dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape] at hv_seqq hv_seqknew hv_nsplits
  simp only [Spec.Lowering.Tolerance.holds_none, Spec.Shape.forall_index_scalar,
    Spec.Shape.forall_index_dim, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true,
    Spec.Lowering.absent_nat, Spec.Lowering.absent_bool, Bool.false_eq_true, ite_false, ite_true,
    Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.srcValue_nat, Spec.Lowering.srcValue_bool,
    Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
    Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.div_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    at hv_seqq hv_seqknew hv_nsplits hv_B hv_H hv_D hv_Dv hv_k_nn hv_klen hv_dle hv_shO
       hv_tmaO hv_strLSE hv_packed hv_divs hv_fd_bnp hv_varlen hv_split1 hv_hw hv_sched
       hv_fd_sched hv_sched_ovf hv_grid
  dsimp only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Layout.Expr.ofExtents]
    at hv_seqq hv_seqknew hv_nsplits hv_B hv_H hv_D hv_Dv hv_k_nn hv_klen hv_dle hv_shO
       hv_tmaO hv_strLSE hv_packed hv_divs hv_fd_bnp hv_varlen hv_split1 hv_hw hv_sched
       hv_fd_sched hv_sched_ovf hv_grid
  have hVarlen0 : (eval binding params L M₀ (.var "Varlen")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have hSplit0  : (eval binding params L M₀ (.var "Split")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have hPack0   : (eval binding params L M₀ (.var "PackGQA")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have hApp0    : (eval binding params L M₀ (.var "AppendKV")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have hCaus0   : (eval binding params L M₀ (.var "Is_causal")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have hLoc0    : (eval binding params L M₀ (.var "Is_local")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have hKbm128  : (eval binding params L M₀ (.var "kBlockM")).bind SrcValue.toInt = some 128 := eval_compile_int rfl
  have ev_Cs0 : eval binding params L M₀ ((Layout.Expr.var "CollectiveMainloop.ClusterShape").get (.lit 0)) = some (.int 1) :=
    eval_get_compile (arr := "CollectiveMainloop.ClusterShape") (full := "CollectiveMainloop.ClusterShape[0]") (k := 0) rfl rfl
  have ev_Tile1 : eval binding params L M₀ ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK").get (.lit 1)) = some (.int 224) :=
    eval_get_compile (arr := "CollectiveMainloop.TileShape_MNK") (full := "CollectiveMainloop.TileShape_MNK[1]") (k := 1) rfl rfl
  have ev_Tile2 : eval binding params L M₀ ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK").get (.lit 2)) = some (.int 128) :=
    eval_get_compile (arr := "CollectiveMainloop.TileShape_MNK") (full := "CollectiveMainloop.TileShape_MNK[2]") (k := 2) rfl rfl
  have hTile2_128 : (eval binding params L M₀ ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK").get (.lit 2))).bind SrcValue.toInt = some 128 := by
    rw [ev_Tile2]; rfl
  have hHdv_128 : (eval binding params L M₀ (.var "CollectiveMainloop.kHeadDimV")).bind SrcValue.toInt = some 128 := eval_compile_int rfl
  have hNsd0 : (eval binding params L M₀ (.var "scheduler.num_splits_dynamic_ptr")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  -- Helper: `eval ... (.ite c e1 e2)` when `c` evaluates to 0 or nonzero
  have eval_ite_false : ∀ {c e1 e2 : Layout.Expr},
      (eval binding params L M₀ c).bind SrcValue.toInt = some 0 →
      eval binding params L M₀ (.ite c e1 e2) = eval binding params L M₀ e2 := by
    intro c e1 e2 hc
    dsimp only [Spec.Lowering.eval]
    cases h1 : eval binding params L M₀ c with
    | none => simp [h1] at hc
    | some vc =>
      rw [h1] at hc; cases vc <;> simp [SrcValue.toInt] at hc
      · subst hc; simp [SrcValue.toInt]
      · subst hc; simp [SrcValue.toInt]
  have eval_ite_true : ∀ {c e1 e2 : Layout.Expr} {v : ℤ},
      (eval binding params L M₀ c).bind SrcValue.toInt = some v → v ≠ 0 →
      eval binding params L M₀ (.ite c e1 e2) = eval binding params L M₀ e1 := by
    intro c e1 e2 v hc hv
    dsimp only [Spec.Lowering.eval]
    cases h1 : eval binding params L M₀ c with
    | none => simp [h1] at hc
    | some vc =>
      rw [h1] at hc; cases vc <;> simp [SrcValue.toInt] at hc
      · subst hc; simp [SrcValue.toInt, hv]
      · subst hc; simp [SrcValue.toInt, hv]
  -- Basic param evaluations
  have ev_Q3 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (.lit 3)) =
      some (.int (signedBits .w32 (paramInt L 20 .w32))) :=
    eval_get_param_s32 (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[3]") (k := 3) (off := 20) rfl rfl p20.2.1
  have ev_O0 : eval binding params L M₀ ((Layout.Expr.var "epilogue.shape_O").get (.lit 0)) =
      some (.int (signedBits .w32 (paramInt L 1608 .w32))) :=
    eval_get_param_s32 (arr := "epilogue.shape_O") (full := "epilogue.shape_O[0]") (k := 0) (off := 1608) rfl rfl p1608.2.1
  have ev_K0 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)) =
      some (.int (signedBits .w32 (paramInt L 96 .w32))) :=
    eval_get_param_s32 (arr := "mainloop.shape_K") (full := "mainloop.shape_K[0]") (k := 0) (off := 96) rfl rfl p96.2.1
  have ev_pt1 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_pagetable").get (.lit 1)) =
      some (.int (signedBits .w32 (paramInt L 388 .w32))) :=
    eval_get_param_s32 (arr := "mainloop.shape_pagetable") (full := "mainloop.shape_pagetable[1]") (k := 1) (off := 388) rfl rfl p388.2.1
  have ev_p376 : eval binding params L M₀ (.var "mainloop.ptr_pagetable") =
      some (.pointer (paramInt L 376 .w64) (.int .w32 true)) :=
    eval_param_ptr (name := "mainloop.ptr_pagetable") (off := 376) rfl p376.2.1
  have ev_p412 : eval binding params L M₀ (.var "mainloop.blockN_per_page_size_divmod.divisor") =
      some (.int (signedBits .w32 (paramInt L 412 .w32))) :=
    eval_param_s32 (name := "mainloop.blockN_per_page_size_divmod.divisor") (off := 412) rfl p412.2.1
  have ev_p416 : eval binding params L M₀ (.var "mainloop.blockN_per_page_size_divmod.multiplier") =
      some (.int (paramInt L 416 .w32)) :=
    eval_param_u32 (name := "mainloop.blockN_per_page_size_divmod.multiplier") (off := 416) rfl p416.2.1
  have ev_p420 : eval binding params L M₀ (.var "mainloop.blockN_per_page_size_divmod.shift_right") =
      some (.int (paramInt L 420 .w32)) :=
    eval_param_u32 (name := "mainloop.blockN_per_page_size_divmod.shift_right") (off := 420) rfl p420.2.1
  have ev_p2276 : eval binding params L M₀ (.var "scheduler.total_blocks") =
      some (.int (signedBits .w32 (paramInt L 2276 .w32))) :=
    eval_param_s32 (name := "scheduler.total_blocks") (off := 2276) rfl p2276.2.1
  have ev_p2280 : eval binding params L M₀ (.var "scheduler.m_block_divmod.divisor") =
      some (.int (signedBits .w32 (paramInt L 2280 .w32))) :=
    eval_param_s32 (name := "scheduler.m_block_divmod.divisor") (off := 2280) rfl p2280.2.1
  have ev_p2284 : eval binding params L M₀ (.var "scheduler.m_block_divmod.multiplier") =
      some (.int (paramInt L 2284 .w32)) :=
    eval_param_u32 (name := "scheduler.m_block_divmod.multiplier") (off := 2284) rfl p2284.2.1
  have ev_p2288 : eval binding params L M₀ (.var "scheduler.m_block_divmod.shift_right") =
      some (.int (paramInt L 2288 .w32)) :=
    eval_param_u32 (name := "scheduler.m_block_divmod.shift_right") (off := 2288) rfl p2288.2.1
  have ev_p2292 : eval binding params L M₀ (.var "scheduler.head_divmod.divisor") =
      some (.int (signedBits .w32 (paramInt L 2292 .w32))) :=
    eval_param_s32 (name := "scheduler.head_divmod.divisor") (off := 2292) rfl p2292.2.1
  have ev_p2296 : eval binding params L M₀ (.var "scheduler.head_divmod.multiplier") =
      some (.int (paramInt L 2296 .w32)) :=
    eval_param_u32 (name := "scheduler.head_divmod.multiplier") (off := 2296) rfl p2296.2.1
  have ev_p2300 : eval binding params L M₀ (.var "scheduler.head_divmod.shift_right") =
      some (.int (paramInt L 2300 .w32)) :=
    eval_param_u32 (name := "scheduler.head_divmod.shift_right") (off := 2300) rfl p2300.2.1
  -- 1. Sizes B, H, D, Dv
  have hB_s : signedBits .w32 (paramInt L 20 .w32) = (sz.B : ℤ) := by
    rw [eval_ite_false hVarlen0, ev_Q3] at hv_B
    simp only [Option.some.injEq, SrcValue.int.injEq, reduceCtorEq, false_and, exists_false, or_false] at hv_B
    exact hv_B
  have hB_r_sb := signedBits_w32_nonneg_lt p20.2.2.1 p20.2.2.2 (by omega)
  have hB_r : 0 ≤ paramInt L 20 .w32 ∧ paramInt L 20 .w32 < 2 ^ 31 := ⟨p20.2.2.1, hB_r_sb.1⟩
  have hB_eq : (sz.B : ℤ) = paramInt L 20 .w32 := by omega
  have ev_Q2 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (.lit 2)) = some (.int (sz.Hk * sz.G : ℤ)) := by
    have h := eval_int_of_or_real hv_H (eval_ne_real_get_s32 (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[2]") (k := 2) (off := 16) rfl rfl)
    simpa only [Nat.cast_mul] using h
  have ev_Q1 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (.lit 1)) = some (.int (sz.D : ℤ)) :=
    eval_int_of_or_real hv_D (eval_ne_real_get_s32 (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[1]") (k := 1) (off := 12) rfl rfl)
  have ev_Dv : eval binding params L M₀ (.var "mainloop.headdim_v") = some (.int (sz.Dv : ℤ)) :=
    eval_int_of_or_real hv_Dv (eval_ne_real_param_s32 (name := "mainloop.headdim_v") (off := 144) rfl)
  -- 2. D ≤ 128 and Dv ≤ 128
  have hdle_et : EvalTrue binding params L M₀ _ := holds_et hv_dle (fun _ => eval_ne_real_and)
  have hD_le : sz.D ≤ 128 := by
    obtain ⟨h1, _⟩ := evalTrue_and hdle_et
    have hlt := evalTrue_le_of_ints (by rw [ev_Q1]; rfl) hTile2_128 h1
    omega
  have hDv_le : sz.Dv ≤ 128 := by
    obtain ⟨_, h2⟩ := evalTrue_and hdle_et
    have hlt := evalTrue_le_of_ints (by rw [ev_Dv]; rfl) hHdv_128 h2
    omega
  -- 3. cu_seqlens_q = 0, seqused_q = 0, num_splits = 1
  have hvarlen_et := evalTrue_ite_false hVarlen0 (holds_et hv_varlen (eval_ne_real_ite (fun _ => eval_ne_real_lit) (fun _ => eval_ne_real_and)))
  obtain ⟨hcuq_et, hrest1⟩ := evalTrue_and hvarlen_et
  obtain ⟨_, hrest2⟩ := evalTrue_and hrest1
  obtain ⟨hseqused_et, _⟩ := evalTrue_and hrest2
  have hcuq_0 : MemRead.intAt? L.param 1536 .w64 = some 0 :=
    eval_var_eq_zero_ptr (name := "mainloop.cu_seqlens_q") (off := 1536) rfl hcuq_et
  have hseqused_0 : MemRead.intAt? L.param 1560 .w64 = some 0 :=
    eval_var_eq_zero_ptr (name := "mainloop.seqused_q") (off := 1560) rfl hseqused_et
  have hcuq_ev0 : (eval binding params L M₀ (.var "mainloop.cu_seqlens_q")).bind SrcValue.toInt = some 0 := by
    rw [eval_param_ptr (name := "mainloop.cu_seqlens_q") (off := 1536) rfl hcuq_0]; rfl
  have hseqused_ev0 : (eval binding params L M₀ (.var "mainloop.seqused_q")).bind SrcValue.toInt = some 0 := by
    rw [eval_param_ptr (name := "mainloop.seqused_q") (off := 1560) rfl hseqused_0]; rfl
  have hnsplits_p1 : ∃ r, MemRead.intAt? L.param 1520 .w32 = some r ∧ signedBits .w32 r = 1 := by
    have hsp := evalTrue_ite_false hSplit0 (holds_et hv_split1 (eval_ne_real_ite (fun _ => eval_ne_real_lt) (fun _ => eval_ne_real_eq)))
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hsp
    simp only [Spec.Lowering.eval, Spec.Layout.Expr.ofNat_eq, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    subst ha2
    exact eval_param_s32_some (name := "mainloop.num_splits") (off := 1520) rfl ha1
  have ev_nsplits : eval binding params L M₀ (.var "mainloop.num_splits") = some (.int 1) := by
    obtain ⟨r, hr, hs⟩ := hnsplits_p1
    rw [eval_param_s32 (name := "mainloop.num_splits") (off := 1520) rfl hr, hs]
  -- 4. seqlen_knew = 0, numSplits = 1
  have hseqknew_z : ∀ b : Fin sz.B, sz.seqlen_knew b = 0 := by
    intro b
    have hb := hv_seqknew ⟨b, ()⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil, Nat.cast_zero] at hb
    rw [eval_ite_false hApp0] at hb
    simp only [Spec.Lowering.eval, Option.some.injEq, SrcValue.int.injEq, reduceCtorEq, false_and, exists_false, or_false] at hb
    omega
  have hnsplits_1 : ∀ b : Fin sz.B, sz.numSplits b = 1 := by
    intro b
    have hb := hv_nsplits ⟨b, ()⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil, Nat.cast_zero] at hb
    rw [eval_ite_false hNsd0, ev_nsplits] at hb
    simp only [Option.some.injEq, SrcValue.int.injEq, reduceCtorEq, false_and, exists_false, or_false] at hb
    omega
  -- 5. shape_O = (shape_Q[0], headdim_v, shape_Q[2], shape_Q[3], num_splits)
  obtain ⟨hshO0, hshO_r1⟩ := evalTrue_and (holds_et hv_shO (fun _ => eval_ne_real_and))
  obtain ⟨hshO1, hshO_r2⟩ := evalTrue_and hshO_r1
  obtain ⟨hshO2, hshO_r3⟩ := evalTrue_and hshO_r2
  obtain ⟨hshO3, hshO4⟩ := evalTrue_and hshO_r3
  have ev_Q0_eq_O0 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (.lit 0)) =
      some (.int (signedBits .w32 (paramInt L 1608 .w32))) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hshO0
    rw [ev_O0] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
    subst ha1
    obtain ⟨r, hr, hs⟩ := eval_get_s32_some (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[0]") (k := 0) (off := 8) rfl rfl ha2
    rw [eval_get_param_s32 (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[0]") (k := 0) (off := 8) rfl rfl hr, hs]
  have ev_O1 : eval binding params L M₀ ((Layout.Expr.var "epilogue.shape_O").get (.lit 1)) = some (.int (sz.Dv : ℤ)) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hshO1
    rw [ev_Dv] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    subst ha2
    obtain ⟨r, hr, hs⟩ := eval_get_s32_some (arr := "epilogue.shape_O") (full := "epilogue.shape_O[1]") (k := 1) (off := 1612) rfl rfl ha1
    rw [eval_get_param_s32 (arr := "epilogue.shape_O") (full := "epilogue.shape_O[1]") (k := 1) (off := 1612) rfl rfl hr, hs]
  have ev_O2 : eval binding params L M₀ ((Layout.Expr.var "epilogue.shape_O").get (.lit 2)) = some (.int (sz.Hk * sz.G : ℤ)) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hshO2
    rw [ev_Q2] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    subst ha2
    obtain ⟨r, hr, hs⟩ := eval_get_s32_some (arr := "epilogue.shape_O") (full := "epilogue.shape_O[2]") (k := 2) (off := 1616) rfl rfl ha1
    rw [eval_get_param_s32 (arr := "epilogue.shape_O") (full := "epilogue.shape_O[2]") (k := 2) (off := 1616) rfl rfl hr, hs]
  have ev_O3 : eval binding params L M₀ ((Layout.Expr.var "epilogue.shape_O").get (.lit 3)) = some (.int (sz.B : ℤ)) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hshO3
    rw [ev_Q3, hB_s] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    subst ha2
    obtain ⟨r, hr, hs⟩ := eval_get_s32_some (arr := "epilogue.shape_O") (full := "epilogue.shape_O[3]") (k := 3) (off := 1620) rfl rfl ha1
    rw [eval_get_param_s32 (arr := "epilogue.shape_O") (full := "epilogue.shape_O[3]") (k := 3) (off := 1620) rfl rfl hr, hs]
  have ev_O4 : eval binding params L M₀ ((Layout.Expr.var "epilogue.shape_O").get (.lit 4)) = some (.int 1) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hshO4
    rw [ev_nsplits] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    subst ha2
    obtain ⟨r, hr, hs⟩ := eval_get_s32_some (arr := "epilogue.shape_O") (full := "epilogue.shape_O[4]") (k := 4) (off := 1624) rfl rfl ha1
    rw [eval_get_param_s32 (arr := "epilogue.shape_O") (full := "epilogue.shape_O[4]") (k := 4) (off := 1624) rfl rfl hr, hs]
  -- 6. TMA store O (gives nonnegativity & < 2^31 of shape_O[0] unconditionally!)
  have htmaO_et := evalTrue_ite_false hPack0 (evalTrue_ite_false hSplit0 (evalTrue_ite_false hVarlen0
    (holds_et hv_tmaO (eval_ne_real_ite (fun _ => eval_ne_real_lit)
      (eval_ne_real_ite (fun _ => eval_ne_real_lit)
        (eval_ne_real_ite (fun _ => eval_ne_real_lit) (fun _ => eval_ne_real_and)))))))
  obtain ⟨htO_base, htO_r1⟩ := evalTrue_and htmaO_et
  obtain ⟨htO_s1, htO_r2⟩ := evalTrue_and htO_r1
  obtain ⟨htO_s2, htO_r3⟩ := evalTrue_and htO_r2
  obtain ⟨htO_s3, htO_r4⟩ := evalTrue_and htO_r3
  obtain ⟨htO_s4, htO_r5⟩ := evalTrue_and htO_r4
  obtain ⟨htO_d0, htO_r6⟩ := evalTrue_and htO_r5
  obtain ⟨htO_d1, htO_r7⟩ := evalTrue_and htO_r6
  obtain ⟨htO_d2, htO_r8⟩ := evalTrue_and htO_r7
  obtain ⟨htO_d3, htO_d4⟩ := evalTrue_and htO_r8
  have ⟨mO, hmO, hmO_elem, hmO_box⟩ : ∃ m, L.tmaps 1984 = some m ∧ m.elem = .w16 ∧ m.box = [64, 128, 1, 1, 1] := by
    have hmem : ∃ td, ("epilogue.tma_store_O", td) ∈ tensorDescs ∧ td.box = [64, 128, 1, 1, 1] := by
      simp [tensorDescs]
    obtain ⟨td, htd_mem, htd_box⟩ := hmem
    have hb : binding "epilogue.tma_store_O" = some (.tensorMap ptxParam0.name 1984 .base (.pointer (.float .bf16))) := rfl
    obtain ⟨m, hm, helem, hbox, _⟩ := hdescs ("epilogue.tma_store_O", td) htd_mem ptxParam0.name 1984 (.float .bf16) hb ptxParam0 hp0_mem rfl
    rw [hp0_off, Nat.zero_add] at hm
    simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16, Option.some.injEq] at helem
    exact ⟨m, hm, helem.symm, hbox.trans htd_box⟩
  have hseqq_nn_lt : 0 ≤ paramInt L 1608 .w32 ∧ paramInt L 1608 .w32 < 2 ^ 31 ∧
      signedBits .w32 (paramInt L 1608 .w32) = paramInt L 1608 .w32 ∧
      mO.dims[1]? = some (paramInt L 1608 .w32).toNat := by
    have ⟨hp0, hplt⟩ : 0 ≤ paramInt L 1608 .w32 ∧ paramInt L 1608 .w32 < 2 ^ 32 := p1608.2.2
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_d1
    rw [eval_tmap_dim hmO (full := "epilogue.tma_store_O.dim[1]") (idx := 1) (k := 1) rfl rfl] at ha1
    rw [ev_O0] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    cases hd1 : mO.dims[1]? with
    | none => simp [hd1] at ha1
    | some d1 =>
      simp only [hd1, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
      have hnn : 0 ≤ signedBits .w32 (paramInt L 1608 .w32) := by omega
      have ⟨hlt, hsb⟩ := signedBits_w32_nonneg_lt hp0 hplt hnn
      exact ⟨hp0, hlt, hsb, by congr 1; omega⟩
  have hseqq_nn := hseqq_nn_lt.1
  have hseqq_lt31 := hseqq_nn_lt.2.1
  have hseqq_sb := hseqq_nn_lt.2.2.1
  have hmO_d1 := hseqq_nn_lt.2.2.2
  have hseqq_eq : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 1608 .w32 := by
    intro b
    have hb := hv_seqq ⟨b, ()⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil, Nat.cast_zero] at hb
    rw [eval_ite_false hseqused_ev0, eval_ite_false hcuq_ev0, ev_Q0_eq_O0, hseqq_sb] at hb
    simp only [Option.some.injEq, SrcValue.int.injEq, reduceCtorEq, false_and, exists_false, or_false] at hb
    exact hb.symm
  have htmaO : ∃ m s0 s1 s2 s3 pO st0 st2 st3 st4,
      TMap5FactsW L .w16 1984 sz.Dv (paramInt L 1608 .w32).toNat (sz.Hk * sz.G) sz.B 1 m s0 s1 s2 s3 ∧
      MemRead.intAt? L.param 1600 .w64 = some pO ∧
      MemRead.intAt? L.param 1632 .w64 = some st0 ∧
      MemRead.intAt? L.param 1640 .w64 = some st2 ∧
      MemRead.intAt? L.param 1648 .w64 = some st3 ∧
      MemRead.intAt? L.param 1656 .w64 = some st4 ∧
      (m.base : ℤ) = pO ∧
      (s0 : ℤ) / 2 = signedBits .w64 st0 ∧
      (s1 : ℤ) / 2 = signedBits .w64 st2 ∧
      (s2 : ℤ) / 2 = signedBits .w64 st3 ∧
      (s3 : ℤ) / 2 = signedBits .w64 st4 := by
    have hmO_d0 : mO.dims[0]? = some sz.Dv := by
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_d0
      rw [eval_tmap_dim hmO (full := "epilogue.tma_store_O.dim[0]") (idx := 0) (k := 0) rfl rfl] at ha1
      rw [ev_O1] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
      cases hd : mO.dims[0]? with
      | none => simp [hd] at ha1
      | some d => simp only [hd, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; congr 1; omega
    have hmO_d2 : mO.dims[2]? = some (sz.Hk * sz.G) := by
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_d2
      rw [eval_tmap_dim hmO (full := "epilogue.tma_store_O.dim[2]") (idx := 2) (k := 2) rfl rfl] at ha1
      rw [ev_O2] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
      cases hd : mO.dims[2]? with
      | none => simp [hd] at ha1
      | some d => simp only [hd, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; congr 1; omega
    have hmO_d3 : mO.dims[3]? = some sz.B := by
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_d3
      rw [eval_tmap_dim hmO (full := "epilogue.tma_store_O.dim[3]") (idx := 3) (k := 3) rfl rfl] at ha1
      rw [ev_O3] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
      cases hd : mO.dims[3]? with
      | none => simp [hd] at ha1
      | some d => simp only [hd, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; congr 1; omega
    have hmO_d4 : mO.dims[4]? = some 1 := by
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_d4
      rw [eval_tmap_dim hmO (full := "epilogue.tma_store_O.dim[4]") (idx := 4) (k := 4) rfl rfl] at ha1
      rw [ev_O4] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
      cases hd : mO.dims[4]? with
      | none => simp [hd] at ha1
      | some d => simp only [hd, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; congr 1; omega
    obtain ⟨s0, s1, s2, s3, htf⟩ := extract_tmap5W_of_box5 hT hmO hmO_elem (by rw [hmO_box]; rfl) hmO_d0 hmO_d1 hmO_d2 hmO_d3 hmO_d4
    obtain ⟨pO, hpO, hbase_eq⟩ : ∃ pO, MemRead.intAt? L.param 1600 .w64 = some pO ∧ (mO.base : ℤ) = pO := by
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_base
      have htb : binding "epilogue.tma_store_O" = some (.tensorMap ptxParam0.name 1984 .base (.pointer (.float .bf16))) := rfl
      simp only [Spec.Lowering.eval, srcVar, htb, hp0_find, hp0_off, Nat.zero_add, hmO,
        Option.bind_eq_bind, Option.bind_some, Option.map_some, SrcValue.toInt, Option.some.injEq] at ha1
      exact ⟨a, eval_param_ptr_some (name := "epilogue.ptr_O") (off := 1600) rfl ha2, ha1⟩
    have extract_str : ∀ (idx : Nat) (k : ℤ) (full : String) (sk : Nat) (ek : ℤ) (efull : String) (eoff : Nat),
        mO.strides[idx]? = some sk →
        ((Layout.Expr.var "epilogue.tma_store_O.stride").get (.lit k)).toString = full →
        binding full = some (.tensorMap ptxParam0.name 1984 (.stride idx 2) (.int .w64 true)) →
        ((Layout.Expr.var "epilogue.stride_O").get (.lit ek)).toString = efull →
        binding efull = some (.param ptxParam0.name eoff (.int .w64 true)) →
        EvalTrue binding params L M₀ (.eq ((Layout.Expr.var "epilogue.tma_store_O.stride").get (.lit k)) ((Layout.Expr.var "epilogue.stride_O").get (.lit ek))) →
        ∃ st, MemRead.intAt? L.param eoff .w64 = some st ∧ (sk : ℤ) / 2 = signedBits .w64 st := by
      intro idx k full sk ek efull eoff hsk hf1 hb1 hf2 hb2 heq
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int heq
      rw [eval_tmap_stride hmO hf1 hb1, hsk] at ha1
      simp only [Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
      obtain ⟨st, hst, hss⟩ := eval_get_s64_some hf2 hb2 ha2
      have hdiv : ((sk / 2 : ℕ) : ℤ) = (sk : ℤ) / 2 := by omega
      exact ⟨st, hst, hdiv ▸ ha1.trans hss.symm⟩
    have hms := htf.hstr
    obtain ⟨st0, hst0, hs0_eq⟩ := extract_str 0 1 "epilogue.tma_store_O.stride[1]" s0 0 "epilogue.stride_O[0]" 1632 (by simp [hms]) rfl rfl rfl rfl htO_s1
    obtain ⟨st2, hst2, hs1_eq⟩ := extract_str 1 2 "epilogue.tma_store_O.stride[2]" s1 2 "epilogue.stride_O[2]" 1640 (by simp [hms]) rfl rfl rfl rfl htO_s2
    obtain ⟨st3, hst3, hs2_eq⟩ := extract_str 2 3 "epilogue.tma_store_O.stride[3]" s2 3 "epilogue.stride_O[3]" 1648 (by simp [hms]) rfl rfl rfl rfl htO_s3
    obtain ⟨st4, hst4, hs3_eq⟩ := extract_str 3 4 "epilogue.tma_store_O.stride[4]" s3 4 "epilogue.stride_O[4]" 1656 (by simp [hms]) rfl rfl rfl rfl htO_s4
    exact ⟨mO, s0, s1, s2, s3, pO, st0, st2, st3, st4, htf, hpO, hst0, hst2, hst3, hst4, hbase_eq, hs0_eq, hs1_eq, hs2_eq, hs3_eq⟩
  -- 7. LSE strides: stride_LSE_packed[1,2] = stride_LSE[1,2]
  have hpacked_et := evalTrue_ite_false hPack0 (holds_et hv_packed (eval_ne_real_ite (fun _ => eval_ne_real_lit) (fun _ => eval_ne_real_and)))
  have hpacked_lse :
      EvalTrue binding params L M₀ (.eq ((Layout.Expr.var "epilogue.stride_LSE_packed").get (.lit 1)) ((Layout.Expr.var "epilogue.stride_LSE").get (.lit 1))) ∧
      EvalTrue binding params L M₀ (.eq ((Layout.Expr.var "epilogue.stride_LSE_packed").get (.lit 2)) ((Layout.Expr.var "epilogue.stride_LSE").get (.lit 2))) := by
    have h := hpacked_et
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨h1, h⟩
    rcases evalTrue_and h with ⟨h2, _⟩
    exact ⟨h1, h2⟩
  have hint_1800 : ∃ r, MemRead.intAt? L.param 1800 .w64 = some r ∧ signedBits .w64 r = signedBits .w64 (paramInt L 1840 .w64) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hpacked_lse.1
    rw [eval_get_param_s64 (arr := "epilogue.stride_LSE_packed") (full := "epilogue.stride_LSE_packed[1]") (k := 1) (off := 1840) rfl rfl p1840.2.1] at ha1
    simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; subst ha1
    exact eval_get_s64_some (arr := "epilogue.stride_LSE") (full := "epilogue.stride_LSE[1]") (k := 1) (off := 1800) rfl rfl ha2
  have hint_1808 : ∃ r, MemRead.intAt? L.param 1808 .w64 = some r ∧ signedBits .w64 r = signedBits .w64 (paramInt L 1848 .w64) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hpacked_lse.2
    rw [eval_get_param_s64 (arr := "epilogue.stride_LSE_packed") (full := "epilogue.stride_LSE_packed[2]") (k := 2) (off := 1848) rfl rfl p1848.2.1] at ha1
    simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; subst ha1
    exact eval_get_s64_some (arr := "epilogue.stride_LSE") (full := "epilogue.stride_LSE[2]") (k := 2) (off := 1808) rfl rfl ha2
  -- 8. Grid & hw_info.sm_count
  have ev_gx : eval binding params L M₀ (.var "gridDim.x") = some (.int (L.nctaid.x : ℤ)) := by
    have hb : binding "gridDim.x" = some (.sreg .nctaidX) := rfl
    simp only [Spec.Lowering.eval, srcVar, hb]; rfl
  have ev_gy : eval binding params L M₀ (.var "gridDim.y") = some (.int (L.nctaid.y : ℤ)) := by
    have hb : binding "gridDim.y" = some (.sreg .nctaidY) := rfl
    simp only [Spec.Lowering.eval, srcVar, hb]; rfl
  have ev_gz : eval binding params L M₀ (.var "gridDim.z") = some (.int (L.nctaid.z : ℤ)) := by
    have hb : binding "gridDim.z" = some (.sreg .nctaidZ) := rfl
    simp only [Spec.Lowering.eval, srcVar, hb]; rfl
  have ev_sm : eval binding params L M₀ (.var "hw_info.sm_count") = some (.int (L.nctaid.x : ℤ)) := by
    have hgx_et := holds_et hv_grid.1 (fun _ => eval_ne_real_eq)
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hgx_et
    rw [ev_gx] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
    subst ha1
    rw [eval_ite_false hVarlen0, eval_ite_false hSplit0] at ha2
    obtain ⟨r, hr, hs⟩ := eval_param_s32_some (name := "hw_info.sm_count") (off := 2244) rfl ha2
    rw [eval_param_s32 (name := "hw_info.sm_count") (off := 2244) rfl hr, hs]
  have hgx_pos : 0 < L.nctaid.x := by
    have hhw := holds_et hv_hw (fun _ => eval_ne_real_and)
    rcases evalTrue_and hhw with ⟨_, hhw⟩
    rcases evalTrue_and hhw with ⟨hsm_pos, _⟩
    have hlt := evalTrue_lt_of_ints (e1 := .lit 0) (by rfl) (by rw [ev_sm]; rfl) hsm_pos
    omega
  have hgy : L.nctaid.y = 1 := by
    have hgy_et := holds_et hv_grid.2.1 (fun _ => eval_ne_real_eq)
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hgy_et
    rw [ev_gy] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
    subst ha1
    rw [eval_ite_false hVarlen0, eval_ite_false hSplit0] at ha2
    simp only [Spec.Lowering.eval, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    omega
  have hgz : L.nctaid.z = 1 := by
    have hgz_et := holds_et hv_grid.2.2 (fun _ => eval_ne_real_eq)
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hgz_et
    rw [ev_gz] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
    subst ha1
    rw [eval_ite_false hVarlen0, eval_ite_false hSplit0] at ha2
    simp only [Spec.Lowering.eval, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    omega
  -- 9. Scheduler: m_block_divmod, head_divmod, total_blocks, overflow bound, fastDivmods
  have hsched_et := evalTrue_ite_false hSplit0 (evalTrue_ite_false hVarlen0
    (holds_et hv_sched (eval_ne_real_ite (fun _ => eval_ne_real_and)
      (eval_ne_real_ite (fun _ => eval_ne_real_and) (fun _ => eval_ne_real_and)))))
  obtain ⟨hmb_eq_et, hsched_r⟩ := evalTrue_and hsched_et
  have hsched_r2 := evalTrue_ite_false hLoc0 (evalTrue_ite_false hCaus0 hsched_r)
  obtain ⟨hhead_eq_et, hsched_r3⟩ := evalTrue_and hsched_r2
  obtain ⟨_, htot_eq_et⟩ := evalTrue_and hsched_r3
  have hm_block_s : signedBits .w32 (paramInt L 2280 .w32) = (paramInt L 1608 .w32 + 127) / 128 := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hmb_eq_et
    rw [ev_p2280] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
    subst ha1
    have hpack_rhs : (eval binding params L M₀ (.ite (.var "PackGQA")
        (.div (.sub (.add ((Layout.Expr.var "mainloop.shape_Q").get (.lit 2)) ((Layout.Expr.var "mainloop.shape_K").get (.lit 2))) (.lit 1))
          ((Layout.Expr.var "mainloop.shape_K").get (.lit 2))) (.lit 1))) = some (.int 1) := by
      rw [eval_ite_false hPack0]; rfl
    have hkbm : eval binding params L M₀ (.var "kBlockM") = some (.int 128) := by
      have hb : binding "kBlockM" = some (.compileTime 128) := rfl
      simp only [Spec.Lowering.eval, srcVar, hb]
    have htd1 : (paramInt L 1608 .w32 * 1 + 128 - 1).tdiv 128 = (paramInt L 1608 .w32 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    have htd2 : ((paramInt L 1608 .w32 + 127) / 128 + 1 - 1).tdiv 1 = (paramInt L 1608 .w32 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    have hq0_ev : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (.lit 0)) = some (.int (paramInt L 1608 .w32)) := by
      rw [ev_Q0_eq_O0, hseqq_sb]
    have hrhs_ev :=
      eval_mul_ints
        (eval_div_ints
          (eval_sub_ints
            (eval_add_ints
              (eval_div_ints
                (eval_sub_ints
                  (eval_add_ints (eval_mul_ints hq0_ev hpack_rhs) hkbm)
                  (eval_lit_int (z := 1)))
                hkbm (by decide))
              ev_Cs0)
            (eval_lit_int (z := 1)))
          ev_Cs0 (by decide))
        ev_Cs0
    rw [hrhs_ev, htd1, htd2, mul_one] at ha2
    simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    exact ha2.symm
  have hm_block_r_sb := signedBits_w32_nonneg_lt p2280.2.2.1 p2280.2.2.2 (by omega)
  have hm_block_r : 0 ≤ paramInt L 2280 .w32 ∧ paramInt L 2280 .w32 < 2 ^ 31 := ⟨p2280.2.2.1, hm_block_r_sb.1⟩
  have hm_block_sb : signedBits .w32 (paramInt L 2280 .w32) = paramInt L 2280 .w32 := hm_block_r_sb.2
  have hm_block : paramInt L 2280 .w32 = (paramInt L 1608 .w32 + 127) / 128 := by omega
  have hhead_s : signedBits .w32 (paramInt L 2292 .w32) = (sz.Hk * sz.G : ℤ) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hhead_eq_et
    rw [ev_p2292] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
    subst ha1
    have hite : eval binding params L M₀ (.ite (.var "PackGQA")
        ((Layout.Expr.var "mainloop.shape_K").get (.lit 2)) ((Layout.Expr.var "mainloop.shape_Q").get (.lit 2))) =
        some (.int (sz.Hk * sz.G : ℤ)) := by
      rw [eval_ite_false hPack0, ev_Q2]
    rw [eval_mul_ints hite ev_nsplits] at ha2
    simp only [Option.bind_some, SrcValue.toInt, mul_one, Option.some.injEq] at ha2
    exact ha2.symm
  have hhead_r_sb := signedBits_w32_nonneg_lt p2292.2.2.1 p2292.2.2.2 (by rw [hhead_s]; exact mul_nonneg (Nat.cast_nonneg sz.Hk) (Nat.cast_nonneg sz.G))
  have hhead_r : 0 ≤ paramInt L 2292 .w32 ∧ paramInt L 2292 .w32 < 2 ^ 31 := ⟨p2292.2.2.1, hhead_r_sb.1⟩
  have hhead_sb : signedBits .w32 (paramInt L 2292 .w32) = paramInt L 2292 .w32 := hhead_r_sb.2
  have hH_eq : (sz.Hk * sz.G : ℤ) = paramInt L 2292 .w32 := by omega
  have htotal_s : signedBits .w32 (paramInt L 2276 .w32) =
      paramInt L 2280 .w32 * paramInt L 2292 .w32 * paramInt L 20 .w32 := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htot_eq_et
    rw [ev_p2276] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
    subst ha1
    have hq3_ev : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (.lit 3)) = some (.int (paramInt L 20 .w32)) := by
      rw [ev_Q3, hB_s, hB_eq]
    have h2280_ev : eval binding params L M₀ (.var "scheduler.m_block_divmod.divisor") = some (.int (paramInt L 2280 .w32)) := by
      rw [ev_p2280, hm_block_sb]
    have h2292_ev : eval binding params L M₀ (.var "scheduler.head_divmod.divisor") = some (.int (paramInt L 2292 .w32)) := by
      rw [ev_p2292, hhead_sb]
    rw [eval_mul_ints (eval_mul_ints h2280_ev h2292_ev) hq3_ev] at ha2
    simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    exact ha2.symm
  have htotal_nn : 0 ≤ signedBits .w32 (paramInt L 2276 .w32) := by
    rw [htotal_s]; exact mul_nonneg (mul_nonneg hm_block_r.1 hhead_r.1) hB_r.1
  have htotal_r_sb := signedBits_w32_nonneg_lt p2276.2.2.1 p2276.2.2.2 htotal_nn
  have htotal_r : 0 ≤ paramInt L 2276 .w32 ∧ paramInt L 2276 .w32 < 2 ^ 31 := ⟨p2276.2.2.1, htotal_r_sb.1⟩
  have htotal_sb : signedBits .w32 (paramInt L 2276 .w32) = paramInt L 2276 .w32 := htotal_r_sb.2
  have htotal_eq : paramInt L 2276 .w32 = paramInt L 2280 .w32 * paramInt L 2292 .w32 * paramInt L 20 .w32 := by
    omega
  have htotal_sm : paramInt L 2276 .w32 + (L.nctaid.x : ℤ) ≤ 2147483648 := by
    have hovf := evalTrue_ite_false hSplit0 (evalTrue_ite_false hVarlen0
      (holds_et hv_sched_ovf (eval_ne_real_ite (fun _ => eval_ne_real_lit)
        (eval_ne_real_ite (fun _ => eval_ne_real_lit) (fun _ => eval_ne_real_le)))))
    have h2276_ev : eval binding params L M₀ (.var "scheduler.total_blocks") = some (.int (paramInt L 2276 .w32)) := by
      rw [ev_p2276, htotal_sb]
    have hsum : (eval binding params L M₀ (.add (.var "scheduler.total_blocks") (.var "hw_info.sm_count"))).bind
        SrcValue.toInt = some (paramInt L 2276 .w32 + (L.nctaid.x : ℤ)) := by
      rw [eval_add_ints h2276_ev ev_sm]; rfl
    exact evalTrue_le_of_ints hsum (e2 := .lit 2147483648) (by rfl) hovf
  have hfd_sched_et := evalTrue_ite_false hSplit0 (evalTrue_ite_false hVarlen0
    (holds_et hv_fd_sched (eval_ne_real_ite (fun _ => eval_ne_real_lit)
      (eval_ne_real_ite (eval_ne_real_ite (fun _ => eval_ne_real_and) (fun _ => eval_ne_real_and))
        (fun _ => eval_ne_real_and)))))
  obtain ⟨hfd_mb_et, hfd_r⟩ := evalTrue_and hfd_sched_et
  obtain ⟨hfd_hd_et, _⟩ := evalTrue_and hfd_r
  have hfd_mblock := evalTrue_fastDivmod (x := "scheduler.m_block_divmod")
    (by change eval binding params L M₀ (.var "scheduler.m_block_divmod.divisor") = _; rw [ev_p2280, hm_block_sb])
    ev_p2284 ev_p2288 p2288.2.2.1 hfd_mb_et
  have hfd_head := evalTrue_fastDivmod (x := "scheduler.head_divmod")
    (by change eval binding params L M₀ (.var "scheduler.head_divmod.divisor") = _; rw [ev_p2292, hhead_sb])
    ev_p2296 ev_p2300 p2300.2.2.1 hfd_hd_et
  -- 10. Paged-KV bounds & blockN_per_page_size_divmod
  obtain ⟨hk0_nn_et, hpt1_nn_et⟩ := evalTrue_and (holds_et hv_k_nn (fun _ => eval_ne_real_and))
  have hk0_nn_s : 0 ≤ signedBits .w32 (paramInt L 96 .w32) :=
    evalTrue_le_of_ints (e1 := .lit 0) (by rfl) (by rw [ev_K0]; rfl) hk0_nn_et
  have hp96_r_sb := signedBits_w32_nonneg_lt p96.2.2.1 p96.2.2.2 hk0_nn_s
  have hp96_s : 0 ≤ paramInt L 96 .w32 ∧ paramInt L 96 .w32 < 2 ^ 31 := ⟨p96.2.2.1, hp96_r_sb.1⟩
  have hp96_sb : signedBits .w32 (paramInt L 96 .w32) = paramInt L 96 .w32 := hp96_r_sb.2
  have hpt1_nn_s : 0 ≤ signedBits .w32 (paramInt L 388 .w32) :=
    evalTrue_le_of_ints (e1 := .lit 0) (by rfl) (by rw [ev_pt1]; rfl) hpt1_nn_et
  have hp388_r_sb := signedBits_w32_nonneg_lt p388.2.2.1 p388.2.2.2 hpt1_nn_s
  have hp388_s : 0 ≤ paramInt L 388 .w32 ∧ paramInt L 388 .w32 < 2 ^ 31 := ⟨p388.2.2.1, hp388_r_sb.1⟩
  have hp388_sb : signedBits .w32 (paramInt L 388 .w32) = paramInt L 388 .w32 := hp388_r_sb.2
  have hbnp_div_et : EvalTrue binding params L M₀
      (.eq (.var "mainloop.blockN_per_page_size_divmod.divisor")
        (.ite (.var "mainloop.ptr_pagetable")
          (.div (.sub (.add ((Layout.Expr.var "mainloop.shape_K").get (.lit 0))
            ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK").get (.lit 1))) (.lit 1))
            ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK").get (.lit 1)))
          (.lit 1))) := by
    have h := holds_et hv_divs (fun _ => eval_ne_real_and)
    rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩
    exact h
  have hp412_eq_ite : signedBits .w32 (paramInt L 412 .w32) =
      if paramInt L 376 .w64 = 0 then 1 else (paramInt L 96 .w32 + 223) / 224 := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hbnp_div_et
    rw [ev_p412] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
    subst ha1
    by_cases hpt : paramInt L 376 .w64 = 0
    · have hc : (eval binding params L M₀ (.var "mainloop.ptr_pagetable")).bind SrcValue.toInt = some 0 := by
        rw [ev_p376, hpt]; rfl
      rw [eval_ite_false hc] at ha2
      simp only [Spec.Lowering.eval, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
      simp [hpt, ha2.symm]
    · have hc : (eval binding params L M₀ (.var "mainloop.ptr_pagetable")).bind SrcValue.toInt = some (paramInt L 376 .w64) := by
        rw [ev_p376]; rfl
      rw [eval_ite_true hc hpt] at ha2
      have htd : (paramInt L 96 .w32 + 224 - 1).tdiv 224 = (paramInt L 96 .w32 + 223) / 224 := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
      have hk0_ev : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)) = some (.int (paramInt L 96 .w32)) := by
        rw [ev_K0, hp96_sb]
      rw [eval_div_ints (eval_sub_ints (eval_add_ints hk0_ev ev_Tile1) (eval_lit_int (z := 1))) ev_Tile1 (by decide), htd] at ha2
      simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
      simp [hpt, ha2.symm]
  have hp412_nn : 0 ≤ signedBits .w32 (paramInt L 412 .w32) := by
    rw [hp412_eq_ite]; split_ifs <;> omega
  have hp412_r_sb := signedBits_w32_nonneg_lt p412.2.2.1 p412.2.2.2 hp412_nn
  have hp412_r : 0 ≤ paramInt L 412 .w32 ∧ paramInt L 412 .w32 < 2 ^ 31 := ⟨p412.2.2.1, hp412_r_sb.1⟩
  have hp412_sb : signedBits .w32 (paramInt L 412 .w32) = paramInt L 412 .w32 := hp412_r_sb.2
  have hklen_paged : paramInt L 376 .w64 ≠ 0 →
      0 < paramInt L 96 .w32 * paramInt L 388 .w32 ∧
      paramInt L 96 .w32 * paramInt L 388 .w32 + 223 < 2147483648 ∧
      paramInt L 412 .w32 = (paramInt L 96 .w32 + 223) / 224 ∧
      0 < paramInt L 412 .w32 := by
    intro hpt
    have hklen_et := evalTrue_ite_false hLoc0 (evalTrue_ite_false hCaus0
      (evalTrue_ite_false hSplit0 (evalTrue_ite_false hVarlen0
        (holds_et hv_klen (eval_ne_real_ite (fun _ => eval_ne_real_lit)
          (eval_ne_real_ite (fun _ => eval_ne_real_lit)
            (eval_ne_real_ite (fun _ => eval_ne_real_lit)
              (eval_ne_real_ite (fun _ => eval_ne_real_lit) (fun _ => eval_ne_real_and)))))))))
    obtain ⟨hk_gt0, hk_lt31⟩ := evalTrue_and hklen_et
    have hc : (eval binding params L M₀ (.var "mainloop.ptr_pagetable")).bind SrcValue.toInt = some (paramInt L 376 .w64) := by
      rw [ev_p376]; rfl
    have hk0_ev : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)) = some (.int (paramInt L 96 .w32)) := by
      rw [ev_K0, hp96_sb]
    have hpt1_ev : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_pagetable").get (.lit 1)) = some (.int (paramInt L 388 .w32)) := by
      rw [ev_pt1, hp388_sb]
    have hite_k : eval binding params L M₀ (.ite (.var "mainloop.ptr_pagetable")
        (.mul ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)) ((Layout.Expr.var "mainloop.shape_pagetable").get (.lit 1)))
        ((Layout.Expr.var "mainloop.shape_K").get (.lit 0))) =
        some (.int (paramInt L 96 .w32 * paramInt L 388 .w32)) := by
      rw [eval_ite_true hc hpt, eval_mul_ints hk0_ev hpt1_ev]
    have hite_app : eval binding params L M₀ (.ite (.var "AppendKV")
        ((Layout.Expr.var "mainloop.shape_K_new").get (.lit 0)) (.lit 0)) = some (.int 0) := by
      rw [eval_ite_false hApp0]; rfl
    have hsum_k_ev := eval_add_ints hite_k hite_app
    have hsum_k : (eval binding params L M₀ (.add
        (.ite (.var "mainloop.ptr_pagetable")
          (.mul ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)) ((Layout.Expr.var "mainloop.shape_pagetable").get (.lit 1)))
          ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)))
        (.ite (.var "AppendKV") ((Layout.Expr.var "mainloop.shape_K_new").get (.lit 0)) (.lit 0)))).bind SrcValue.toInt =
        some (paramInt L 96 .w32 * paramInt L 388 .w32) := by
      rw [hsum_k_ev, add_zero]; rfl
    have hgt : 0 < paramInt L 96 .w32 * paramInt L 388 .w32 :=
      evalTrue_lt_of_ints (e1 := .lit 0) (by rfl) hsum_k hk_gt0
    have hsum_k223 : (eval binding params L M₀ (.sub (.add (.add
        (.ite (.var "mainloop.ptr_pagetable")
          (.mul ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)) ((Layout.Expr.var "mainloop.shape_pagetable").get (.lit 1)))
          ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)))
        (.ite (.var "AppendKV") ((Layout.Expr.var "mainloop.shape_K_new").get (.lit 0)) (.lit 0)))
        ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK").get (.lit 1))) (.lit 1))).bind SrcValue.toInt =
        some (paramInt L 96 .w32 * paramInt L 388 .w32 + 223) := by
      rw [eval_sub_ints (eval_add_ints hsum_k_ev ev_Tile1) (eval_lit_int (z := 1))]
      simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq]; omega
    have hlt : paramInt L 96 .w32 * paramInt L 388 .w32 + 223 < 2147483648 :=
      evalTrue_lt_of_ints hsum_k223 (e2 := .lit 2147483648) (by rfl) hk_lt31
    have h412 : paramInt L 412 .w32 = (paramInt L 96 .w32 + 223) / 224 := by
      have := hp412_eq_ite; simp [hpt, hp412_sb] at this; exact this
    have hk0_pos : 0 < paramInt L 96 .w32 := by nlinarith [hp96_s.1, hp388_s.1]
    exact ⟨hgt, hlt, h412, by omega⟩
  have hklen_unpaged : paramInt L 376 .w64 = 0 →
      0 < paramInt L 96 .w32 ∧
      paramInt L 96 .w32 + 223 < 2147483648 := by
    intro hpt0
    have hklen_et := evalTrue_ite_false hLoc0 (evalTrue_ite_false hCaus0
      (evalTrue_ite_false hSplit0 (evalTrue_ite_false hVarlen0
        (holds_et hv_klen (eval_ne_real_ite (fun _ => eval_ne_real_lit)
          (eval_ne_real_ite (fun _ => eval_ne_real_lit)
            (eval_ne_real_ite (fun _ => eval_ne_real_lit)
              (eval_ne_real_ite (fun _ => eval_ne_real_lit) (fun _ => eval_ne_real_and)))))))))
    obtain ⟨hk_gt0, hk_lt31⟩ := evalTrue_and hklen_et
    have hc : (eval binding params L M₀ (.var "mainloop.ptr_pagetable")).bind SrcValue.toInt = some 0 := by
      rw [ev_p376, hpt0]; rfl
    have hk0_ev : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)) = some (.int (paramInt L 96 .w32)) := by
      rw [ev_K0, hp96_sb]
    have hite_k : eval binding params L M₀ (.ite (.var "mainloop.ptr_pagetable")
        (.mul ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)) ((Layout.Expr.var "mainloop.shape_pagetable").get (.lit 1)))
        ((Layout.Expr.var "mainloop.shape_K").get (.lit 0))) =
        some (.int (paramInt L 96 .w32)) := by
      rw [eval_ite_false hc, hk0_ev]
    have hite_app : eval binding params L M₀ (.ite (.var "AppendKV")
        ((Layout.Expr.var "mainloop.shape_K_new").get (.lit 0)) (.lit 0)) = some (.int 0) := by
      rw [eval_ite_false hApp0]; rfl
    have hsum_k_ev := eval_add_ints hite_k hite_app
    have hsum_k : (eval binding params L M₀ (.add
        (.ite (.var "mainloop.ptr_pagetable")
          (.mul ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)) ((Layout.Expr.var "mainloop.shape_pagetable").get (.lit 1)))
          ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)))
        (.ite (.var "AppendKV") ((Layout.Expr.var "mainloop.shape_K_new").get (.lit 0)) (.lit 0)))).bind SrcValue.toInt =
        some (paramInt L 96 .w32) := by
      rw [hsum_k_ev, add_zero]; rfl
    have hgt : 0 < paramInt L 96 .w32 :=
      evalTrue_lt_of_ints (e1 := .lit 0) (by rfl) hsum_k hk_gt0
    have hsum_k223 : (eval binding params L M₀ (.sub (.add (.add
        (.ite (.var "mainloop.ptr_pagetable")
          (.mul ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)) ((Layout.Expr.var "mainloop.shape_pagetable").get (.lit 1)))
          ((Layout.Expr.var "mainloop.shape_K").get (.lit 0)))
        (.ite (.var "AppendKV") ((Layout.Expr.var "mainloop.shape_K_new").get (.lit 0)) (.lit 0)))
        ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK").get (.lit 1))) (.lit 1))).bind SrcValue.toInt =
        some (paramInt L 96 .w32 + 223) := by
      rw [eval_sub_ints (eval_add_ints hsum_k_ev ev_Tile1) (eval_lit_int (z := 1))]
      simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq]; omega
    have hlt : paramInt L 96 .w32 + 223 < 2147483648 :=
      evalTrue_lt_of_ints hsum_k223 (e2 := .lit 2147483648) (by rfl) hk_lt31
    exact ⟨hgt, hlt⟩
  have hfd_bnp := evalTrue_fastDivmod (x := "mainloop.blockN_per_page_size_divmod")
    (by change eval binding params L M₀ (.var "mainloop.blockN_per_page_size_divmod.divisor") = _; rw [ev_p412, hp412_sb])
    ev_p416 ev_p420 p420.2.2.1
    (holds_et hv_fd_bnp (eval_ne_real_ite (fun _ => eval_ne_real_and) (fun _ => eval_ne_real_and)))
  exact {
    hntid := hL.1
    hgx_pos, hgy, hgz
    hD_le, hDv_le
    hB_eq, hH_eq
    hseqq_eq, hseqq_nn, hseqq_lt31
    hseqknew_z, hnsplits_1
    hcuq_0, hseqused_0, hnsplits_p1
    hload_20 := p20.1, hload_96 := p96.1, hload_376 := p376.1, hload_388 := p388.1
    hload_412 := p412.1, hload_416 := p416.1, hload_420 := p420.1
    hload_1608 := p1608.1, hload_1656 := p1656.1, hload_1792 := p1792.1
    hload_1840 := p1840.1, hload_1848 := p1848.1
    hload_2276 := p2276.1, hload_2280 := p2280.1, hload_2284 := p2284.1, hload_2288 := p2288.1
    hload_2292 := p2292.1, hload_2296 := p2296.1, hload_2300 := p2300.1
    hp1792_rng := ⟨p1792.2.2.1, p1792.2.2.2⟩
    hp1840_rng := ⟨p1840.2.2.1, p1840.2.2.2⟩
    hp1848_rng := ⟨p1848.2.2.1, p1848.2.2.2⟩
    hint_1792 := p1792.2.1
    hint_1800, hint_1808
    hm_block, hm_block_r, hhead_r, hB_r
    htotal_eq, htotal_r, htotal_sm
    hp2284_r := ⟨p2284.2.2.1, p2284.2.2.2⟩
    hp2288_r := ⟨p2288.2.2.1, p2288.2.2.2⟩
    hp2296_r := ⟨p2296.2.2.1, p2296.2.2.2⟩
    hp2300_r := ⟨p2300.2.2.1, p2300.2.2.2⟩
    hfd_mblock, hfd_head
    hp376_rng := ⟨p376.2.2.1, p376.2.2.2⟩
    hp96_s, hp388_s, hp412_r
    hp416_r := ⟨p416.2.2.1, p416.2.2.2⟩
    hp420_r := ⟨p420.2.2.1, p420.2.2.2⟩
    hklen_paged, hklen_unpaged, hfd_bnp
    htmaO
  }

private theorem eval_ite_split_and {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M : μ} {e_cond a b : Layout.Expr} :
    eval binding params L M (.ite (.and (.var "Split") e_cond) a b) = eval binding params L M b := by
  have hb : binding "Split" = some (.compileTime 0) := rfl
  have hcond : eval binding params L M (.and (.var "Split") e_cond) = some (.int 0) := by
    simp only [Spec.Lowering.eval, srcVar, hb, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, SrcValue.toInt, ite_true]
  rw [Spec.Lowering.eval, hcond]
  simp only [Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, ne_eq, not_true_eq_false, ite_false]

private theorem eval_ite_cuq_false {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M : μ}
    (hcuq0 : MemRead.intAt? L.param 1536 .w64 = some 0) {a b : Layout.Expr} :
    eval binding params L M (.ite (.var "mainloop.cu_seqlens_q") a b) = eval binding params L M b := by
  have hcuq : eval binding params L M (.var "mainloop.cu_seqlens_q") = some (.pointer 0 (.int .w32 true)) :=
    eval_param_ptr (name := "mainloop.cu_seqlens_q") (off := 1536) rfl hcuq0
  rw [Spec.Lowering.eval, hcuq]
  simp only [Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, ne_eq, not_true_eq_false, ite_false]

/-- Evaluate `oaccum` output place (`outputs[3]`) under `FwdCtx` — memory-independent! -/
theorem eval_oaccum_place {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M₀ : Mem 𝕜} {M : μ} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {b s h i e : ℤ}
    {pO st0 st2 st3 : ℤ}
    (hpO : MemRead.intAt? L.param 1600 .w64 = some pO)
    (hst0 : MemRead.intAt? L.param 1632 .w64 = some st0)
    (hst2 : MemRead.intAt? L.param 1640 .w64 = some st2)
    (hst3 : MemRead.intAt? L.param 1648 .w64 = some st3)
    {e_cond : Layout.Expr} :
    eval binding params L M
      (.add (.ite (.and (.var "Split") e_cond) (.var "epilogue.ptr_O_partial") (.var "epilogue.ptr_O"))
        (.ite (.and (.var "Split") e_cond)
          (.add (.add (.add (.add (.mul (.lit s) ((Layout.Expr.var "epilogue.stride_O_partial").get (.lit 4)))
            (.ite (.var "mainloop.cu_seqlens_q")
              (.mul ((Layout.Expr.var "mainloop.cu_seqlens_q").get (.lit b)) ((Layout.Expr.var "epilogue.stride_O_partial").get (.lit 0)))
              (.mul (.lit b) ((Layout.Expr.var "epilogue.stride_O_partial").get (.lit 3)))))
            (.mul (.lit i) ((Layout.Expr.var "epilogue.stride_O_partial").get (.lit 0))))
            (.mul (.lit h) ((Layout.Expr.var "epilogue.stride_O_partial").get (.lit 2)))) (.lit e))
          (.add (.add (.add (.ite (.var "mainloop.cu_seqlens_q")
              (.mul ((Layout.Expr.var "mainloop.cu_seqlens_q").get (.lit b)) ((Layout.Expr.var "epilogue.stride_O").get (.lit 0)))
              (.mul (.lit b) ((Layout.Expr.var "epilogue.stride_O").get (.lit 3))))
            (.mul (.lit i) ((Layout.Expr.var "epilogue.stride_O").get (.lit 0))))
            (.mul (.lit h) ((Layout.Expr.var "epilogue.stride_O").get (.lit 2)))) (.lit e)))) =
      some (.pointer (pO + (b * signedBits .w64 st3 + i * signedBits .w64 st0 + h * signedBits .w64 st2 + e) * 2) (.float .bf16)) := by
  have hpO_ev : eval binding params L M (.var "epilogue.ptr_O") = some (.pointer pO (.float .bf16)) :=
    eval_param_ptr (name := "epilogue.ptr_O") (off := 1600) rfl hpO
  have hst0_ev : eval binding params L M ((Layout.Expr.var "epilogue.stride_O").get (.lit 0)) = some (.int (signedBits .w64 st0)) :=
    eval_get_param_s64 (arr := "epilogue.stride_O") (full := "epilogue.stride_O[0]") (k := 0) (off := 1632) rfl rfl hst0
  have hst2_ev : eval binding params L M ((Layout.Expr.var "epilogue.stride_O").get (.lit 2)) = some (.int (signedBits .w64 st2)) :=
    eval_get_param_s64 (arr := "epilogue.stride_O") (full := "epilogue.stride_O[2]") (k := 2) (off := 1640) rfl rfl hst2
  have hst3_ev : eval binding params L M ((Layout.Expr.var "epilogue.stride_O").get (.lit 3)) = some (.int (signedBits .w64 st3)) :=
    eval_get_param_s64 (arr := "epilogue.stride_O") (full := "epilogue.stride_O[3]") (k := 3) (off := 1648) rfl rfl hst3
  have hb_term : eval binding params L M (.ite (.var "mainloop.cu_seqlens_q")
      (.mul ((Layout.Expr.var "mainloop.cu_seqlens_q").get (.lit b)) ((Layout.Expr.var "epilogue.stride_O").get (.lit 0)))
      (.mul (.lit b) ((Layout.Expr.var "epilogue.stride_O").get (.lit 3)))) =
      some (.int (b * signedBits .w64 st3)) := by
    rw [eval_ite_cuq_false ctx.hcuq_0, eval_mul_ints (eval_lit_int (z := b)) hst3_ev]
  have hoff_ev :=
    eval_add_ints
      (eval_add_ints
        (eval_add_ints hb_term (eval_mul_ints (eval_lit_int (z := i)) hst0_ev))
        (eval_mul_ints (eval_lit_int (z := h)) hst2_ev))
      (eval_lit_int (z := e))
  rw [Spec.Lowering.eval, eval_ite_split_and, eval_ite_split_and, hpO_ev, hoff_ev]
  rfl

/-- Evaluate `softmax_lseaccum` output place (`outputs[4]`) under `FwdCtx` — memory-independent! -/
theorem eval_lse_place {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M₀ : Mem 𝕜} {M : μ} {sz : Sizes}
    (ctx : FwdCtx L M₀ sz) {b s h i : ℤ}
    {r1800 r1808 : ℤ}
    (hr1800 : MemRead.intAt? L.param 1800 .w64 = some r1800)
    (hr1808 : MemRead.intAt? L.param 1808 .w64 = some r1808)
    {e_cond : Layout.Expr} :
    eval binding params L M
      (.add (.ite (.and (.var "Split") e_cond) (.var "epilogue.ptr_LSE_partial") (.var "epilogue.ptr_LSE"))
        (.ite (.and (.var "Split") e_cond)
          (.add (.add (.add (.mul (.lit s) ((Layout.Expr.var "epilogue.stride_LSE_partial").get (.lit 3)))
            (.mul (.lit h) ((Layout.Expr.var "epilogue.stride_LSE_partial").get (.lit 1)))) (.lit i))
            (.ite (.var "mainloop.cu_seqlens_q") ((Layout.Expr.var "mainloop.cu_seqlens_q").get (.lit b))
              (.mul (.lit b) ((Layout.Expr.var "epilogue.stride_LSE_partial").get (.lit 2)))))
          (.add (.add (.ite (.var "mainloop.cu_seqlens_q")
              (.add ((Layout.Expr.var "mainloop.cu_seqlens_q").get (.lit b)) (.lit i)) (.lit i))
            (.mul (.lit h) ((Layout.Expr.var "epilogue.stride_LSE").get (.lit 1))))
            (.mul (.lit b) ((Layout.Expr.var "epilogue.stride_LSE").get (.lit 2)))))) =
      some (.pointer (paramInt L 1792 .w64 + (i + h * signedBits .w64 r1800 + b * signedBits .w64 r1808) * 4) (.float .fp32)) := by
  have hpLSE_ev : eval binding params L M (.var "epilogue.ptr_LSE") = some (.pointer (paramInt L 1792 .w64) (.float .fp32)) :=
    eval_param_ptr (name := "epilogue.ptr_LSE") (off := 1792) rfl ctx.hint_1792
  have hs1_ev : eval binding params L M ((Layout.Expr.var "epilogue.stride_LSE").get (.lit 1)) = some (.int (signedBits .w64 r1800)) :=
    eval_get_param_s64 (arr := "epilogue.stride_LSE") (full := "epilogue.stride_LSE[1]") (k := 1) (off := 1800) rfl rfl hr1800
  have hs2_ev : eval binding params L M ((Layout.Expr.var "epilogue.stride_LSE").get (.lit 2)) = some (.int (signedBits .w64 r1808)) :=
    eval_get_param_s64 (arr := "epilogue.stride_LSE") (full := "epilogue.stride_LSE[2]") (k := 2) (off := 1808) rfl rfl hr1808
  have hi_term : eval binding params L M (.ite (.var "mainloop.cu_seqlens_q")
      (.add ((Layout.Expr.var "mainloop.cu_seqlens_q").get (.lit b)) (.lit i)) (.lit i)) =
      some (.int i) := by
    rw [eval_ite_cuq_false ctx.hcuq_0]; rfl
  have hoff_ev :=
    eval_add_ints
      (eval_add_ints hi_term (eval_mul_ints (eval_lit_int (z := h)) hs1_ev))
      (eval_mul_ints (eval_lit_int (z := b)) hs2_ev)
  rw [Spec.Lowering.eval, eval_ite_split_and, eval_ite_split_and, hpLSE_ev, hoff_ev]
  rfl

theorem output_places : summary.IterBoxOutputPlaces (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ M₁ sz s_st i_in cuts hL hT hM hSp hpre hcuts hplaced hcells hpres layout hlay view hview f_layout hf idx
  have ctx := extract_fwd_ctx hL hT hM hSp hpre
  clear hcuts hplaced hcells hpres s_st i_in hpre
  change Sizes at sz
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec] at hlay
  rcases Option.some.inj hlay with rfl
  rcases List.mem_cons.mp hview with rfl | hview
  · rcases Option.some.inj hf with rfl
    rfl
  rcases List.mem_cons.mp hview with rfl | hview
  · simp only [Spec.TensorLayout.of, Option.map_none] at hf; cases hf
  rcases List.mem_cons.mp hview with rfl | hview
  · simp only [Spec.TensorLayout.of, Option.map_none] at hf; cases hf
  rcases List.mem_cons.mp hview with rfl | hview
  · obtain ⟨_, _, _, _, _, pO, st0, st2, st3, _, _, hpO, hst0, hst2, hst3, _⟩ := ctx.htmaO
    rcases Option.some.inj hf with rfl
    rcases idx with ⟨eb, es, eh, ei, ee, ⟨⟩⟩
    dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape, cast_eq,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
    simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq,
      Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [eval_oaccum_place ctx hpO hst0 hst2 hst3, eval_oaccum_place ctx hpO hst0 hst2 hst3]
  rcases List.mem_cons.mp hview with rfl | hview
  · obtain ⟨r1800, hr1800, _⟩ := ctx.hint_1800
    obtain ⟨r1808, hr1808, _⟩ := ctx.hint_1808
    rcases Option.some.inj hf with rfl
    rcases idx with ⟨eb, es, eh, ei, ⟨⟩⟩
    dsimp only [MemSpec.of, memSpec, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape, cast_eq,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
    simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq,
      Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [eval_lse_place ctx hr1800 hr1808, eval_lse_place ctx hr1800 hr1808]
  cases hview

end StructuralProofs

end FA_3.FlashAttnFwdSm90.«8a3789d9a6».Structural
