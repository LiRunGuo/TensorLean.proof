import FA4.FlashAttentionForwardCombine.sm100_7d5b8641a8.Internal.Structural.Summary

/-!
# Release-Clean `ProofCore` Structural Certificate: FA-4 `FlashAttentionForwardCombine` (sm100)

Proves `launch_fits_of_cuda`, `view_forms`, and `all_structural` (`RunValAllStructuralUnder`)
for `FlashAttentionForwardCombine` (`sm100_7d5b8641a8`) strictly inside `ProofCore` (0 `Check`,
0 `ErrorBound`, 0 SMT, 0 `sorryAx`, 0 `native_decide`).
-/

set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_co.sm100_7d5b8641a8.Structural

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0
open CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_combine

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Launch Contract & View Forms -/

set_option maxRecDepth 200000 in
private theorem summary_ntid_eq : summary.ntid = 256 := rfl

set_option maxRecDepth 200000 in
private theorem summary_params_eq : summary.params =
    [(68, Width.w32), (56, Width.w64), (80, Width.w64), (96, Width.w64), (88, Width.w64),
     (196, Width.w32), (200, Width.w8), (201, Width.w8), (192, Width.w32), (0, Width.w64),
     (24, Width.w64), (40, Width.w64), (48, Width.w64), (32, Width.w64), (152, Width.w64),
     (176, Width.w64), (184, Width.w64), (104, Width.w64), (128, Width.w64), (136, Width.w64),
     (144, Width.w64), (8, Width.w32), (16, Width.w32)] := rfl

set_option maxRecDepth 200000 in
theorem launch_fits_of_cuda {L : Launch 𝕜} (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  refine summary.launchFits_of_cuda (S := memSpec (𝕜 := 𝕜)) summary_ntid_eq ?_ hL
  intro p hp
  rw [summary_params_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"mLSE_partial.shape[1]", _, 12, .int .w32 true, params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mLSE_partial", _, 0, .pointer (.float .fp32), params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mLSE_partial.stride[1]", _, 24, .int .w64 true, params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mLSE_partial.stride[3]", _, 40, .int .w64 true, params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mLSE_partial.stride[2]", _, 32, .int .w64 true, params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"seqlen_divmod.multiplier", _, 4, .int .w32 false, params[4], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"seqlen_divmod.shift1", _, 8, .int .w8 false, params[4], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"seqlen_divmod.shift2", _, 9, .int .w8 false, params[4], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"seqlen_divmod.encodedDivisor", _, 0, .int .w32 true, params[4], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mO_partial", _, 0, .pointer (.float .fp32), params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mO_partial.stride[0]", _, 24, .int .w64 true, params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mO_partial.stride[3]", _, 40, .int .w64 true, params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mO_partial.stride[4]", _, 48, .int .w64 true, params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mO_partial.stride[2]", _, 32, .int .w64 true, params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mLSE", _, 0, .pointer (.float .fp32), params[3], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mLSE.stride[1]", _, 24, .int .w64 true, params[3], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mLSE.stride[2]", _, 32, .int .w64 true, params[3], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mO", _, 0, .pointer (.float .bf16), params[2], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mO.stride[0]", _, 24, .int .w64 true, params[2], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mO.stride[2]", _, 32, .int .w64 true, params[2], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mO.stride[3]", _, 40, .int .w64 true, params[2], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mO_partial.shape[0]", _, 8, .int .w32 true, params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mO_partial.shape[3]", _, 16, .int .w32 true, params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, FlashAttentionForwardCombine_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;>
      exact ⟨rfl, by simp [Spec.TensorLayout.of, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBuffer, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual]; try norm_num⟩

/-! ## 2. Runtime Oracle Contract (`SafeRun`) -/

/-- Runtime oracle contract for `FlashAttentionForwardCombine`: `rv.spec` agrees with `sz` on
`B`, `H`, `seqlen_q`, and `numSplits`, every 32-bit shared memory cell is a valid `f32` value
(finite, ±∞, or NaN), and `mLSE_partial` sits within the 64-bit address space. -/
def SafeRun (L : Launch 𝕜) (_M₀ : Mem 𝕜) (sz : Sizes) (rv : RunVal 𝕜) : Prop :=
  sz.B < 2 ^ 31 ∧
  rv.spec "sz.B" [] = some (.int sz.B) ∧
  rv.spec "sz.H" [] = some (.int sz.H) ∧
  (∀ b : Fin sz.B, rv.spec "sz.seqlen_q" [b.val] = some (.int (sz.seqlen_q b))) ∧
  (∀ b : Fin sz.B, rv.spec "sz.numSplits" [b.val] = some (.int (sz.numSplits b))) ∧
  (∀ a : ℤ, ∃ v : Val 𝕜, rv.initShared a .w32 = some v ∧
    ((FP.elem .f32 false v).isSome ∨ FP.isNaN .f32 false v = true)) ∧
  (∀ (b : Fin sz.B) (s : Fin (sz.numSplits b)) (h : Fin sz.H) (r : Fin (sz.seqlen_q b)),
    paramInt L 56 .w64 + ((r.val : ℤ) + (s.val : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
      (h.val : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
      (b.val : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4 < 2 ^ 64)

/-! ## 3. Precondition Extraction & Layout Address Lemmas -/

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (i : (memSpec (𝕜 := 𝕜)).In sz) where
  -- mO_partial (param 0)
  hload_0   : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hint_0    : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  hload_8   : MemRead.load L.param 8 .w32 = some (.int (paramInt L 8 .w32))
  hload_16  : MemRead.load L.param 16 .w32 = some (.int (paramInt L 16 .w32))
  hload_24  : MemRead.load L.param 24 .w64 = some (.int (paramInt L 24 .w64))
  hint_24   : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64)
  hload_32  : MemRead.load L.param 32 .w64 = some (.int (paramInt L 32 .w64))
  hint_32   : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64)
  hload_40  : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hint_40   : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  hload_48  : MemRead.load L.param 48 .w64 = some (.int (paramInt L 48 .w64))
  hint_48   : MemRead.intAt? L.param 48 .w64 = some (paramInt L 48 .w64)
  -- mLSE_partial (param 1)
  hload_56  : MemRead.load L.param 56 .w64 = some (.int (paramInt L 56 .w64))
  hint_56   : MemRead.intAt? L.param 56 .w64 = some (paramInt L 56 .w64)
  hload_68  : MemRead.load L.param 68 .w32 = some (.int (paramInt L 68 .w32))
  hload_80  : MemRead.load L.param 80 .w64 = some (.int (paramInt L 80 .w64))
  hint_80   : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64)
  hload_88  : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hint_88   : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hload_96  : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hint_96   : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  -- mO (param 2)
  hload_104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64))
  hint_104  : MemRead.intAt? L.param 104 .w64 = some (paramInt L 104 .w64)
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hint_136  : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  -- mLSE (param 3)
  hload_152 : MemRead.load L.param 152 .w64 = some (.int (paramInt L 152 .w64))
  hint_152  : MemRead.intAt? L.param 152 .w64 = some (paramInt L 152 .w64)
  hload_176 : MemRead.load L.param 176 .w64 = some (.int (paramInt L 176 .w64))
  hint_176  : MemRead.intAt? L.param 176 .w64 = some (paramInt L 176 .w64)
  hload_184 : MemRead.load L.param 184 .w64 = some (.int (paramInt L 184 .w64))
  hint_184  : MemRead.intAt? L.param 184 .w64 = some (paramInt L 184 .w64)
  -- seqlen_divmod (param 4)
  hload_192 : MemRead.load L.param 192 .w32 = some (.int (paramInt L 192 .w32))
  hload_196 : MemRead.load L.param 196 .w32 = some (.int (paramInt L 196 .w32))
  h196_0    : 0 ≤ paramInt L 196 .w32
  h196_lt   : paramInt L 196 .w32 < 2 ^ 32
  hload_200 : MemRead.load L.param 200 .w8 = some (.int (paramInt L 200 .w8))
  h200_0    : 0 ≤ paramInt L 200 .w8
  h200_lt   : paramInt L 200 .w8 < 2 ^ 8
  hload_201 : MemRead.load L.param 201 .w8 = some (.int (paramInt L 201 .w8))
  h201_0    : 0 ≤ paramInt L 201 .w8
  h201_lt   : paramInt L 201 .w8 < 2 ^ 8
  -- Sizes & grid
  S         : ℕ
  K         : ℕ
  hH_eq     : sz.H = 16
  hDv_eq    : sz.Dv = 128
  hseq_eq   : ∀ b : Fin sz.B, sz.seqlen_q b = S
  hspl_eq   : ∀ b : Fin sz.B, sz.numSplits b = K
  h8_eq     : paramInt L 8 .w32 = (S : ℤ)
  h16_eq    : paramInt L 16 .w32 = 16
  h68_eq    : paramInt L 68 .w32 = (K : ℤ)
  h192_eq   : paramInt L 192 .w32 = (S : ℤ)
  hK_le     : K ≤ 32
  hSH_lt    : S * 16 < 2 ^ 31
  hgx       : L.nctaid.x = (S * 16 + 7) / 8
  hgy       : L.nctaid.y = 1
  hgz       : L.nctaid.z = sz.B
  -- Alignment
  hmOp_al   : paramInt L 0 .w64 % 16 = 0
  hmOp_st0  : signedBits .w64 (paramInt L 24 .w64) % 4 = 0
  hmOp_st2  : signedBits .w64 (paramInt L 32 .w64) % 4 = 0
  hmOp_st3  : signedBits .w64 (paramInt L 40 .w64) % 4 = 0
  hmOp_st4  : signedBits .w64 (paramInt L 48 .w64) % 4 = 0
  hmO_al    : paramInt L 104 .w64 % 8 = 0
  hmO_st0   : signedBits .w64 (paramInt L 128 .w64) % 4 = 0
  hmO_st2   : signedBits .w64 (paramInt L 136 .w64) % 4 = 0
  hmO_st3   : signedBits .w64 (paramInt L 144 .w64) % 4 = 0
  -- FastDivmodV2 for seqlen_divmod
  hdivmod   : 1 ≤ S → ∀ n : ℕ, n < 2 ^ 31 →
    let high : ℤ := ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32
    ((((n : ℤ) - high) / 2 ^ (paramInt L 200 .w8).toNat + high) / 2 ^ (paramInt L 201 .w8).toNat) =
      ((n / S : ℕ) : ℤ)
  -- mLSE_partial memory loads (for cutLine 148)
  hmLSEp_load : ∀ (b : Fin sz.B) (s : Fin (sz.numSplits b)) (h : Fin sz.H) (r : Fin (sz.seqlen_q b)),
    let addr : ℤ := paramInt L 56 .w64 + ((r.val : ℤ) +
      (s.val : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
      (h.val : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
      (b.val : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4
    0 ≤ addr ∧ ∃ v : Val 𝕜, M₀.load addr.toNat .w32 = some v ∧ (FP.elem .f32 false v).isSome

private abbrev p0n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_0"
private abbrev p1n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_1"
private abbrev p2n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_2"
private abbrev p3n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_3"
private abbrev p4n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_4"
private abbrev p5n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_5"
private abbrev p8n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_8"
private abbrev p9n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_9"

set_option maxRecDepth 4096 in
private theorem h_find_p0 : params.find? (·.name == p0n) = some ⟨p0n, 0, 56⟩ := rfl
set_option maxRecDepth 4096 in
private theorem h_find_p1 : params.find? (·.name == p1n) = some ⟨p1n, 56, 48⟩ := rfl
set_option maxRecDepth 4096 in
private theorem h_find_p2 : params.find? (·.name == p2n) = some ⟨p2n, 104, 48⟩ := rfl
set_option maxRecDepth 4096 in
private theorem h_find_p3 : params.find? (·.name == p3n) = some ⟨p3n, 152, 40⟩ := rfl
set_option maxRecDepth 4096 in
private theorem h_find_p4 : params.find? (·.name == p4n) = some ⟨p4n, 192, 12⟩ := rfl
set_option maxRecDepth 4096 in
private theorem h_find_p5 : params.find? (·.name == p5n) = some ⟨p5n, 204, 4⟩ := rfl
set_option maxRecDepth 4096 in
private theorem h_find_p8 : params.find? (·.name == p8n) = some ⟨p8n, 224, 4⟩ := rfl
set_option maxRecDepth 4096 in
private theorem h_find_p9 : params.find? (·.name == p9n) = some ⟨p9n, 228, 4⟩ := rfl

-- Binding lookup helpers for `lowered_simp`
private theorem h_mOp_sh0_str : ((Layout.Expr.var "mO_partial.shape").get (Layout.Expr.lit 0)).toString = "mO_partial.shape[0]" := rfl
private theorem h_mOp_sh1_str : ((Layout.Expr.var "mO_partial.shape").get (Layout.Expr.lit 1)).toString = "mO_partial.shape[1]" := rfl
private theorem h_mOp_sh2_str : ((Layout.Expr.var "mO_partial.shape").get (Layout.Expr.lit 2)).toString = "mO_partial.shape[2]" := rfl
private theorem h_mOp_sh3_str : ((Layout.Expr.var "mO_partial.shape").get (Layout.Expr.lit 3)).toString = "mO_partial.shape[3]" := rfl
private theorem h_mOp_sh4_str : ((Layout.Expr.var "mO_partial.shape").get (Layout.Expr.lit 4)).toString = "mO_partial.shape[4]" := rfl
private theorem h_mOp_st0_str : ((Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 0)).toString = "mO_partial.stride[0]" := rfl
private theorem h_mOp_st1_str : ((Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 1)).toString = "mO_partial.stride[1]" := rfl
private theorem h_mOp_st2_str : ((Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 2)).toString = "mO_partial.stride[2]" := rfl
private theorem h_mOp_st3_str : ((Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 3)).toString = "mO_partial.stride[3]" := rfl
private theorem h_mOp_st4_str : ((Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 4)).toString = "mO_partial.stride[4]" := rfl
private theorem h_mLSEp_sh0_str : ((Layout.Expr.var "mLSE_partial.shape").get (Layout.Expr.lit 0)).toString = "mLSE_partial.shape[0]" := rfl
private theorem h_mLSEp_sh1_str : ((Layout.Expr.var "mLSE_partial.shape").get (Layout.Expr.lit 1)).toString = "mLSE_partial.shape[1]" := rfl
private theorem h_mLSEp_sh2_str : ((Layout.Expr.var "mLSE_partial.shape").get (Layout.Expr.lit 2)).toString = "mLSE_partial.shape[2]" := rfl
private theorem h_mLSEp_st0_str : ((Layout.Expr.var "mLSE_partial.stride").get (Layout.Expr.lit 0)).toString = "mLSE_partial.stride[0]" := rfl
private theorem h_mLSEp_st1_str : ((Layout.Expr.var "mLSE_partial.stride").get (Layout.Expr.lit 1)).toString = "mLSE_partial.stride[1]" := rfl
private theorem h_mLSEp_st2_str : ((Layout.Expr.var "mLSE_partial.stride").get (Layout.Expr.lit 2)).toString = "mLSE_partial.stride[2]" := rfl
private theorem h_mLSEp_st3_str : ((Layout.Expr.var "mLSE_partial.stride").get (Layout.Expr.lit 3)).toString = "mLSE_partial.stride[3]" := rfl
private theorem h_mO_st0_str : ((Layout.Expr.var "mO.stride").get (Layout.Expr.lit 0)).toString = "mO.stride[0]" := rfl
private theorem h_mO_st1_str : ((Layout.Expr.var "mO.stride").get (Layout.Expr.lit 1)).toString = "mO.stride[1]" := rfl
private theorem h_mO_st2_str : ((Layout.Expr.var "mO.stride").get (Layout.Expr.lit 2)).toString = "mO.stride[2]" := rfl
private theorem h_mO_st3_str : ((Layout.Expr.var "mO.stride").get (Layout.Expr.lit 3)).toString = "mO.stride[3]" := rfl
private theorem h_mLSE_st0_str : ((Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 0)).toString = "mLSE.stride[0]" := rfl
private theorem h_mLSE_st1_str : ((Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 1)).toString = "mLSE.stride[1]" := rfl
private theorem h_mLSE_st2_str : ((Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 2)).toString = "mLSE.stride[2]" := rfl

private theorem h_b_mOp : binding "mO_partial" = some (.param p0n 0 (.pointer (.float .fp32))) := rfl
private theorem h_b_mOp_sh0 : binding "mO_partial.shape[0]" = some (.param p0n 8 (.int .w32 true)) := rfl
private theorem h_b_mOp_sh1 : binding "mO_partial.shape[1]" = some (.compileTime 128) := rfl
private theorem h_b_mOp_sh2 : binding "mO_partial.shape[2]" = some (.param p0n 12 (.int .w32 true)) := rfl
private theorem h_b_mOp_sh3 : binding "mO_partial.shape[3]" = some (.param p0n 16 (.int .w32 true)) := rfl
private theorem h_b_mOp_sh4 : binding "mO_partial.shape[4]" = some (.param p0n 20 (.int .w32 true)) := rfl
private theorem h_b_mOp_st0 : binding "mO_partial.stride[0]" = some (.param p0n 24 (.int .w64 true)) := rfl
private theorem h_b_mOp_st1 : binding "mO_partial.stride[1]" = some (.compileTime 1) := rfl
private theorem h_b_mOp_st2 : binding "mO_partial.stride[2]" = some (.param p0n 32 (.int .w64 true)) := rfl
private theorem h_b_mOp_st3 : binding "mO_partial.stride[3]" = some (.param p0n 40 (.int .w64 true)) := rfl
private theorem h_b_mOp_st4 : binding "mO_partial.stride[4]" = some (.param p0n 48 (.int .w64 true)) := rfl
private theorem h_b_mLSEp : binding "mLSE_partial" = some (.param p1n 0 (.pointer (.float .fp32))) := rfl
private theorem h_b_mLSEp_sh0 : binding "mLSE_partial.shape[0]" = some (.param p1n 8 (.int .w32 true)) := rfl
private theorem h_b_mLSEp_sh1 : binding "mLSE_partial.shape[1]" = some (.param p1n 12 (.int .w32 true)) := rfl
private theorem h_b_mLSEp_sh2 : binding "mLSE_partial.shape[2]" = some (.param p1n 16 (.int .w32 true)) := rfl
private theorem h_b_mLSEp_st0 : binding "mLSE_partial.stride[0]" = some (.compileTime 1) := rfl
private theorem h_b_mLSEp_st1 : binding "mLSE_partial.stride[1]" = some (.param p1n 24 (.int .w64 true)) := rfl
private theorem h_b_mLSEp_st2 : binding "mLSE_partial.stride[2]" = some (.param p1n 32 (.int .w64 true)) := rfl
private theorem h_b_mLSEp_st3 : binding "mLSE_partial.stride[3]" = some (.param p1n 40 (.int .w64 true)) := rfl
private theorem h_b_mO : binding "mO" = some (.param p2n 0 (.pointer (.float .bf16))) := rfl
private theorem h_b_mO_st0 : binding "mO.stride[0]" = some (.param p2n 24 (.int .w64 true)) := rfl
private theorem h_b_mO_st1 : binding "mO.stride[1]" = some (.compileTime 1) := rfl
private theorem h_b_mO_st2 : binding "mO.stride[2]" = some (.param p2n 32 (.int .w64 true)) := rfl
private theorem h_b_mO_st3 : binding "mO.stride[3]" = some (.param p2n 40 (.int .w64 true)) := rfl
private theorem h_b_mLSE : binding "mLSE" = some (.param p3n 0 (.pointer (.float .fp32))) := rfl
private theorem h_b_mLSE_st0 : binding "mLSE.stride[0]" = some (.compileTime 1) := rfl
private theorem h_b_mLSE_st1 : binding "mLSE.stride[1]" = some (.param p3n 24 (.int .w64 true)) := rfl
private theorem h_b_mLSE_st2 : binding "mLSE.stride[2]" = some (.param p3n 32 (.int .w64 true)) := rfl
private theorem h_b_cuseq : binding "cu_seqlens.given" = some (.compileTime 0) := rfl
private theorem h_b_seqused : binding "seqused.given" = some (.compileTime 0) := rfl
private theorem h_b_nsd : binding "num_splits_dynamic_ptr.given" = some (.compileTime 0) := rfl
private theorem h_b_num_head : binding "num_head" = some (.compileTime 16) := rfl
private theorem h_b_max_splits : binding "max_splits" = some (.compileTime 32) := rfl
private theorem h_b_tile_m : binding "tile_m" = some (.compileTime 8) := rfl
private theorem h_b_ts_nb : binding "tile_sched_params.num_block" = some (.param p8n 0 (.int .w32 true)) := rfl
private theorem h_b_ts_nh : binding "tile_sched_params.num_head" = some (.compileTime 1) := rfl
private theorem h_b_ts_ns : binding "tile_sched_params.num_splits" = some (.compileTime 1) := rfl
private theorem h_b_ts_nba : binding "tile_sched_params.num_batch" = some (.param p9n 0 (.int .w32 true)) := rfl
private theorem h_b_sd_div : binding "seqlen_divmod.divisor" = some (.param p5n 0 (.int .w32 true)) := rfl
private theorem h_b_sd_ediv : binding "seqlen_divmod.encodedDivisor" = some (.param p4n 0 (.int .w32 true)) := rfl
private theorem h_b_sd_mul : binding "seqlen_divmod.multiplier" = some (.param p4n 4 (.int .w32 false)) := rfl
private theorem h_b_sd_s1 : binding "seqlen_divmod.shift1" = some (.param p4n 8 (.int .w8 false)) := rfl
private theorem h_b_sd_s2 : binding "seqlen_divmod.shift2" = some (.param p4n 9 (.int .w8 false)) := rfl

private theorem eval_mLSE_partial_addr {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (h56 : MemRead.intAt? L.param 56 .w64 = some (paramInt L 56 .w64))
    (h80 : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64))
    (h88 : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64))
    (h96 : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64))
    (b s h r : ℕ) :
    Spec.Lowering.eval binding params L M₀
      (Layout.Expr.var "mLSE_partial" +
        Layout.Expr.ite (Layout.Expr.var "cu_seqlens.given")
          ((Layout.Expr.get (Layout.Expr.var "cu_seqlens") (b : Layout.Expr) + (r : Layout.Expr)) *
              (Layout.Expr.var "mLSE_partial.stride").get (Layout.Expr.lit 0) +
            (s : Layout.Expr) * (Layout.Expr.var "mLSE_partial.stride").get (Layout.Expr.lit 1) +
            (h : Layout.Expr) * (Layout.Expr.var "mLSE_partial.stride").get (Layout.Expr.lit 2))
          ((r : Layout.Expr) * (Layout.Expr.var "mLSE_partial.stride").get (Layout.Expr.lit 0) +
            (s : Layout.Expr) * (Layout.Expr.var "mLSE_partial.stride").get (Layout.Expr.lit 1) +
            (h : Layout.Expr) * (Layout.Expr.var "mLSE_partial.stride").get (Layout.Expr.lit 2) +
            (b : Layout.Expr) * (Layout.Expr.var "mLSE_partial.stride").get (Layout.Expr.lit 3))) =
      some (.pointer (paramInt L 56 .w64 + ((r : ℤ) +
        (s : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
        (h : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4) (.float .fp32)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, h_find_p1,
    h_b_cuseq, h_b_mLSEp, h_mLSEp_st0_str, h_mLSEp_st1_str, h_mLSEp_st2_str, h_mLSEp_st3_str,
    h_b_mLSEp_st0, h_b_mLSEp_st1, h_b_mLSEp_st2, h_b_mLSEp_st3, h56, h80, h88, h96]
  rfl

private theorem eval_mO_partial_addr {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (h0 : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64))
    (h24 : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64))
    (h32 : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64))
    (h40 : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64))
    (h48 : MemRead.intAt? L.param 48 .w64 = some (paramInt L 48 .w64))
    (b s r h e : ℕ) :
    Spec.Lowering.eval binding params L M₀
      (Layout.Expr.var "mO_partial" +
        Layout.Expr.ite (Layout.Expr.var "cu_seqlens.given")
          ((Layout.Expr.get (Layout.Expr.var "cu_seqlens") (b : Layout.Expr) + (r : Layout.Expr)) *
              (Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 0) +
            (e : Layout.Expr) * (Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 1) +
            (s : Layout.Expr) * (Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 2) +
            (h : Layout.Expr) * (Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 3))
          ((r : Layout.Expr) * (Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 0) +
            (e : Layout.Expr) * (Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 1) +
            (s : Layout.Expr) * (Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 2) +
            (h : Layout.Expr) * (Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 3) +
            (b : Layout.Expr) * (Layout.Expr.var "mO_partial.stride").get (Layout.Expr.lit 4))) =
      some (.pointer (paramInt L 0 .w64 + ((r : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
        (e : ℤ) + (s : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
        (h : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 48 .w64)) * 4) (.float .fp32)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, h_find_p0,
    h_b_cuseq, h_b_mOp, h_mOp_st0_str, h_mOp_st1_str, h_mOp_st2_str, h_mOp_st3_str, h_mOp_st4_str,
    h_b_mOp_st0, h_b_mOp_st1, h_b_mOp_st2, h_b_mOp_st3, h_b_mOp_st4, h0, h24, h32, h40, h48]
  rfl

private theorem eval_mO_addr {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (h104 : MemRead.intAt? L.param 104 .w64 = some (paramInt L 104 .w64))
    (h128 : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64))
    (h136 : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64))
    (h144 : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64))
    (b r h e : ℕ) :
    Spec.Lowering.eval binding params L M₀
      (Layout.Expr.var "mO" +
        Layout.Expr.ite (Layout.Expr.var "cu_seqlens.given")
          ((Layout.Expr.get (Layout.Expr.var "cu_seqlens") (b : Layout.Expr) + (r : Layout.Expr)) *
              (Layout.Expr.var "mO.stride").get (Layout.Expr.lit 0) +
            (e : Layout.Expr) * (Layout.Expr.var "mO.stride").get (Layout.Expr.lit 1) +
            (h : Layout.Expr) * (Layout.Expr.var "mO.stride").get (Layout.Expr.lit 2))
          ((r : Layout.Expr) * (Layout.Expr.var "mO.stride").get (Layout.Expr.lit 0) +
            (e : Layout.Expr) * (Layout.Expr.var "mO.stride").get (Layout.Expr.lit 1) +
            (h : Layout.Expr) * (Layout.Expr.var "mO.stride").get (Layout.Expr.lit 2) +
            (b : Layout.Expr) * (Layout.Expr.var "mO.stride").get (Layout.Expr.lit 3))) =
      some (.pointer (paramInt L 104 .w64 + ((r : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
        (e : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2) (.float .bf16)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, h_find_p2,
    h_b_cuseq, h_b_mO, h_mO_st0_str, h_mO_st1_str, h_mO_st2_str, h_mO_st3_str,
    h_b_mO_st0, h_b_mO_st1, h_b_mO_st2, h_b_mO_st3, h104, h128, h136, h144]
  rfl

private theorem eval_mLSE_addr {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (h152 : MemRead.intAt? L.param 152 .w64 = some (paramInt L 152 .w64))
    (h176 : MemRead.intAt? L.param 176 .w64 = some (paramInt L 176 .w64))
    (h184 : MemRead.intAt? L.param 184 .w64 = some (paramInt L 184 .w64))
    (b h r : ℕ) :
    Spec.Lowering.eval binding params L M₀
      (Layout.Expr.var "mLSE" +
        Layout.Expr.ite (Layout.Expr.var "cu_seqlens.given")
          ((Layout.Expr.get (Layout.Expr.var "cu_seqlens") (b : Layout.Expr) + (r : Layout.Expr)) *
              (Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 0) +
            (h : Layout.Expr) * (Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 1))
          ((r : Layout.Expr) * (Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 0) +
            (h : Layout.Expr) * (Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 1) +
            (b : Layout.Expr) * (Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 2))) =
      some (.pointer (paramInt L 152 .w64 + ((r : ℤ) +
        (h : ℤ) * signedBits .w64 (paramInt L 176 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 184 .w64)) * 4) (.float .fp32)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, h_find_p3,
    h_b_cuseq, h_b_mLSE, h_mLSE_st0_str, h_mLSE_st1_str, h_mLSE_st2_str,
    h_b_mLSE_st0, h_b_mLSE_st1, h_b_mLSE_st2, h152, h176, h184]
  rfl

private theorem extract_nctaid_z {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    L.nctaid.z = sz.B := by
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionForwardCombine_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨hB_in, _, _, _, _, _, _, hGrid_in, _, hNumBat, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, Option.isSome_some, srcVarFromOpt, h_find_p0, h_find_p8, h_find_p9,
    h_b_cuseq, h_b_ts_nb, h_b_ts_nh, h_b_ts_ns, h_b_ts_nba, h_mOp_sh4_str, h_b_mOp_sh4] at hB_in hGrid_in hNumBat
  cases h228 : MemRead.intAt? L.param 228 .w32 with
  | none => simp [h228] at hGrid_in
  | some v228 =>
    cases h20 : MemRead.intAt? L.param 20 .w32 with
    | none => simp [h20] at hB_in
    | some v20 =>
      lowered_simp [h228, h20] at hGrid_in hNumBat hB_in
      omega

set_option maxRecDepth 8192 in
private def extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hBpos : 0 < sz.B)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz i := by
  have ⟨hl0, hi0, h0_0, h0_lt⟩ := hL.intParam_facts (off := 0) (w := .w64) (by decide) (by decide)
  have ⟨hl8, hi8, h8_0, h8_lt⟩ := hL.intParam_facts (off := 8) (w := .w32) (by decide) (by decide)
  have ⟨hl16, hi16, h16_0, h16_lt⟩ := hL.intParam_facts (off := 16) (w := .w32) (by decide) (by decide)
  have ⟨hl24, hi24, h24_0, h24_lt⟩ := hL.intParam_facts (off := 24) (w := .w64) (by decide) (by decide)
  have ⟨hl32, hi32, h32_0, h32_lt⟩ := hL.intParam_facts (off := 32) (w := .w64) (by decide) (by decide)
  have ⟨hl40, hi40, h40_0, h40_lt⟩ := hL.intParam_facts (off := 40) (w := .w64) (by decide) (by decide)
  have ⟨hl48, hi48, h48_0, h48_lt⟩ := hL.intParam_facts (off := 48) (w := .w64) (by decide) (by decide)
  have ⟨hl56, hi56, h56_0, h56_lt⟩ := hL.intParam_facts (off := 56) (w := .w64) (by decide) (by decide)
  have ⟨hl68, hi68, h68_0, h68_lt⟩ := hL.intParam_facts (off := 68) (w := .w32) (by decide) (by decide)
  have ⟨hl80, hi80, h80_0, h80_lt⟩ := hL.intParam_facts (off := 80) (w := .w64) (by decide) (by decide)
  have ⟨hl88, hi88, h88_0, h88_lt⟩ := hL.intParam_facts (off := 88) (w := .w64) (by decide) (by decide)
  have ⟨hl96, hi96, h96_0, h96_lt⟩ := hL.intParam_facts (off := 96) (w := .w64) (by decide) (by decide)
  have ⟨hl104, hi104, h104_0, h104_lt⟩ := hL.intParam_facts (off := 104) (w := .w64) (by decide) (by decide)
  have ⟨hl128, hi128, h128_0, h128_lt⟩ := hL.intParam_facts (off := 128) (w := .w64) (by decide) (by decide)
  have ⟨hl136, hi136, h136_0, h136_lt⟩ := hL.intParam_facts (off := 136) (w := .w64) (by decide) (by decide)
  have ⟨hl144, hi144, h144_0, h144_lt⟩ := hL.intParam_facts (off := 144) (w := .w64) (by decide) (by decide)
  have ⟨hl152, hi152, h152_0, h152_lt⟩ := hL.intParam_facts (off := 152) (w := .w64) (by decide) (by decide)
  have ⟨hl176, hi176, h176_0, h176_lt⟩ := hL.intParam_facts (off := 176) (w := .w64) (by decide) (by decide)
  have ⟨hl184, hi184, h184_0, h184_lt⟩ := hL.intParam_facts (off := 184) (w := .w64) (by decide) (by decide)
  have ⟨hl192, hi192, h192_0, h192_lt⟩ := hL.intParam_facts (off := 192) (w := .w32) (by decide) (by decide)
  have ⟨hl196, hi196, h196_0, h196_lt⟩ := hL.intParam_facts (off := 196) (w := .w32) (by decide) (by decide)
  have ⟨hl200, hi200, h200_0, h200_lt⟩ := hL.intParam_facts (off := 200) (w := .w8) (by decide) (by decide)
  have ⟨hl201, hi201, h201_0, h201_lt⟩ := hL.intParam_facts (off := 201) (w := .w8) (by decide) (by decide)
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionForwardCombine_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨hB_in, hH_in, hDv_in, _, hmLSEp_in, hSeq_in, hSpl_in, hGrid_in,
    hNumBlk, hNumBat, hNH_eq, hSpl_le, _, hSD_div, _, _, hFDV2_seq, _, _, hFDV2_enc, _, _,
    hAl_mOp, hAl_mO, hSH_bound, _⟩
  -- Unpack param loads for non-summary params (20, 204, 224, 228) directly from the lowering equalities
  dsimp only [Layout.Expr.fastDivmodV2Encoding] at hFDV2_enc
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, Option.isSome_some, srcVarFromOpt,
    show "seqlen_divmod" ++ ".divisor" = "seqlen_divmod.divisor" from rfl,
    show "seqlen_divmod" ++ ".encodedDivisor" = "seqlen_divmod.encodedDivisor" from rfl,
    h_find_p0, h_find_p1, h_find_p4, h_find_p5, h_find_p8, h_find_p9,
    h_b_cuseq, h_b_seqused, h_b_nsd, h_b_num_head, h_b_max_splits, h_b_tile_m,
    h_b_ts_nb, h_b_ts_nh, h_b_ts_ns, h_b_ts_nba,
    h_mOp_sh0_str, h_mOp_sh1_str, h_mOp_sh3_str, h_mOp_sh4_str, h_mLSEp_sh1_str,
    h_b_mOp_sh0, h_b_mOp_sh1, h_b_mOp_sh3, h_b_mOp_sh4, h_b_mLSEp_sh1,
    h_b_sd_div, h_b_sd_ediv, hi8, hi16, hi68, hi192] at hB_in hH_in hDv_in hSeq_in hSpl_in hGrid_in hNumBlk hNumBat hNH_eq hSpl_le hSD_div hFDV2_enc hSH_bound
  have h16_signed : signedBits .w32 (paramInt L 16 .w32) = 16 := by omega
  have h16_eq : paramInt L 16 .w32 = 16 := by
    have ⟨_, hs⟩ := (signedBits_nonneg_iff_of_fits h16_0 h16_lt).mp (by omega)
    omega
  have hH_eq : sz.H = 16 := by omega
  have hDv_eq : sz.Dv = 128 := by omega
  -- Extract S and K from signedBits of param 8 and param 68 using hBpos
  have h8_nn : 0 ≤ signedBits .w32 (paramInt L 8 .w32) := by
    have h0 := hSeq_in ⟨0, hBpos⟩; omega
  have ⟨h8_31, h8_s⟩ := (signedBits_nonneg_iff_of_fits h8_0 h8_lt).mp h8_nn
  set S : ℕ := (paramInt L 8 .w32).toNat
  have h8_eq : paramInt L 8 .w32 = (S : ℤ) := by dsimp [S]; omega
  have hSH_lt : S * 16 < 2 ^ 31 := by
    rw [h8_s, h16_signed, h8_eq] at hSH_bound; omega
  have hseq_eq : ∀ b : Fin sz.B, sz.seqlen_q b = S := fun b => by
    have hb := hSeq_in b; omega
  have h68_s_le : signedBits .w32 (paramInt L 68 .w32) ≤ 32 := by omega
  have h68_nn : 0 ≤ signedBits .w32 (paramInt L 68 .w32) := by
    have h0 := hSpl_in ⟨0, hBpos⟩; omega
  have ⟨h68_31, h68_s⟩ := (signedBits_nonneg_iff_of_fits h68_0 h68_lt).mp h68_nn
  set K : ℕ := (paramInt L 68 .w32).toNat
  have h68_eq : paramInt L 68 .w32 = (K : ℤ) := by dsimp [K]; omega
  have hK_le : K ≤ 32 := by omega
  have hspl_eq : ∀ b : Fin sz.B, sz.numSplits b = K := fun b => by
    have hb := hSpl_in b; omega
  -- Extract seqlen_divmod.divisor (offset 204) and encodedDivisor (offset 192)
  have h192_signed : signedBits .w32 (paramInt L 192 .w32) = (S : ℤ) := by
    cases h204 : MemRead.intAt? L.param 204 .w32 with
    | none => simp [h204] at hSD_div
    | some v204 =>
      lowered_simp [h204] at hSD_div hFDV2_enc
      omega
  have h192_eq : paramInt L 192 .w32 = (S : ℤ) := by
    have ⟨_, hs⟩ := (signedBits_nonneg_iff_of_fits h192_0 h192_lt).mp (by omega)
    omega
  -- Grid dims
  have hgx : L.nctaid.x = (S * 16 + 7) / 8 := by
    cases h224 : MemRead.intAt? L.param 224 .w32 with
    | none => simp [h224] at hGrid_in
    | some v224 =>
      lowered_simp [h224] at hGrid_in hNumBlk
      rw [h8_s, h16_signed, h8_eq, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hNumBlk
      omega
  have hgy : L.nctaid.y = 1 := by omega
  have hgz : L.nctaid.z = sz.B := by
    cases h228 : MemRead.intAt? L.param 228 .w32 with
    | none => simp [h228] at hGrid_in
    | some v228 =>
      cases h20 : MemRead.intAt? L.param 20 .w32 with
      | none => simp [h20] at hB_in
      | some v20 =>
        lowered_simp [h228, h20] at hGrid_in hNumBat hB_in
        omega
  -- Alignment
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, Option.isSome_some, srcVarFromOpt, h_find_p0, h_find_p2,
    h_b_cuseq, h_b_mOp, h_b_mO,
    h_mOp_st0_str, h_mOp_st2_str, h_mOp_st3_str, h_mOp_st4_str,
    h_mO_st0_str, h_mO_st2_str, h_mO_st3_str,
    h_b_mOp_st0, h_b_mOp_st2, h_b_mOp_st3, h_b_mOp_st4,
    h_b_mO_st0, h_b_mO_st2, h_b_mO_st3,
    hi0, hi24, hi32, hi40, hi48, hi104, hi128, hi136, hi144] at hAl_mOp hAl_mO
  have hmOp_al : paramInt L 0 .w64 % 16 = 0 := Int.dvd_iff_emod_eq_zero.mp hAl_mOp.1
  have hmOp_st0 : signedBits .w64 (paramInt L 24 .w64) % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp hAl_mOp.2.1
  have hmOp_st2 : signedBits .w64 (paramInt L 32 .w64) % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp hAl_mOp.2.2.1
  have hmOp_st3 : signedBits .w64 (paramInt L 40 .w64) % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp hAl_mOp.2.2.2.1
  have hmOp_st4 : signedBits .w64 (paramInt L 48 .w64) % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp hAl_mOp.2.2.2.2
  have hmO_al : paramInt L 104 .w64 % 8 = 0 := Int.dvd_iff_emod_eq_zero.mp hAl_mO.1
  have hmO_st0 : signedBits .w64 (paramInt L 128 .w64) % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp hAl_mO.2.1
  have hmO_st2 : signedBits .w64 (paramInt L 136 .w64) % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp hAl_mO.2.2.1
  have hmO_st3 : signedBits .w64 (paramInt L 144 .w64) % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp hAl_mO.2.2.2
  -- FastDivmodV2 for seqlen_divmod
  have hdivmod : 1 ≤ S → ∀ n : ℕ, n < 2 ^ 31 →
      let high : ℤ := ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32
      ((((n : ℤ) - high) / 2 ^ (paramInt L 200 .w8).toNat + high) / 2 ^ (paramInt L 201 .w8).toNat) =
        ((n / S : ℕ) : ℤ) := by
    intro hS1 n hn
    dsimp only [Layout.Expr.fastDivmodV2] at hFDV2_seq
    have hfn := hFDV2_seq ⟨⟨n, hn⟩, PUnit.unit⟩
    have hpow1_pos : (0 : ℤ) < 2 ^ (paramInt L 200 .w8).toNat := by positivity
    have hpow2_pos : (0 : ℤ) < 2 ^ (paramInt L 201 .w8).toNat := by positivity
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, Option.isSome_some, srcVarFromOpt, h_find_p4, h_find_p5,
      show "seqlen_divmod" ++ ".divisor" = "seqlen_divmod.divisor" from rfl,
      show "seqlen_divmod" ++ ".multiplier" = "seqlen_divmod.multiplier" from rfl,
      show "seqlen_divmod" ++ ".shift1" = "seqlen_divmod.shift1" from rfl,
      show "seqlen_divmod" ++ ".shift2" = "seqlen_divmod.shift2" from rfl,
      h_b_sd_div, h_b_sd_mul, h_b_sd_s1, h_b_sd_s2, hi196, hi200, hi201,
      show ¬(paramInt L 200 .w8 < 0) by omega, show ¬(paramInt L 201 .w8 < 0) by omega,
      ne_of_gt hpow1_pos, ne_of_gt hpow2_pos] at hfn
    cases h204 : MemRead.intAt? L.param 204 .w32 with
    | none => simp [h204] at hSD_div
    | some v204 =>
      lowered_simp [h204] at hSD_div hfn
      have hdiv_eq : signedBits .w32 v204 = (S : ℤ) := by omega
      rw [hdiv_eq] at hfn
      have hS0 : (S : ℤ) ≠ 0 := by omega
      have hS1z : (1 : ℤ) ≤ (S : ℤ) := by omega
      have hnotlt : ¬((S : ℤ) < 1) := by omega
      lowered_simp [h200_0, h201_0, hS0, hS1z, hnotlt] at hfn
      have hmul_nn : (0 : ℤ) ≤ (n : ℤ) * paramInt L 196 .w32 := by positivity
      have hhigh_eq : ((n : ℤ) * paramInt L 196 .w32).tdiv 4294967296 =
          ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32 := by
        rw [Int.tdiv_eq_ediv_of_nonneg hmul_nn]; norm_num
      have hhigh_le : ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32 ≤ (n : ℤ) := by
        have h196l : paramInt L 196 .w32 < 2 ^ 32 := by simp [Width.bits] at h196_lt; omega
        have : (n : ℤ) * paramInt L 196 .w32 ≤ (n : ℤ) * 2 ^ 32 := by nlinarith
        exact Int.ediv_le_of_le_mul (by positivity) (by linarith)
      have hhigh_nn : (0 : ℤ) ≤ ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32 :=
        Int.ediv_nonneg hmul_nn (by positivity)
      have hsub_nn : (0 : ℤ) ≤ (n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32 := by linarith
      have htdiv1 : ((n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32).tdiv
          (2 ^ (paramInt L 200 .w8).toNat) =
          ((n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32) / 2 ^ (paramInt L 200 .w8).toNat :=
        Int.tdiv_eq_ediv_of_nonneg hsub_nn
      have hadd_nn : (0 : ℤ) ≤
          ((n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32) / 2 ^ (paramInt L 200 .w8).toNat +
            ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32 :=
        add_nonneg (Int.ediv_nonneg hsub_nn (le_of_lt hpow1_pos)) hhigh_nn
      have htdiv2 : (((n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32) / 2 ^ (paramInt L 200 .w8).toNat +
            ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32).tdiv (2 ^ (paramInt L 201 .w8).toNat) =
          (((n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32) / 2 ^ (paramInt L 200 .w8).toNat +
            ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32) / 2 ^ (paramInt L 201 .w8).toNat :=
        Int.tdiv_eq_ediv_of_nonneg hadd_nn
      have hrhs : ((n : ℤ)).tdiv (S : ℤ) = ((n / S : ℕ) : ℤ) := by
        rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg n), Int.natCast_ediv]
      rw [hhigh_eq, htdiv1, htdiv2, hrhs] at hfn
      exact hfn
  -- mLSE_partial loads from hpre
  have hmLSEp_load : ∀ (b : Fin sz.B) (s : Fin (sz.numSplits b)) (h : Fin sz.H) (r : Fin (sz.seqlen_q b)),
      let addr : ℤ := paramInt L 56 .w64 + ((r.val : ℤ) +
        (s.val : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
        (h.val : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
        (b.val : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4
      0 ≤ addr ∧ ∃ v : Val 𝕜, M₀.load addr.toNat .w32 = some v ∧ (FP.elem .f32 false v).isSome := by
    simp only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer] at hmLSEp_in
    dsimp only [Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] at hmLSEp_in
    simp only [cast_eq, Option.map_some] at hmLSEp_in
    intro b s h r
    have hb := hmLSEp_in (Sigma.mk b (Sigma.mk s (Sigma.mk h (Sigma.mk r PUnit.unit))))
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Lowering.tensor_nil,
      Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.Lowering.instHasSpecEntryTypeα] at hb
    simp only [Spec.Layout.Expr.add_eq, Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.natCast_eq,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Spec.Lowering.absent_extendedReal, Spec.Lowering.srcValue_extendedReal,
      Bool.false_eq_true, ↓reduceIte] at hb
    have haddr := eval_mLSE_partial_addr (M₀ := M₀) hi56 hi80 hi88 hi96 b.val s.val h.val r.val
    simp only [Spec.Layout.Expr.add_eq, Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.natCast_eq] at haddr
    erw [haddr] at hb
    unfold Spec.Lowering.deref Spec.Lowering.read at hb
    simp only [SrcType.ptxWidth, show Numerics.FloatFormat.fp32.regWidth? = some Width.w32 from rfl, Option.bind_some] at hb
    by_cases hneg : paramInt L 56 .w64 + ((r.val : ℤ) + (s.val : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
        (h.val : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
        (b.val : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4 < 0
    · simp [hneg, Spec.Lowering.SrcValue.Same] at hb
    · refine ⟨by omega, ?_⟩
      simp only [hneg, ↓reduceIte] at hb
      cases hl : MemRead.load M₀ (paramInt L 56 .w64 + ((r.val : ℤ) +
          (s.val : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
          (h.val : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
          (b.val : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4).toNat .w32 with
      | none => simp [hl, Spec.Lowering.SrcValue.Same] at hb
      | some v =>
        rw [hl] at hb
        refine ⟨v, hl, ?_⟩
        cases v with
        | num fmt val =>
          simp only [Option.bind_some, SrcType.decode] at hb
          split_ifs at hb with hfmt
          · subst hfmt; simp [FP.elem, FTy.packed, FTy.fmt, FP.ofVal]
          · simp [Spec.Lowering.SrcValue.Same] at hb
        | _ => simp [Option.bind_some, SrcType.decode, Spec.Lowering.SrcValue.Same] at hb
  exact ⟨hl0, hi0, hl8, hl16, hl24, hi24, hl32, hi32, hl40, hi40, hl48, hi48,
    hl56, hi56, hl68, hl80, hi80, hl88, hi88, hl96, hi96,
    hl104, hi104, hl128, hi128, hl136, hi136, hl144, hi144,
    hl152, hi152, hl176, hi176, hl184, hi184,
    hl192, hl196, h196_0, by simp [Width.bits] at h196_lt; omega,
    hl200, h200_0, by simp [Width.bits] at h200_lt; omega,
    hl201, h201_0, by simp [Width.bits] at h201_lt; omega,
    S, K, hH_eq, hDv_eq, hseq_eq, hspl_eq, h8_eq, h16_eq, h68_eq, h192_eq,
    hK_le, hSH_lt, hgx, hgy, hgz,
    hmOp_al, hmOp_st0, hmOp_st2, hmOp_st3, hmOp_st4, hmO_al, hmO_st0, hmO_st2, hmO_st3,
    hdivmod, hmLSEp_load⟩

/-! ## 4. Modular/Bitwise/Float Evaluation Helpers & `BaseEval` -/

private abbrev s32Term (x : SymTerm) : SymTerm :=
  .app3 .selp (.app2 (.zcmp .le) (.const 2147483648) x)
    (.app2 (.zbin .sub .int) x (.const 4294967296)) x

/-! ### Reusable Arithmetic, Bitwise, & Conversion Lemmas -/

private theorem emod_add_w64 (x y : ℤ) : (x % 2 ^ 64 + y % 2 ^ 64) % 2 ^ 64 = (x + y) % 2 ^ 64 := by
  rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]

private theorem evalIntRV_cvt_nn_w32_w64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {ss ds : Bool} {a : SymTerm} {x : ℤ} (ha : evalIntRV rv env M₀ a = some x)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) :
    evalIntRV rv env M₀ (.app1 (.cvt ss .w32 ds .w64 .w64) a) = some x := by
  rw [evalIntRV_cvt ha, Option.some.injEq]
  cases ss <;> simp only [Width.bits, toSigned, Nat.reduceSub, Int.reducePow, bne_self_eq_false,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.emod_eq_of_lt hx0 (by omega : x < 4294967296),
    show ¬((2147483648 : ℤ) ≤ x) by omega, Int.emod_eq_of_lt hx0 (by omega : x < 18446744073709551616)]

private theorem evalIntRV_cvt_u8_u32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalIntRV rv env M₀ a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 8) :
    evalIntRV rv env M₀ (.app1 (.cvt false .w16 false .w32 .w32) (.app1 (.cvt false .w8 false .w16 .w16) a)) = some x := by
  have h1 : evalIntRV rv env M₀ (.app1 (.cvt false .w8 false .w16 .w16) a) = some x := by
    rw [evalIntRV_cvt ha, Option.some.injEq]
    simp only [Width.bits, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.reducePow,
      Int.emod_eq_of_lt hx0 (by omega : x < 256), Int.emod_eq_of_lt hx0 (by omega : x < 65536)]
  rw [evalIntRV_cvt h1, Option.some.injEq]
  simp only [Width.bits, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.reducePow,
    Int.emod_eq_of_lt hx0 (by omega : x < 65536), Int.emod_eq_of_lt hx0 (by omega : x < 4294967296)]

private theorem evalIntRV_add_w64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {b : Basic} {a c : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hc : evalIntRV rv env M₀ c = some y) :
    evalIntRV rv env M₀ (.app2 (.ibin .add ⟨b, .w64⟩) a c) = some ((x + y) % 2 ^ 64) := by
  rw [evalIntRV_ibin (op := .add) (t := ⟨b, .w64⟩) ha hc rfl, Option.some.injEq]
  cases b <;> simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits]
  exact toSigned_add_toSigned_emod .w64 x y

private theorem evalIntRV_mulLo_w64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {b : Basic} {a c : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hc : evalIntRV rv env M₀ c = some y) :
    evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨b, .w64⟩) a c) = some ((x * y) % 2 ^ 64) := by
  rw [evalIntRV_ibin (op := .mulLo) (t := ⟨b, .w64⟩) ha hc rfl, Option.some.injEq]
  cases b <;> simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits]
  exact toSigned_mul_toSigned_emod .w64 x y

private theorem evalIntRV_madLo_w64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {b : Basic} {a c d : SymTerm} {x y z : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hc : evalIntRV rv env M₀ c = some y)
    (hd : evalIntRV rv env M₀ d = some z) :
    evalIntRV rv env M₀ (.app3 (.madLo ⟨b, .w64⟩) a c d) = some ((x * y + z) % 2 ^ 64) := by
  rw [evalIntRV_madLo ha hc hd]; rfl

private theorem evalIntRV_shl_w64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {b : Basic} {a : SymTerm} {x c : ℤ} {k : ℕ} (hk : k ≤ 64) (hck : c = (k : ℤ))
    (ha : evalIntRV rv env M₀ a = some x) :
    evalIntRV rv env M₀ (.app2 (.shl ⟨b, .w64⟩) a (.const c)) = some ((x * 2 ^ k) % 2 ^ 64) := by
  subst hck
  rw [evalIntRV_shl ha (evalIntRV_const _ _ _ _), Option.some.injEq]
  simp only [Width.bits, Int.toNat_natCast, Nat.min_eq_left hk]

private theorem evalIntRV_udiv_w64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x d : ℕ} {c : ℤ} (hd : 0 < d) (hcd : c = (d : ℤ)) (hx : x < 2 ^ 64)
    (ha : evalIntRV rv env M₀ a = some (x : ℤ)) :
    evalIntRV rv env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) a (.const c)) = some ((x / d : ℕ) : ℤ) := by
  subst hcd
  have hd0 : (d : ℤ) ≠ 0 := by omega
  rw [evalIntRV_ibin (op := .div) (t := ⟨.u, .w64⟩) ha (evalIntRV_const _ _ _ _) (r := ((x / d : ℕ) : ℤ)) (by
    simp only [IBin.eval, ITy.read, reduceCtorEq, false_and, or_false, hd0, ↓reduceIte]
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg x), Int.natCast_ediv]), Option.some.injEq]
  have hle : x / d ≤ x := Nat.div_le_self x d
  simp only [Width.bits, Int.reducePow]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalIntRV_urem_w64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x d : ℕ} {c : ℤ} (hd : 0 < d) (hcd : c = (d : ℤ)) (hx : x < 2 ^ 64)
    (ha : evalIntRV rv env M₀ a = some (x : ℤ)) :
    evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.u, .w64⟩) a (.const c)) = some ((x % d : ℕ) : ℤ) := by
  subst hcd
  have hd0 : (d : ℤ) ≠ 0 := by omega
  rw [evalIntRV_ibin (op := .rem) (t := ⟨.u, .w64⟩) ha (evalIntRV_const _ _ _ _) (r := ((x % d : ℕ) : ℤ)) (by
    simp only [IBin.eval, ITy.read, reduceCtorEq, false_and, or_false, hd0, ↓reduceIte]
    rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg x), Int.natCast_emod]), Option.some.injEq]
  have hle : x % d ≤ x := Nat.mod_le x d
  simp only [Width.bits, Int.reducePow]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem signedBits_w64_emod (x : ℤ) : signedBits .w64 x % 2 ^ 64 = x % 2 ^ 64 := by
  unfold signedBits; split_ifs <;> simp only [Width.bits]
  rw [Int.sub_emod_right]

private theorem mod64_add {a b a' b' : ℤ} (ha : a ≡ a' [ZMOD 2 ^ 64]) (hb : b ≡ b' [ZMOD 2 ^ 64]) :
    (a + b) % 2 ^ 64 ≡ a' + b' [ZMOD 2 ^ 64] := (Int.mod_modEq _ _).trans (ha.add hb)

private theorem mod64_mul {a b a' b' : ℤ} (ha : a ≡ a' [ZMOD 2 ^ 64]) (hb : b ≡ b' [ZMOD 2 ^ 64]) :
    (a * b) % 2 ^ 64 ≡ a' * b' [ZMOD 2 ^ 64] := (Int.mod_modEq _ _).trans (ha.mul hb)

private theorem mod64_mad {a b c a' b' c' : ℤ}
    (ha : a ≡ a' [ZMOD 2 ^ 64]) (hb : b ≡ b' [ZMOD 2 ^ 64]) (hc : c ≡ c' [ZMOD 2 ^ 64]) :
    (a * b + c) % 2 ^ 64 ≡ a' * b' + c' [ZMOD 2 ^ 64] := (Int.mod_modEq _ _).trans ((ha.mul hb).add hc)

private theorem or_mul8 {q r : ℕ} (hr : r < 8) : (q * 8) ||| r = q * 8 + r := by
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_or]
  rcases lt_or_ge k 3 with hk | hk
  · obtain ⟨m, hm⟩ : (2 ^ (k + 1) : ℕ) ∣ 8 := ⟨2 ^ (2 - k), by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega⟩
    have hq0 : (q * 8).testBit k = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, bne_eq_false_iff_eq]
      have hdiv : q * 8 / 2 ^ k = q * 2 * m := by
        rw [hm, show q * (2 ^ (k + 1) * m) = (q * 2 * m) * 2 ^ k by rw [Nat.pow_succ]; ring,
          Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      rw [hdiv, show q * 2 * m = (q * m) * 2 by ring, Nat.mul_mod_left]
    have hsum : (q * 8 + r).testBit k = r.testBit k := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      have hdiv : (q * 8 + r) / 2 ^ k = q * 2 * m + r / 2 ^ k := by
        rw [hm, show q * (2 ^ (k + 1) * m) + r = r + (q * 2 * m) * 2 ^ k by rw [Nat.pow_succ]; ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.add_comm]
      rw [hdiv, show q * 2 * m = (q * m) * 2 by ring, Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [hq0, Bool.false_or, hsum]
  · obtain ⟨m, hm⟩ : (8 : ℕ) ∣ 2 ^ k := ⟨2 ^ (k - 3), by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add, Nat.add_sub_of_le hk]⟩
    have hlt_pow : r < 2 ^ k := lt_of_lt_of_le hr (by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_le_pow_right (by decide) hk)
    have hr0 : r.testBit k = false := Nat.testBit_lt_two_pow hlt_pow
    have hdiv : (q * 8 + r) / 2 ^ k = (q * 8) / 2 ^ k := by
      rw [hm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h3 : (q * 8 + r) / 8 = q := by omega
      have h4 : (q * 8) / 8 = q := by omega
      rw [h3, h4]
    have hsum : (q * 8 + r).testBit k = (q * 8).testBit k := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [hr0, Bool.or_false, hsum]

private theorem or_mul32 {q r : ℕ} (hr : r < 32) : (q * 32) ||| r = q * 32 + r := by
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_or]
  rcases lt_or_ge k 5 with hk | hk
  · obtain ⟨m, hm⟩ : (2 ^ (k + 1) : ℕ) ∣ 32 := ⟨2 ^ (4 - k), by
      rw [show (32 : ℕ) = 2 ^ 5 by decide, ← Nat.pow_add]; congr 1; omega⟩
    have hq0 : (q * 32).testBit k = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, bne_eq_false_iff_eq]
      have hdiv : q * 32 / 2 ^ k = q * 2 * m := by
        rw [hm, show q * (2 ^ (k + 1) * m) = (q * 2 * m) * 2 ^ k by rw [Nat.pow_succ]; ring,
          Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      rw [hdiv, show q * 2 * m = (q * m) * 2 by ring, Nat.mul_mod_left]
    have hsum : (q * 32 + r).testBit k = r.testBit k := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      have hdiv : (q * 32 + r) / 2 ^ k = q * 2 * m + r / 2 ^ k := by
        rw [hm, show q * (2 ^ (k + 1) * m) + r = r + (q * 2 * m) * 2 ^ k by rw [Nat.pow_succ]; ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.add_comm]
      rw [hdiv, show q * 2 * m = (q * m) * 2 by ring, Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [hq0, Bool.false_or, hsum]
  · obtain ⟨m, hm⟩ : (32 : ℕ) ∣ 2 ^ k := ⟨2 ^ (k - 5), by
      rw [show (32 : ℕ) = 2 ^ 5 by decide, ← Nat.pow_add, Nat.add_sub_of_le hk]⟩
    have hlt_pow : r < 2 ^ k := lt_of_lt_of_le hr (by rw [show (32 : ℕ) = 2 ^ 5 by decide]; exact Nat.pow_le_pow_right (by decide) hk)
    have hr0 : r.testBit k = false := Nat.testBit_lt_two_pow hlt_pow
    have hdiv : (q * 32 + r) / 2 ^ k = (q * 32) / 2 ^ k := by
      rw [hm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h3 : (q * 32 + r) / 32 = q := by omega
      have h4 : (q * 32) / 32 = q := by omega
      rw [h3, h4]
    have hsum : (q * 32 + r).testBit k = (q * 32).testBit k := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [hr0, Bool.or_false, hsum]

private theorem xor_mask_lt256 {t m : ℕ} (ht : t < 256) (hm : m < 32) :
    t ^^^ m < 256 ∧ (t ^^^ m) / 32 = t / 32 := by
  have hlt : t ^^^ m < 256 := by
    have h1 : t < 2 ^ 8 := ht
    have h2 : m < 2 ^ 8 := by omega
    exact Nat.xor_lt_two_pow h1 h2
  have hdiv : (t ^^^ m) / 32 = t / 32 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [show (32 : ℕ) = 2 ^ 5 by decide, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
    have hm0 : m.testBit (k + 5) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (by
      rw [show (32 : ℕ) = 2 ^ 5 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hm0, Bool.xor_false]
  exact ⟨hlt, hdiv⟩

/-- Evaluation of PTX `FastDivmodDivisorV2` sequence on any dividend term `a` evaluating to `n < 2^31`
when `S ≥ 1`. -/
private theorem eval_fastDivmodV2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} (F : PreFacts L M₀ sz i)
    (hp196 : env (.param 196 .w32) = some (.int (paramInt L 196 .w32)))
    (hp200 : env (.param 200 .w8) = some (.int (paramInt L 200 .w8)))
    (hp201 : env (.param 201 .w8) = some (.int (paramInt L 201 .w8)))
    {a : SymTerm} {n : ℕ} (ha : evalIntRV rv env M₀ a = some (n : ℤ))
    (hS1 : 1 ≤ F.S) (hn : n < 2 ^ 31) :
    let hiT := SymTerm.app2 (.ibin .mulHi ⟨.u, .w32⟩) (.var (.param 196 .w32)) a
    let qT := SymTerm.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) a hiT) t68) hiT) t69
    evalIntRV rv env M₀ qT = some ((n / F.S : ℕ) : ℤ) := by
  intro hiT qT
  have hp196_e : evalIntRV rv env M₀ (.var (.param 196 .w32)) = some (paramInt L 196 .w32) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp196]
  have hp200_e : evalIntRV rv env M₀ (.var (.param 200 .w8)) = some (paramInt L 200 .w8) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp200]
  have hp201_e : evalIntRV rv env M₀ (.var (.param 201 .w8)) = some (paramInt L 201 .w8) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp201]
  have ht68 : evalIntRV rv env M₀ t68 = some (paramInt L 200 .w8) := by
    rw [t68]; exact evalIntRV_cvt_u8_u32 hp200_e F.h200_0 F.h200_lt
  have ht69 : evalIntRV rv env M₀ t69 = some (paramInt L 201 .w8) := by
    rw [t69]; exact evalIntRV_cvt_u8_u32 hp201_e F.h201_0 F.h201_lt
  set high : ℤ := ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32
  have h196_0 := F.h196_0; have h196_lt := F.h196_lt
  have hmul_nn : (0 : ℤ) ≤ (n : ℤ) * paramInt L 196 .w32 := by positivity
  have hhigh_nn : 0 ≤ high := Int.ediv_nonneg hmul_nn (by positivity)
  have hhigh_le : high ≤ (n : ℤ) := by
    have : (n : ℤ) * paramInt L 196 .w32 ≤ (n : ℤ) * 2 ^ 32 := by nlinarith
    exact Int.ediv_le_of_le_mul (by positivity) (by linarith)
  have hhi : evalIntRV rv env M₀ hiT = some high := by
    rw [evalIntRV_ibin (op := .mulHi) (t := ⟨.u, .w32⟩) hp196_e ha rfl, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits]
    rw [show paramInt L 196 .w32 * (n : ℤ) = (n : ℤ) * paramInt L 196 .w32 by ring,
      Int.emod_eq_of_lt hhigh_nn (by omega)]
  have hsub : evalIntRV rv env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) a hiT) = some ((n : ℤ) - high) := by
    rw [evalIntRV_ibin (op := .sub) (t := ⟨.s, .w32⟩) ha hhi rfl, Option.some.injEq]
    simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
      show ¬((2147483648 : ℤ) ≤ (n : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ high) by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hshr_u32 : ∀ {x : ℤ} {s : ℤ}, 0 ≤ x → x < 2 ^ 32 → 0 ≤ s →
      x / 2 ^ (min s.toNat 32) = x / 2 ^ s.toNat := by
    intro x s hx0 hxl hs0
    rcases le_or_gt s.toNat 32 with hle | hgt
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (le_of_lt hgt), Int.ediv_eq_zero_of_lt hx0 hxl,
        Int.ediv_eq_zero_of_lt hx0 (lt_of_lt_of_le hxl (by exact_mod_cast Nat.pow_le_pow_right (by decide) (le_of_lt hgt)))]
  set v1 : ℤ := ((n : ℤ) - high) / 2 ^ (paramInt L 200 .w8).toNat
  have hv1_nn : 0 ≤ v1 := Int.ediv_nonneg (by omega) (by positivity)
  have hv1_le : v1 ≤ (n : ℤ) - high := Int.ediv_le_self _ (by omega)
  have hshr1 : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) a hiT) t68) = some v1 := by
    rw [evalIntRV_shr hsub ht68, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits]
    rw [hshr_u32 (by omega) (by omega) F.h200_0, Int.emod_eq_of_lt hv1_nn (by omega)]
  have hadd : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) a hiT) t68) hiT) = some (v1 + high) := by
    rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) hshr1 hhi rfl, Option.some.injEq]
    simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
      show ¬((2147483648 : ℤ) ≤ v1) by omega, show ¬((2147483648 : ℤ) ≤ high) by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [evalIntRV_shr hadd ht69, Option.some.injEq]
  simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits]
  have hdiv_le : n / F.S ≤ n := Nat.div_le_self n F.S
  rw [hshr_u32 (by omega) (by omega) F.h201_0, F.hdivmod hS1 n hn]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private def ctaKeyOf (cid : Dim3) : ℤ :=
  ((cid.z : ℤ) * 140737488355328 + (cid.y : ℤ) * 2147483648 + (cid.x : ℤ)) % 2 ^ 64

/-- Core thread/CTA term evaluations under `InGrid L 256 cid t`. -/
private structure BaseEval {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (F : PreFacts L M₀ sz i) (cid : Dim3) (t : ℕ) : Prop where
  hcy0    : cid.y = 0
  hcz_lt  : cid.z < sz.B
  hcz_31  : cid.z < 2 ^ 31
  ht_lt   : t < 256
  hidx_31 : cid.x * 8 + t / 32 < 2 ^ 31
  hctaKey : evalIntRV rv env M₀ t10 = some (ctaKeyOf cid)
  ht0     : evalIntRV rv env M₀ t0 = some ((t % 32 : ℕ) : ℤ)
  ht1     : evalIntRV rv env M₀ t1 = some ((cid.x * 8 : ℕ) : ℤ)
  ht2     : evalIntRV rv env M₀ t2 = some ((t / 32 : ℕ) : ℤ)
  ht3     : evalIntRV rv env M₀ t3 = some ((cid.x * 8 + t / 32 : ℕ) : ℤ)
  ht5     : evalIntRV rv env M₀ t5 = some 1
  ht102   : evalIntRV rv env M₀ t102 = some 0
  ht7     : evalIntRV rv env M₀ t7 = some (F.S : ℤ)
  ht8     : evalIntRV rv env M₀ t8 = some 16
  ht9     : evalIntRV rv env M₀ t9 = some ((F.S * 16 : ℕ) : ℤ)
  ht12    : evalIntRV rv env M₀ t12 = some ((F.S * 16 : ℕ) : ℤ)
  ht14    : evalIntRV rv env M₀ t14 = some ((cid.x * 8 + t / 32 : ℕ) : ℤ)
  ht15    : evalIntRV rv env M₀ t15 = some (if cid.x * 8 + t / 32 < F.S * 16 then 1 else 0)
  ht16    : evalIntRV rv env M₀ t16 = some (if cid.x * 8 + t / 32 < F.S * 16 then 1 else 0)
  ht105   : evalIntRV rv env M₀ t105 = some (if cid.x * 8 + t / 32 < F.S * 16 then 0 else 1)
  ht154   : evalIntRV rv env M₀ t154 = some (F.K : ℤ)
  ht20_in : cid.x * 8 + t / 32 < F.S * 16 → evalIntRV rv env M₀ t20 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ)
  ht25_in : cid.x * 8 + t / 32 < F.S * 16 → evalIntRV rv env M₀ t25 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ)
  ht40_in : cid.x * 8 + t / 32 < F.S * 16 → evalIntRV rv env M₀ t40 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ)
  ht41    : evalIntRV rv env M₀ t41 = some (if cid.x * 8 + t / 32 < F.S * 16 then 0 else 1)
  ht42    : evalIntRV rv env M₀ t42 = some (if cid.x * 8 + t / 32 < F.S * 16 then 1 else 0)
  ht44    : evalIntRV rv env M₀ t44 = some (((t % 32) * 4 : ℕ) : ℤ)
  ht45    : evalIntRV rv env M₀ t45 = some 0
  ht47    : evalIntRV rv env M₀ t47 = some 0
  ht48    : evalIntRV rv env M₀ t48 = some (((t % 32) * 4 : ℕ) : ℤ)
  ht22    : evalIntRV rv env M₀ t22 = some (cid.z : ℤ)

private theorem eval_base {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    (hSafe : SafeRun L M₀ sz rv) (F : PreFacts L M₀ sz i)
    {cid : Dim3} {t : ℕ} (hg : InGrid L summary.ntid cid t)
    (hcx_v : env (.sreg .ctaidX) = some (.int cid.x))
    (hcy_v : env (.sreg .ctaidY) = some (.int cid.y))
    (hcz_v : env (.sreg .ctaidZ) = some (.int cid.z))
    (htid_v : env .tid = some (.int t)) :
    BaseEval rv env F cid t := by
  obtain ⟨hB31, hspB, hspH, hspSeq, hspSpl, _, _⟩ := hSafe
  have hcx_lt_grid : cid.x < (F.S * 16 + 7) / 8 := F.hgx ▸ hg.1
  have hcy0 : cid.y = 0 := by have := hg.2.1; rw [F.hgy] at this; omega
  have hcz_lt : cid.z < sz.B := F.hgz ▸ hg.2.2.1
  have hcz_31 : cid.z < 2 ^ 31 := lt_trans hcz_lt hB31
  have ht_lt : t < 256 := hg.2.2.2
  have hSH_lt := F.hSH_lt
  have hidx_31 : cid.x * 8 + t / 32 < 2 ^ 31 := by omega
  have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, hcx_v]
  have hcy_e : evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, hcy_v]
  have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, hcz_v]
  have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, htid_v]
  have ht0 : evalIntRV rv env M₀ t0 = some ((t % 32 : ℕ) : ℤ) := by
    rw [t0, evalIntRV_ibin (op := .and) (t := ⟨.b, .w32⟩) htid_e (evalIntRV_const _ _ _ 31) rfl, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
      Int.emod_eq_of_lt (Int.natCast_nonneg t) (by omega : (t : ℤ) < 4294967296),
      show (31 : ℤ) % 4294967296 = 31 by decide, Int.toNat_natCast, show (31 : ℤ).toNat = 31 from rfl,
      show t &&& 31 = t % 32 from by rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht1 : evalIntRV rv env M₀ t1 = some ((cid.x * 8 : ℕ) : ℤ) := by
    rw [t1, evalIntRV_shl hcx_e (evalIntRV_const _ _ _ 3), Option.some.injEq]
    simp only [Width.bits, show min (3 : ℤ).toNat 32 = 3 from rfl, Int.reducePow]
    rw [show (cid.x : ℤ) * 8 = ((cid.x * 8 : ℕ) : ℤ) by push_cast; ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht2 : evalIntRV rv env M₀ t2 = some ((t / 32 : ℕ) : ℤ) := by
    rw [t2, evalIntRV_shr htid_e (evalIntRV_const _ _ _ 5), Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, show min (5 : ℤ).toNat 32 = 5 from rfl, Int.reducePow]
    rw [show (t : ℤ) / 32 = ((t / 32 : ℕ) : ℤ) by omega]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht3 : evalIntRV rv env M₀ t3 = some ((cid.x * 8 + t / 32 : ℕ) : ℤ) := by
    rw [t3, evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) ht1 ht2 rfl, Option.some.injEq]
    simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
      show ¬((2147483648 : ℤ) ≤ ((cid.x * 8 : ℕ) : ℤ)) by omega,
      show ¬((2147483648 : ℤ) ≤ ((t / 32 : ℕ) : ℤ)) by omega]
    rw [show ((cid.x * 8 : ℕ) : ℤ) + ((t / 32 : ℕ) : ℤ) = ((cid.x * 8 + t / 32 : ℕ) : ℤ) by push_cast; ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht4 : evalIntRV rv env M₀ t4 = some (sz.B : ℤ) := by rw [t4]; exact evalIntRV_specElem rfl hspB
  have ht5 : evalIntRV rv env M₀ t5 = some 1 := by
    rw [t5]
    have h1 := evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M₀ 0) hcz_e
    have h2 := evalIntRV_zcmp (c := .lt) hcz_e ht4
    rw [evalIntRV_pbin_and h1 h2, Option.some.injEq]
    simp [Cmp.eval, hcz_lt]
  have ht102 : evalIntRV rv env M₀ t102 = some 0 := by rw [t102, evalIntRV_pnot ht5]; rfl
  have ht6_idx : t6.indexInts (withRunVal rv env) = some [(cid.z : ℤ)] := by
    simp [t6, SymTerm.indexInts, SymTerm.eval, withRunVal, hcz_v]
  have ht7 : evalIntRV rv env M₀ t7 = some (F.S : ℤ) := by
    rw [t7]
    have hsp := hspSeq ⟨cid.z, hcz_lt⟩; rw [F.hseq_eq] at hsp
    exact evalIntRV_specElem ht6_idx hsp
  have ht8 : evalIntRV rv env M₀ t8 = some 16 := by
    rw [t8]; rw [F.hH_eq] at hspH; exact evalIntRV_specElem rfl hspH
  have ht9 : evalIntRV rv env M₀ t9 = some ((F.S * 16 : ℕ) : ℤ) := by
    rw [t9, evalIntRV_zbin_mul ht7 ht8, Option.some.injEq]; push_cast; ring
  have hctaKey : evalIntRV rv env M₀ t10 = some (ctaKeyOf cid) := by
    rw [t10]
    have hm1 := evalIntRV_mulLo_w64 (b := .u) hcz_e (evalIntRV_const _ _ _ 140737488355328)
    have hm2 := evalIntRV_mulLo_w64 (b := .u) hcy_e (evalIntRV_const _ _ _ 2147483648)
    have ha1 := evalIntRV_add_w64 (b := .u) hm2 hcx_e
    have ha2 := evalIntRV_add_w64 (b := .u) hm1 ha1
    rw [ha2, Option.some.injEq]
    unfold ctaKeyOf
    rw [Int.add_emod_emod, Int.emod_add_emod, ← add_assoc, ← Int.emod_add_emod,
      Int.add_emod_emod, Int.emod_add_emod]
  have ht12 : evalIntRV rv env M₀ t12 = some ((F.S * 16 : ℕ) : ℤ) := by
    rw [t12, evalIntRV_selp (vb := 0) ht5 (fun _ => ht9) (fun h => absurd rfl h)]; simp
  have ht14 : evalIntRV rv env M₀ t14 = some ((cid.x * 8 + t / 32 : ℕ) : ℤ) := by
    rw [t14, t13]
    have hm := evalIntRV_zbin_mul hcx_e (evalIntRV_const _ _ _ 8)
    have hd := evalIntRV_zbin_ediv htid_e (evalIntRV_const _ _ _ 32)
    rw [evalIntRV_zbin_add hm hd, Option.some.injEq]
    rw [show (t : ℤ) / 32 = ((t / 32 : ℕ) : ℤ) by omega]; push_cast; ring
  have ht15 : evalIntRV rv env M₀ t15 = some (if cid.x * 8 + t / 32 < F.S * 16 then 1 else 0) := by
    rw [t15, evalIntRV_zcmp ht14 ht9, Option.some.injEq]
    simp only [Cmp.eval, Nat.cast_lt, decide_eq_true_eq]
  have ht16 : evalIntRV rv env M₀ t16 = some (if cid.x * 8 + t / 32 < F.S * 16 then 1 else 0) := by
    rw [t16, evalIntRV_pbin_and ht5 ht15, Option.some.injEq]
    by_cases h : cid.x * 8 + t / 32 < F.S * 16 <;> simp [h]
  have ht105 : evalIntRV rv env M₀ t105 = some (if cid.x * 8 + t / 32 < F.S * 16 then 0 else 1) := by
    rw [t105, evalIntRV_pnot ht15, Option.some.injEq]
    by_cases h : cid.x * 8 + t / 32 < F.S * 16 <;> simp [h]
  have ht154 : evalIntRV rv env M₀ t154 = some (F.K : ℤ) := by
    rw [t154]
    have hsp := hspSpl ⟨cid.z, hcz_lt⟩; rw [F.hspl_eq] at hsp
    exact evalIntRV_specElem ht6_idx hsp
  have ht20_in : cid.x * 8 + t / 32 < F.S * 16 →
      evalIntRV rv env M₀ t20 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
    intro hlt
    rw [t20]
    have ht16_1 : evalIntRV rv env M₀ t16 = some 1 := by simpa [hlt] using ht16
    have ht17 : evalIntRV rv env M₀ t17 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
      rw [t17, evalIntRV_zbin_ediv ht14 ht7, Option.some.injEq, ← Int.natCast_ediv]
    rw [evalIntRV_selp (vb := 0) ht16_1 (fun _ => ht17) (fun h => absurd rfl h)]; simp
  have ht25_in : cid.x * 8 + t / 32 < F.S * 16 →
      evalIntRV rv env M₀ t25 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
    intro hlt
    rw [t25]
    have ht16_1 : evalIntRV rv env M₀ t16 = some 1 := by simpa [hlt] using ht16
    have ht23 : evalIntRV rv env M₀ t23 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
      rw [t23, evalIntRV_zbin_emod ht14 ht7, Option.some.injEq, ← Int.natCast_emod]
    rw [evalIntRV_selp (vb := 0) ht16_1 (fun _ => ht23) (fun h => absurd rfl h)]; simp
  have hlt_cmp : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) t3 t12) =
      some (if cid.x * 8 + t / 32 < F.S * 16 then 1 else 0) := by
    rw [evalIntRV_setp ht3 ht12, Option.some.injEq]
    simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
      show ¬((2147483648 : ℤ) ≤ ((cid.x * 8 + t / 32 : ℕ) : ℤ)) by omega,
      show ¬((2147483648 : ℤ) ≤ ((F.S * 16 : ℕ) : ℤ)) by omega, Cmp.eval, Nat.cast_lt, decide_eq_true_eq]
  have ht40_in : cid.x * 8 + t / 32 < F.S * 16 →
      evalIntRV rv env M₀ t40 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
    intro hlt
    rw [t40]
    have hc1 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) t3 t12) = some 1 := by simpa [hlt] using hlt_cmp
    rw [evalIntRV_selp (vb := 0) hc1 (fun _ => ht20_in hlt) (fun h => absurd rfl h)]; simp
  have ht41 : evalIntRV rv env M₀ t41 = some (if cid.x * 8 + t / 32 < F.S * 16 then 0 else 1) := by
    rw [t41]
    by_cases hlt : cid.x * 8 + t / 32 < F.S * 16
    · have h40 := ht40_in hlt
      have hS1 : 1 ≤ F.S := by omega
      have hq_lt : (cid.x * 8 + t / 32) / F.S < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      rw [evalIntRV_setp h40 (evalIntRV_const _ _ _ 0), Option.some.injEq]
      simp only [hlt, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ)) by omega,
        show ¬((2147483648 : ℤ) ≤ (0 : ℤ)) by decide, Cmp.eval,
        show ¬((((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) < 0) from not_lt.mpr (Int.natCast_nonneg _),
        decide_false, Bool.false_eq_true]
    · have hc0 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) t3 t12) = some 0 := by simpa [hlt] using hlt_cmp
      have h40 : evalIntRV rv env M₀ t40 = some 4294967295 := by
        rw [t40, evalIntRV_selp (va := 0) hc0 (fun h => by omega) (fun _ => evalIntRV_const _ _ _ 4294967295)]; simp
      rw [evalIntRV_setp h40 (evalIntRV_const _ _ _ 0), Option.some.injEq]
      simp [hlt, toSigned, Width.bits, Cmp.eval]
  have ht42 : evalIntRV rv env M₀ t42 = some (if cid.x * 8 + t / 32 < F.S * 16 then 1 else 0) := by
    rw [t42, evalIntRV_pnot ht41, Option.some.injEq]
    by_cases h : cid.x * 8 + t / 32 < F.S * 16 <;> simp [h]
  have ht44 : evalIntRV rv env M₀ t44 = some (((t % 32) * 4 : ℕ) : ℤ) := by
    rw [t44]
    have hshl : evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var .tid) (.const 2)) = some ((t * 4 : ℕ) : ℤ) := by
      rw [evalIntRV_shl htid_e (evalIntRV_const _ _ _ 2), Option.some.injEq]
      simp only [Width.bits, show min (2 : ℤ).toNat 32 = 2 from rfl, Int.reducePow]
      rw [show (t : ℤ) * 4 = ((t * 4 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hand : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var .tid) (.const 2)) (.const 124)) =
        some (((t % 32) * 4 : ℕ) : ℤ) := by
      rw [evalIntRV_ibin (op := .and) (t := ⟨.b, .w32⟩) hshl (evalIntRV_const _ _ _ 124) rfl, Option.some.injEq]
      simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
        Int.emod_eq_of_lt (Int.natCast_nonneg (t * 4)) (by omega : ((t * 4 : ℕ) : ℤ) < 4294967296),
        show (124 : ℤ) % 4294967296 = 124 by decide, Int.toNat_natCast, show (124 : ℤ).toNat = 124 from rfl]
      have hbit : (t * 4) &&& 124 = (t % 32) * 4 := by
        have : (t * 4) &&& 124 = (t &&& 31) * 4 := by
          apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_and, show ∀ n : ℕ, n * 4 = n <<< 2 from fun n => (Nat.shiftLeft_eq n 2).symm, Nat.testBit_shiftLeft]
          rcases lt_or_ge k 2 with hk | hk
          · have : (124 : ℕ).testBit k = false := by
              have : k = 0 ∨ k = 1 := by omega
              rcases this with rfl | rfl <;> decide
            simp [hk, this]
          · have hk' : (124 : ℕ).testBit k = (31 : ℕ).testBit (k - 2) := by
              rw [show (124 : ℕ) = 31 <<< 2 by decide, Nat.testBit_shiftLeft]; simp [hk]
            simp [hk, hk']
        rw [this, show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      rw [hbit]; exact Int.emod_eq_of_lt (by omega) (by omega)
    exact evalIntRV_cvt_nn_w32_w64 hand (by omega) (by omega)
  have ht45 : evalIntRV rv env M₀ t45 = some 0 := by
    rw [t45, evalIntRV_shl hcy_e (evalIntRV_const _ _ _ 7), Option.some.injEq]
    simp [hcy0]
  have ht47 : evalIntRV rv env M₀ t47 = some 0 := by
    rw [t47, evalIntRV_mulLo_w64 hcy_e (evalIntRV_const _ _ _ 128), Option.some.injEq]
    simp [hcy0]
  have ht48 : evalIntRV rv env M₀ t48 = some (((t % 32) * 4 : ℕ) : ℤ) := by
    rw [t48, evalIntRV_add_w64 ht47 ht44, Option.some.injEq, zero_add]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht22 : evalIntRV rv env M₀ t22 = some (cid.z : ℤ) := by
    rw [t22]; exact evalIntRV_cvt_nn_w32_w64 hcz_e (by omega) (by exact_mod_cast hcz_31)
  exact ⟨hcy0, hcz_lt, hcz_31, ht_lt, hidx_31, hctaKey, ht0, ht1, ht2, ht3, ht5, ht102, ht7, ht8, ht9,
    ht12, ht14, ht15, ht16, ht105, ht154, ht20_in, ht25_in, ht40_in, ht41, ht42, ht44, ht45, ht47, ht48, ht22⟩

/-! ## 5. Swizzle-Inverse, `fsetp -∞`, Butterfly-Max, & `cuts_hold_under` -/

private theorem evalIntRV_xor_w32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {b : Basic} {a c : SymTerm} {x y : ℕ}
    (ha : evalIntRV rv env M₀ a = some (x : ℤ)) (hc : evalIntRV rv env M₀ c = some (y : ℤ))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    evalIntRV rv env M₀ (.app2 (.ibin .xor ⟨b, .w32⟩) a c) = some ((x ^^^ y : ℕ) : ℤ) := by
  rw [evalIntRV_ibin (op := .xor) (t := ⟨b, .w32⟩) ha hc rfl, Option.some.injEq]
  have hread : ∀ z : ℕ, z < 2 ^ 32 → bitsOf .w32 (ITy.read ⟨b, .w32⟩ z) = z := by
    intro z hz
    simp only [bitsOf, ITy.read]
    split_ifs
    · rw [toSigned_emod, Width.bits, Int.emod_eq_of_lt (Int.natCast_nonneg z) (by exact_mod_cast hz), Int.toNat_natCast]
    · rw [Width.bits, Int.emod_eq_of_lt (Int.natCast_nonneg z) (by exact_mod_cast hz), Int.toNat_natCast]
  rw [hread x hx, hread y hy]
  have hlt : x ^^^ y < 2 ^ 32 := Nat.xor_lt_two_pow hx hy
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by simp [Width.bits]; exact_mod_cast hlt)

private theorem evalIntRV_xor_zero_w32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {b : Basic} {a c : SymTerm} {x : ℕ}
    (ha : evalIntRV rv env M₀ a = some (x : ℤ)) (hc : evalIntRV rv env M₀ c = some 0) (hx : x < 2 ^ 32) :
    evalIntRV rv env M₀ (.app2 (.ibin .xor ⟨b, .w32⟩) a c) = some (x : ℤ) := by
  simpa using evalIntRV_xor_w32 (b := b) ha hc hx (by decide)

private theorem evalIntRV_shl_u32_nat {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {b : Basic} {a : SymTerm} {x k : ℕ}
    (ha : evalIntRV rv env M₀ a = some (x : ℤ)) (hk : k < 32) (hfit : x * 2 ^ k < 2 ^ 32) :
    evalIntRV rv env M₀ (.app2 (.shl ⟨b, .w32⟩) a (.const (k : ℤ))) = some ((x <<< k : ℕ) : ℤ) := by
  rw [evalIntRV_shl ha (evalIntRV_const _ _ _ _), Option.some.injEq]
  simp only [Width.bits, Int.toNat_natCast, Nat.min_eq_left (by omega : k ≤ 32)]
  rw [show (x : ℤ) * 2 ^ k = ((x * 2 ^ k : ℕ) : ℤ) by push_cast; ring,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hfit), Nat.shiftLeft_eq]

private theorem evalIntRV_bit_of_lt256 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {v : ℕ} (ha : evalIntRV rv env M₀ a = some (v : ℤ)) (hv : v < 256) (k : ℕ) (hk : k < 32) :
    evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) a (.const (k : ℤ))) (.const 1)) =
      some (((v >>> k) &&& 1 : ℕ) : ℤ) := by
  have hshr : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const (k : ℤ))) = some ((v >>> k : ℕ) : ℤ) := by
    rw [evalIntRV_shr ha (evalIntRV_const _ _ _ _), Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Int.toNat_natCast,
      Nat.min_eq_left (by omega : k ≤ 32), Nat.shiftRight_eq_div_pow]
    rw [show (v : ℤ) / 2 ^ k = ((v / 2 ^ k : ℕ) : ℤ) by exact_mod_cast (Int.natCast_ediv v (2 ^ k)).symm]
    have hle : v / 2 ^ k ≤ v := Nat.div_le_self v (2 ^ k)
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  rw [evalIntRV_ibin (op := .and) (t := ⟨.u, .w32⟩) hshr (evalIntRV_const _ _ _ 1) rfl, Option.some.injEq]
  have hle : v >>> k ≤ v := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self v _
  simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((v >>> k : ℕ) : ℤ) < 4294967296),
    show (1 : ℤ) % 4294967296 = 1 by decide, Int.toNat_natCast, show (1 : ℤ).toNat = 1 from rfl]
  have hlt1 : (v >>> k) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem bit_ge8_zero {v k : ℕ} (hv : v < 256) (hk : 8 ≤ k) : (v >>> k) &&& 1 = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le hv
    (by rw [show (256 : ℕ) = 2 ^ 8 by decide]; exact Nat.pow_le_pow_right (by decide) hk))]; rfl

set_option maxRecDepth 4096 in
private theorem swizzle_inv_nat (x : ℕ) (hx : x < 256) :
    let v := (x >>> 5) ^^^ x
    let b (k : ℕ) := (v >>> k) &&& 1
    ((((((((b 0 ^^^ b 5) ^^^ ((b 1 ^^^ b 6) <<< 1)) ^^^ ((b 2 ^^^ b 7) <<< 2)) ^^^
      (b 3 <<< 3)) ^^^ (b 4 <<< 4)) ^^^ (b 5 <<< 5)) ^^^ (b 6 <<< 6)) ^^^ (b 7 <<< 7)) = x := by
  exact (by decide : ∀ y : Fin 256,
    let v := (y.val >>> 5) ^^^ y.val
    let b (k : ℕ) := (v >>> k) &&& 1
    ((((((((b 0 ^^^ b 5) ^^^ ((b 1 ^^^ b 6) <<< 1)) ^^^ ((b 2 ^^^ b 7) <<< 2)) ^^^
      (b 3 <<< 3)) ^^^ (b 4 <<< 4)) ^^^ (b 5 <<< 5)) ^^^ (b 6 <<< 6)) ^^^ (b 7 <<< 7)) = y.val) ⟨x, hx⟩

private theorem eval_t109_t138 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {F : PreFacts L M₀ sz i} {cid : Dim3} {t : ℕ}
    (B : BaseEval rv env F cid t) :
    let x := (t % 32) * 8 + t / 32
    let v := (x >>> 5) ^^^ x
    evalIntRV rv env M₀ t109 = some ((v * 4 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t138 = some (x : ℤ) := by
  intro x v
  let bit (k : ℕ) : SymTerm := .app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) t110 (.const (k : ℤ))) (.const 1)
  have ht_lt := B.ht_lt
  have hx_lt : x < 256 := by dsimp [x]; omega
  have hv_lt : v < 256 := Nat.xor_lt_two_pow (n := 8) (by rw [Nat.shiftRight_eq_div_pow]; omega) hx_lt
  have ht108_ev : evalIntRV rv env M₀ t108 = some (((t % 32) * 8 : ℕ) : ℤ) := by
    rw [t108]; simpa [Nat.shiftLeft_eq] using evalIntRV_shl_u32_nat (b := .b) (k := 3) B.ht0 (by decide) (by omega)
  have hor_ev : evalIntRV rv env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t108 t2) = some (x : ℤ) := by
    rw [evalIntRV_ibin (op := .or) (t := ⟨.b, .w32⟩) ht108_ev B.ht2 rfl, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (((t % 32) * 8 : ℕ) : ℤ) < 4294967296),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((t / 32 : ℕ) : ℤ) < 4294967296),
      Int.toNat_natCast, or_mul8 (by omega : t / 32 < 8)]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  have hshr5 : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w32⟩) t108 (.const 5)) = some ((x >>> 5 : ℕ) : ℤ) := by
    rw [evalIntRV_shr ht108_ev (evalIntRV_const _ _ _ 5), Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, show min (5 : ℤ).toNat 32 = 5 from rfl, Int.reducePow]
    rw [Nat.shiftRight_eq_div_pow, show (((t % 32) * 8 : ℕ) : ℤ) / 32 = ((x / 2 ^ 5 : ℕ) : ℤ) by dsimp [x]; omega]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  have hxor_v : evalIntRV rv env M₀ (.app2 (.ibin .xor ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) t108 (.const 5))
      (.app2 (.ibin .or ⟨.b, .w32⟩) t108 t2)) = some (v : ℤ) :=
    evalIntRV_xor_w32 hshr5 hor_ev (by rw [Nat.shiftRight_eq_div_pow]; omega) (by omega)
  have ht109_ev : evalIntRV rv env M₀ t109 = some ((v * 4 : ℕ) : ℤ) := by
    rw [t109]; simpa [Nat.shiftLeft_eq] using evalIntRV_shl_u32_nat (b := .b) (k := 2) hxor_v (by decide) (by omega)
  have ht110_ev : evalIntRV rv env M₀ t110 = some (v : ℤ) := by
    rw [t110, evalIntRV_shr ht109_ev (evalIntRV_const _ _ _ 2), Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, show min (2 : ℤ).toNat 32 = 2 from rfl, Int.reducePow]
    rw [show ((v * 4 : ℕ) : ℤ) / 4 = (v : ℤ) by omega]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  set bk : ℕ → ℕ := fun k => (v >>> k) &&& 1
  have hbk_lt : ∀ k, bk k < 2 := fun k => by dsimp [bk]; rw [Nat.and_one_is_mod]; omega
  have hb_ev : ∀ k < 32, evalIntRV rv env M₀ (bit k) = some ((bk k : ℕ) : ℤ) :=
    fun k hk => evalIntRV_bit_of_lt256 ht110_ev hv_lt k hk
  have hb0 : ∀ k, 8 ≤ k → k < 32 → evalIntRV rv env M₀ (bit k) = some 0 := fun k hk8 hk32 => by
    rw [hb_ev k hk32]; dsimp only [bk]; rw [bit_ge8_zero hv_lt hk8]; rfl
  have hsh0 : ∀ a (k : ℕ), k < 32 → evalIntRV rv env M₀ a = some 0 →
      evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) a (.const (k : ℤ))) = some 0 := fun a k hk ha => by
    simpa using evalIntRV_shl_u32_nat (b := .u) (x := 0) (k := k) ha hk (by simp)
  have hz2 : ∀ a c, evalIntRV rv env M₀ a = some 0 → evalIntRV rv env M₀ c = some 0 →
      evalIntRV rv env M₀ (.app2 (.ibin .xor ⟨.u, .w32⟩) a c) = some 0 := fun a c ha hc =>
    evalIntRV_xor_zero_w32 ha hc (by decide)
  have hxor2 : ∀ a b : ℕ, a < 2 → b < 2 → a ^^^ b < 2 := fun a b ha hb => Nat.xor_lt_two_pow (n := 1) ha hb
  have hxor256 : ∀ a b : ℕ, a < 256 → b < 256 → a ^^^ b < 256 := fun a b ha hb => Nat.xor_lt_two_pow (n := 8) ha hb
  -- Evaluate the 8 active lane terms (0..7) and 24 zero terms (8..31)
  have h05_lt : bk 0 ^^^ bk 5 < 2 := hxor2 _ _ (hbk_lt 0) (hbk_lt 5)
  have h16_lt : bk 1 ^^^ bk 6 < 2 := hxor2 _ _ (hbk_lt 1) (hbk_lt 6)
  have h27_lt : bk 2 ^^^ bk 7 < 2 := hxor2 _ _ (hbk_lt 2) (hbk_lt 7)
  have lane0 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 0) (bit 5)) (bit 10)) (bit 15)) (bit 20)) (bit 25)) (bit 30)) (.const 0)) =
      some ((bk 0 ^^^ bk 5 : ℕ) : ℤ) := by
    have h05 := evalIntRV_xor_w32 (b := .u) (hb_ev 0 (by decide)) (hb_ev 5 (by decide)) (by have := hbk_lt 0; omega) (by have := hbk_lt 5; omega)
    have h1 := evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) h05 (hb0 10 (by decide) (by decide)) (by omega)) (hb0 15 (by decide) (by decide)) (by omega)) (hb0 20 (by decide) (by decide)) (by omega)) (hb0 25 (by decide) (by decide)) (by omega)) (hb0 30 (by decide) (by decide)) (by omega)
    simpa using evalIntRV_shl_u32_nat (b := .u) (k := 0) h1 (by decide) (by omega)
  have lane1 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 1) (bit 6)) (bit 11)) (bit 16)) (bit 21)) (bit 26)) (bit 31)) (.const 1)) =
      some (((bk 1 ^^^ bk 6) <<< 1 : ℕ) : ℤ) := by
    have h16 := evalIntRV_xor_w32 (b := .u) (hb_ev 1 (by decide)) (hb_ev 6 (by decide)) (by have := hbk_lt 1; omega) (by have := hbk_lt 6; omega)
    have h1 := evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) h16 (hb0 11 (by decide) (by decide)) (by omega)) (hb0 16 (by decide) (by decide)) (by omega)) (hb0 21 (by decide) (by decide)) (by omega)) (hb0 26 (by decide) (by decide)) (by omega)) (hb0 31 (by decide) (by decide)) (by omega)
    exact evalIntRV_shl_u32_nat (b := .u) (k := 1) h1 (by decide) (by omega)
  have lane2 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 2) (bit 7)) (bit 12)) (bit 17)) (bit 22)) (bit 27)) (.const 2)) =
      some (((bk 2 ^^^ bk 7) <<< 2 : ℕ) : ℤ) := by
    have h27 := evalIntRV_xor_w32 (b := .u) (hb_ev 2 (by decide)) (hb_ev 7 (by decide)) (by have := hbk_lt 2; omega) (by have := hbk_lt 7; omega)
    have h1 := evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) h27 (hb0 12 (by decide) (by decide)) (by omega)) (hb0 17 (by decide) (by decide)) (by omega)) (hb0 22 (by decide) (by decide)) (by omega)) (hb0 27 (by decide) (by decide)) (by omega)
    exact evalIntRV_shl_u32_nat (b := .u) (k := 2) h1 (by decide) (by omega)
  have lane3 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 3) (bit 8)) (bit 13)) (bit 18)) (bit 23)) (bit 28)) (.const 3)) =
      some ((bk 3 <<< 3 : ℕ) : ℤ) := by
    have hlt := hbk_lt 3
    have h1 := evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (hb_ev 3 (by decide)) (hb0 8 (by decide) (by decide)) (by omega)) (hb0 13 (by decide) (by decide)) (by omega)) (hb0 18 (by decide) (by decide)) (by omega)) (hb0 23 (by decide) (by decide)) (by omega)) (hb0 28 (by decide) (by decide)) (by omega)
    exact evalIntRV_shl_u32_nat (b := .u) (k := 3) h1 (by decide) (by omega)
  have lane4 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 4) (bit 9)) (bit 14)) (bit 19)) (bit 24)) (bit 29)) (.const 4)) =
      some ((bk 4 <<< 4 : ℕ) : ℤ) := by
    have hlt := hbk_lt 4
    have h1 := evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (hb_ev 4 (by decide)) (hb0 9 (by decide) (by decide)) (by omega)) (hb0 14 (by decide) (by decide)) (by omega)) (hb0 19 (by decide) (by decide)) (by omega)) (hb0 24 (by decide) (by decide)) (by omega)) (hb0 29 (by decide) (by decide)) (by omega)
    exact evalIntRV_shl_u32_nat (b := .u) (k := 4) h1 (by decide) (by omega)
  have lane5 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 5) (bit 10)) (bit 15)) (bit 20)) (bit 25)) (bit 30)) (.const 5)) =
      some ((bk 5 <<< 5 : ℕ) : ℤ) := by
    have hlt := hbk_lt 5
    have h1 := evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (hb_ev 5 (by decide)) (hb0 10 (by decide) (by decide)) (by omega)) (hb0 15 (by decide) (by decide)) (by omega)) (hb0 20 (by decide) (by decide)) (by omega)) (hb0 25 (by decide) (by decide)) (by omega)) (hb0 30 (by decide) (by decide)) (by omega)
    exact evalIntRV_shl_u32_nat (b := .u) (k := 5) h1 (by decide) (by omega)
  have lane6 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 6) (bit 11)) (bit 16)) (bit 21)) (bit 26)) (bit 31)) (.const 6)) =
      some ((bk 6 <<< 6 : ℕ) : ℤ) := by
    have hlt := hbk_lt 6
    have h1 := evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (hb_ev 6 (by decide)) (hb0 11 (by decide) (by decide)) (by omega)) (hb0 16 (by decide) (by decide)) (by omega)) (hb0 21 (by decide) (by decide)) (by omega)) (hb0 26 (by decide) (by decide)) (by omega)) (hb0 31 (by decide) (by decide)) (by omega)
    exact evalIntRV_shl_u32_nat (b := .u) (k := 6) h1 (by decide) (by omega)
  have lane7 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 7) (bit 12)) (bit 17)) (bit 22)) (bit 27)) (.const 7)) =
      some ((bk 7 <<< 7 : ℕ) : ℤ) := by
    have hlt := hbk_lt 7
    have h1 := evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (evalIntRV_xor_zero_w32 (b := .u) (hb_ev 7 (by decide)) (hb0 12 (by decide) (by decide)) (by omega)) (hb0 17 (by decide) (by decide)) (by omega)) (hb0 22 (by decide) (by decide)) (by omega)) (hb0 27 (by decide) (by decide)) (by omega)
    exact evalIntRV_shl_u32_nat (b := .u) (k := 7) h1 (by decide) (by omega)
  have hl0_lt : bk 0 ^^^ bk 5 < 256 := by omega
  have hl1_lt : (bk 1 ^^^ bk 6) <<< 1 < 256 := by rw [Nat.shiftLeft_eq]; omega
  have hl2_lt : (bk 2 ^^^ bk 7) <<< 2 < 256 := by rw [Nat.shiftLeft_eq]; omega
  have hl3_lt : bk 3 <<< 3 < 256 := by rw [Nat.shiftLeft_eq]; have := hbk_lt 3; omega
  have hl4_lt : bk 4 <<< 4 < 256 := by rw [Nat.shiftLeft_eq]; have := hbk_lt 4; omega
  have hl5_lt : bk 5 <<< 5 < 256 := by rw [Nat.shiftLeft_eq]; have := hbk_lt 5; omega
  have hl6_lt : bk 6 <<< 6 < 256 := by rw [Nat.shiftLeft_eq]; have := hbk_lt 6; omega
  have hl7_lt : bk 7 <<< 7 < 256 := by rw [Nat.shiftLeft_eq]; have := hbk_lt 7; omega
  have ha1_lt := hxor256 _ _ hl0_lt hl1_lt
  have ha2_lt := hxor256 _ _ ha1_lt hl2_lt
  have ha3_lt := hxor256 _ _ ha2_lt hl3_lt
  have ha4_lt := hxor256 _ _ ha3_lt hl4_lt
  have ha5_lt := hxor256 _ _ ha4_lt hl5_lt
  have ha6_lt := hxor256 _ _ ha5_lt hl6_lt
  have hacc1 := evalIntRV_xor_w32 (b := .u) lane0 lane1 (by omega) (by omega)
  have hacc2 := evalIntRV_xor_w32 (b := .u) hacc1 lane2 (by omega) (by omega)
  have hacc3 := evalIntRV_xor_w32 (b := .u) hacc2 lane3 (by omega) (by omega)
  have hacc4 := evalIntRV_xor_w32 (b := .u) hacc3 lane4 (by omega) (by omega)
  have hacc5 := evalIntRV_xor_w32 (b := .u) hacc4 lane5 (by omega) (by omega)
  have hacc6 := evalIntRV_xor_w32 (b := .u) hacc5 lane6 (by omega) (by omega)
  have hacc7 := evalIntRV_xor_w32 (b := .u) hacc6 lane7 (by omega) (by omega)
  rw [show (((((((bk 0 ^^^ bk 5) ^^^ (bk 1 ^^^ bk 6) <<< 1) ^^^ (bk 2 ^^^ bk 7) <<< 2) ^^^
    bk 3 <<< 3) ^^^ bk 4 <<< 4) ^^^ bk 5 <<< 5) ^^^ bk 6 <<< 6) ^^^ bk 7 <<< 7 = x from
    swizzle_inv_nat x hx_lt] at hacc7
  have h8 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 8) (bit 13)) (bit 18)) (bit 23)) (bit 28)) (.const 8)) = some 0 :=
    hsh0 _ 8 (by decide) (hz2 _ _ (hz2 _ _ (hz2 _ _ (hz2 _ _ (hb0 8 (by decide) (by decide)) (hb0 13 (by decide) (by decide))) (hb0 18 (by decide) (by decide))) (hb0 23 (by decide) (by decide))) (hb0 28 (by decide) (by decide)))
  have h9 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 9) (bit 14)) (bit 19)) (bit 24)) (bit 29)) (.const 9)) = some 0 :=
    hsh0 _ 9 (by decide) (hz2 _ _ (hz2 _ _ (hz2 _ _ (hz2 _ _ (hb0 9 (by decide) (by decide)) (hb0 14 (by decide) (by decide))) (hb0 19 (by decide) (by decide))) (hb0 24 (by decide) (by decide))) (hb0 29 (by decide) (by decide)))
  have h10 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 10) (bit 15)) (bit 20)) (bit 25)) (bit 30)) (.const 10)) = some 0 :=
    hsh0 _ 10 (by decide) (hz2 _ _ (hz2 _ _ (hz2 _ _ (hz2 _ _ (hb0 10 (by decide) (by decide)) (hb0 15 (by decide) (by decide))) (hb0 20 (by decide) (by decide))) (hb0 25 (by decide) (by decide))) (hb0 30 (by decide) (by decide)))
  have h11 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 11) (bit 16)) (bit 21)) (bit 26)) (bit 31)) (.const 11)) = some 0 :=
    hsh0 _ 11 (by decide) (hz2 _ _ (hz2 _ _ (hz2 _ _ (hz2 _ _ (hb0 11 (by decide) (by decide)) (hb0 16 (by decide) (by decide))) (hb0 21 (by decide) (by decide))) (hb0 26 (by decide) (by decide))) (hb0 31 (by decide) (by decide)))
  have h12 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 12) (bit 17)) (bit 22)) (bit 27)) (.const 12)) = some 0 :=
    hsh0 _ 12 (by decide) (hz2 _ _ (hz2 _ _ (hz2 _ _ (hb0 12 (by decide) (by decide)) (hb0 17 (by decide) (by decide))) (hb0 22 (by decide) (by decide))) (hb0 27 (by decide) (by decide)))
  have h13 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 13) (bit 18)) (bit 23)) (bit 28)) (.const 13)) = some 0 :=
    hsh0 _ 13 (by decide) (hz2 _ _ (hz2 _ _ (hz2 _ _ (hb0 13 (by decide) (by decide)) (hb0 18 (by decide) (by decide))) (hb0 23 (by decide) (by decide))) (hb0 28 (by decide) (by decide)))
  have h14 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 14) (bit 19)) (bit 24)) (bit 29)) (.const 14)) = some 0 :=
    hsh0 _ 14 (by decide) (hz2 _ _ (hz2 _ _ (hz2 _ _ (hb0 14 (by decide) (by decide)) (hb0 19 (by decide) (by decide))) (hb0 24 (by decide) (by decide))) (hb0 29 (by decide) (by decide)))
  have h15 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 15) (bit 20)) (bit 25)) (bit 30)) (.const 15)) = some 0 :=
    hsh0 _ 15 (by decide) (hz2 _ _ (hz2 _ _ (hz2 _ _ (hb0 15 (by decide) (by decide)) (hb0 20 (by decide) (by decide))) (hb0 25 (by decide) (by decide))) (hb0 30 (by decide) (by decide)))
  have h16 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 16) (bit 21)) (bit 26)) (bit 31)) (.const 16)) = some 0 :=
    hsh0 _ 16 (by decide) (hz2 _ _ (hz2 _ _ (hz2 _ _ (hb0 16 (by decide) (by decide)) (hb0 21 (by decide) (by decide))) (hb0 26 (by decide) (by decide))) (hb0 31 (by decide) (by decide)))
  have h17 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 17) (bit 22)) (bit 27)) (.const 17)) = some 0 :=
    hsh0 _ 17 (by decide) (hz2 _ _ (hz2 _ _ (hb0 17 (by decide) (by decide)) (hb0 22 (by decide) (by decide))) (hb0 27 (by decide) (by decide)))
  have h18 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 18) (bit 23)) (bit 28)) (.const 18)) = some 0 :=
    hsh0 _ 18 (by decide) (hz2 _ _ (hz2 _ _ (hb0 18 (by decide) (by decide)) (hb0 23 (by decide) (by decide))) (hb0 28 (by decide) (by decide)))
  have h19 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 19) (bit 24)) (bit 29)) (.const 19)) = some 0 :=
    hsh0 _ 19 (by decide) (hz2 _ _ (hz2 _ _ (hb0 19 (by decide) (by decide)) (hb0 24 (by decide) (by decide))) (hb0 29 (by decide) (by decide)))
  have h20 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 20) (bit 25)) (bit 30)) (.const 20)) = some 0 :=
    hsh0 _ 20 (by decide) (hz2 _ _ (hz2 _ _ (hb0 20 (by decide) (by decide)) (hb0 25 (by decide) (by decide))) (hb0 30 (by decide) (by decide)))
  have h21 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 21) (bit 26)) (bit 31)) (.const 21)) = some 0 :=
    hsh0 _ 21 (by decide) (hz2 _ _ (hz2 _ _ (hb0 21 (by decide) (by decide)) (hb0 26 (by decide) (by decide))) (hb0 31 (by decide) (by decide)))
  have h22 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 22) (bit 27)) (.const 22)) = some 0 :=
    hsh0 _ 22 (by decide) (hz2 _ _ (hb0 22 (by decide) (by decide)) (hb0 27 (by decide) (by decide)))
  have h23 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 23) (bit 28)) (.const 23)) = some 0 :=
    hsh0 _ 23 (by decide) (hz2 _ _ (hb0 23 (by decide) (by decide)) (hb0 28 (by decide) (by decide)))
  have h24 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 24) (bit 29)) (.const 24)) = some 0 :=
    hsh0 _ 24 (by decide) (hz2 _ _ (hb0 24 (by decide) (by decide)) (hb0 29 (by decide) (by decide)))
  have h25 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 25) (bit 30)) (.const 25)) = some 0 :=
    hsh0 _ 25 (by decide) (hz2 _ _ (hb0 25 (by decide) (by decide)) (hb0 30 (by decide) (by decide)))
  have h26 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (bit 26) (bit 31)) (.const 26)) = some 0 :=
    hsh0 _ 26 (by decide) (hz2 _ _ (hb0 26 (by decide) (by decide)) (hb0 31 (by decide) (by decide)))
  have h27 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (bit 27) (.const 27)) = some 0 := hsh0 _ 27 (by decide) (hb0 27 (by decide) (by decide))
  have h28 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (bit 28) (.const 28)) = some 0 := hsh0 _ 28 (by decide) (hb0 28 (by decide) (by decide))
  have h29 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (bit 29) (.const 29)) = some 0 := hsh0 _ 29 (by decide) (hb0 29 (by decide) (by decide))
  have h30 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (bit 30) (.const 30)) = some 0 := hsh0 _ 30 (by decide) (hb0 30 (by decide) (by decide))
  have h31 : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w32⟩) (bit 31) (.const 31)) = some 0 := hsh0 _ 31 (by decide) (hb0 31 (by decide) (by decide))
  have hx32 : x < 2 ^ 32 := by omega
  have ht138_ev : evalIntRV rv env M₀ t138 = some (x : ℤ) := by
    rw [t138]
    dsimp only [t111, t112, t113, t114, t115, t116, t117, t118, t119, t120, t121, t122,
      t123, t124, t125, t126, t127, t128, t129, t130, t131, t132, t133, t134, t135, t136, t137]
    exact
      evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32
      (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32
      (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32
      (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32
      (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32
      (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32 (evalIntRV_xor_zero_w32
        hacc7 h8 hx32) h9 hx32) h10 hx32) h11 hx32) h12 hx32) h13 hx32) h14 hx32) h15 hx32)
        h16 hx32) h17 hx32) h18 hx32) h19 hx32) h20 hx32) h21 hx32) h22 hx32) h23 hx32)
        h24 hx32) h25 hx32) h26 hx32) h27 hx32) h28 hx32) h29 hx32) h30 hx32) h31 hx32
  exact ⟨ht109_ev, ht138_ev⟩

/-- `FP.elem .f32 false (.int 4286578688) = some ⊥` (`-∞`). -/
private theorem fp_elem_negInf :
    FP.elem (𝕜 := 𝕜) .f32 false (.int 4286578688) = some ⊥ := by
  simp [FP.elem, FTy.packed, FTy.fmt, FP.ofVal, FP.ofBits, Numerics.FloatFormat.fp32, FloatBits.width, FP.negInf]

private theorem fp_setp_ne_negInf_self :
    FP.setp (𝕜 := 𝕜) .ne true .f32 false (.int 4286578688) (.int 4286578688) = some false := by
  simp [FP.setp, fp_elem_negInf, Cmp.eval]

private theorem fp_setp_ne_negInf_exists {v : Val 𝕜}
    (hv : (FP.elem .f32 false v).isSome ∨ FP.isNaN .f32 false v = true) :
    ∃ b : Bool, FP.setp .ne true .f32 false v (.int 4286578688) = some b := by
  rcases hv with he | hnan
  · cases h : FP.elem .f32 false v with
    | none => simp [h] at he
    | some x => exact ⟨Cmp.eval .ne x ⊥, by simp [FP.setp, h, fp_elem_negInf]⟩
  · cases h : FP.elem .f32 false v with
    | none => exact ⟨true, by simp [FP.setp, h, fp_elem_negInf, hnan]⟩
    | some x => exact ⟨Cmp.eval .ne x ⊥, by simp [FP.setp, h, fp_elem_negInf]⟩

/-- Unpack `s32Term` bounds from `HoldsInRV` of a split-bound cut formula. -/
private theorem unpack_split_bound_holds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {F : PreFacts L M₀ sz i} {cid : Dim3} {t : ℕ}
    (B : BaseEval rv env F cid t) {x : SymTerm} {vx : ℤ}
    (hx : evalIntRV rv env M₀ x = some vx) (h0 : 0 ≤ vx) (hlt : vx < 2 ^ 32)
    (hH : HoldsInRV rv env M₀
      (.app2 (.pbin .and)
        (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const (-1)) (s32Term x))
          (.app2 (.zcmp .lt) (s32Term x) (.const 32)))
        (.app2 (.pbin .or) t102 (.app2 (.pbin .or) t105 (.app2 (.zcmp .lt) (s32Term x) t154))))) :
    -1 ≤ toSigned .w32 vx ∧ toSigned .w32 vx < 32 ∧
    (cid.x * 8 + t / 32 < F.S * 16 → toSigned .w32 vx < (F.K : ℤ)) := by
  have hs32 : evalIntRV rv env M₀ (s32Term x) = some (toSigned .w32 vx) := by
    have hc := evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M₀ 2147483648) hx
    have hsub := evalIntRV_zbin_sub hx (evalIntRV_const rv env M₀ 4294967296)
    rw [evalIntRV_selp hc (fun _ => hsub) (fun _ => hx), Option.some.injEq]
    unfold toSigned; simp only [Cmp.eval, Width.bits, Nat.reduceSub, Int.reducePow, decide_eq_true_eq]
    by_cases h : 2147483648 ≤ vx <;> simp [h]
  have ⟨h12, h3⟩ := holdsInRV_pbin_and_elim hH
  have ⟨h1, h2⟩ := holdsInRV_pbin_and_elim h12
  have hge : -1 ≤ toSigned .w32 vx := by
    have hv := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) hs32)).mp h1
    simp only [Cmp.eval, decide_eq_true_eq] at hv; split_ifs at hv <;> omega
  have hlt32 : toSigned .w32 vx < 32 := by
    have hv := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) hs32 (evalIntRV_const _ _ _ 32))).mp h2
    simp only [Cmp.eval, decide_eq_true_eq] at hv; split_ifs at hv <;> omega
  refine ⟨hge, hlt32, fun hidx => ?_⟩
  have ht105_0 : evalIntRV rv env M₀ t105 = some 0 := by simpa [hidx] using B.ht105
  have hor2 := evalIntRV_pbin_or ht105_0 (evalIntRV_zcmp (c := .lt) hs32 B.ht154)
  have hor1 := evalIntRV_pbin_or B.ht102 hor2
  have hv := (holdsInRV_iff_evalIntRV hor1).mp h3
  simp only [Cmp.eval, decide_eq_true_eq] at hv
  by_cases h : toSigned .w32 vx < (F.K : ℤ)
  · exact h
  · simp [h] at hv

/-- Build `HoldsInRV` of the split-bound cut formula from `toSigned` bounds. -/
private theorem pack_split_bound_holds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {F : PreFacts L M₀ sz i} {cid : Dim3} {t : ℕ}
    (B : BaseEval rv env F cid t) {x : SymTerm} {vx : ℤ}
    (hx : evalIntRV rv env M₀ x = some vx)
    (hge : -1 ≤ toSigned .w32 vx) (hlt32 : toSigned .w32 vx < 32)
    (hK : cid.x * 8 + t / 32 < F.S * 16 → toSigned .w32 vx < (F.K : ℤ)) :
    HoldsInRV rv env M₀
      (.app2 (.pbin .and)
        (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const (-1)) (s32Term x))
          (.app2 (.zcmp .lt) (s32Term x) (.const 32)))
        (.app2 (.pbin .or) t102 (.app2 (.pbin .or) t105 (.app2 (.zcmp .lt) (s32Term x) t154)))) := by
  have hs32 : evalIntRV rv env M₀ (s32Term x) = some (toSigned .w32 vx) := by
    have hc := evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M₀ 2147483648) hx
    have hsub := evalIntRV_zbin_sub hx (evalIntRV_const rv env M₀ 4294967296)
    rw [evalIntRV_selp hc (fun _ => hsub) (fun _ => hx), Option.some.injEq]
    unfold toSigned; simp only [Cmp.eval, Width.bits, Nat.reduceSub, Int.reducePow, decide_eq_true_eq]
    by_cases h : 2147483648 ≤ vx <;> simp [h]
  have hc1 : evalIntRV rv env M₀ (.app2 (.zcmp .le) (.const (-1)) (s32Term x)) = some 1 := by
    rw [evalIntRV_zcmp (evalIntRV_const _ _ _ (-1)) hs32]; simp [Cmp.eval, hge]
  have hc2 : evalIntRV rv env M₀ (.app2 (.zcmp .lt) (s32Term x) (.const 32)) = some 1 := by
    rw [evalIntRV_zcmp hs32 (evalIntRV_const _ _ _ 32)]; simp [Cmp.eval, hlt32]
  have hc3 : evalIntRV rv env M₀ (.app2 (.pbin .or) t102 (.app2 (.pbin .or) t105 (.app2 (.zcmp .lt) (s32Term x) t154))) = some 1 := by
    by_cases hidx : cid.x * 8 + t / 32 < F.S * 16
    · apply evalIntRV_pbin_or_right; apply evalIntRV_pbin_or_right
      rw [evalIntRV_zcmp hs32 B.ht154]; simp [Cmp.eval, hK hidx]
    · apply evalIntRV_pbin_or_right; apply evalIntRV_pbin_or_left
      simpa [hidx] using B.ht105
  have ha := evalIntRV_pbin_and (evalIntRV_pbin_and hc1 hc2) hc3
  exact (holdsInRV_iff_evalIntRV ha).mpr (by simp)

/-- Reusable butterfly-reduction `max.s32` step for cutLines `150, 152, 154, 156, 158`. -/
private theorem bfly_max_cut_step {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} (hSafe : SafeRun L M₀ sz rv) (F : PreFacts L M₀ sz i)
    {prevSite mask : ℕ} (hmask : mask < 32) {cid : Dim3} {t : ℕ}
    (hg : InGrid L summary.ntid cid t)
    (hprev : ∀ t' : ℕ, t' < 256 →
      let v := rv.cuts prevSite (ctaKeyOf cid) t'
      0 ≤ v ∧ v < 2 ^ 32 ∧ -1 ≤ toSigned .w32 v ∧ toSigned .w32 v < 32 ∧
      (cid.x * 8 + t' / 32 < F.S * 16 → toSigned .w32 v < (F.K : ℤ))) :
    let env := threadEnv L cid t
    let raw : SymTerm := .app2 (.ibin .max ⟨.s, .w32⟩)
      (.app2 (.cutValue prevSite .w32) t10 (.var .tid))
      (.app2 (.cutValue prevSite .w32) t10 (.app2 (.ibin .xor ⟨.b, .w32⟩) (.var .tid) (.const (mask : ℤ))))
    (∃ z, evalIntRV rv env M₀ raw = some z ∧ 0 ≤ z ∧ z < 2 ^ 32) ∧
    HoldsInRV rv env M₀
      (.app2 (.pbin .and)
        (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const (-1)) (s32Term raw))
          (.app2 (.zcmp .lt) (s32Term raw) (.const 32)))
        (.app2 (.pbin .or) t102 (.app2 (.pbin .or) t105 (.app2 (.zcmp .lt) (s32Term raw) t154)))) := by
  intro env raw
  have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
  have ⟨ht'_lt, ht'_div⟩ := xor_mask_lt256 B.ht_lt hmask
  have h1 := hprev t B.ht_lt
  have h2 := hprev (t ^^^ mask) ht'_lt
  have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
  have hxor_e : evalIntRV rv env M₀ (.app2 (.ibin .xor ⟨.b, .w32⟩) (.var .tid) (.const (mask : ℤ))) =
      some ((t ^^^ mask : ℕ) : ℤ) :=
    evalIntRV_xor_w32 htid_e (evalIntRV_const _ _ _ _) (by have := B.ht_lt; omega) (by omega)
  have hc1 := evalIntRV_cutValue (s := prevSite) (w := .w32) B.hctaKey htid_e
  have hc2 := evalIntRV_cutValue (s := prevSite) (w := .w32) B.hctaKey hxor_e
  set m : ℤ := max (toSigned .w32 (rv.cuts prevSite (ctaKeyOf cid) t))
                   (toSigned .w32 (rv.cuts prevSite (ctaKeyOf cid) (t ^^^ mask)))
  have hm_ge : -1 ≤ m := le_trans h1.2.2.1 (le_max_left _ _)
  have hm_lt : m < 32 := max_lt h1.2.2.2.1 h2.2.2.2.1
  have hm_K : cid.x * 8 + t / 32 < F.S * 16 → m < (F.K : ℤ) := fun hidx =>
    max_lt (h1.2.2.2.2 hidx) (h2.2.2.2.2 (by rwa [ht'_div]))
  have hraw : evalIntRV rv env M₀ raw = some (m % 2 ^ 32) := by
    rw [evalIntRV_ibin (op := .max) (t := ⟨.s, .w32⟩) hc1 hc2 rfl, Option.some.injEq]
    simp [ITy.read, Width.bits, m]
  have hz0 : 0 ≤ m % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  have hz32 : m % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
  have hts_m : toSigned .w32 (m % 2 ^ 32) = m := by
    unfold toSigned; split_ifs with h
    · simp only [Width.bits, Nat.reduceSub, Int.reducePow] at h ⊢
      by_cases hneg : m = -1
      · rw [hneg]; decide
      · have : m % 4294967296 = m := Int.emod_eq_of_lt (by omega) (by omega); omega
    · simp only [Width.bits, Nat.reduceSub, Int.reducePow] at h ⊢
      by_cases hneg : m = -1
      · rw [hneg] at h; exfalso; exact h (by decide)
      · exact Int.emod_eq_of_lt (by omega) (by omega)
  refine ⟨⟨m % 2 ^ 32, hraw, hz0, hz32⟩, ?_⟩
  exact pack_split_bound_holds B hraw (by omega) (by omega) (fun h => by rw [hts_m]; exact hm_K h)

/-- Helper extracting bounds on `rv.cuts prevSite (ctaKeyOf cid) t'` from the DAG premise. -/
private theorem extract_prev_cut_bounds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} (hSafe : SafeRun L M₀ sz rv) (F : PreFacts L M₀ sz i)
    {prevSite : ℕ} {rawTerm : SymTerm} {cl' : CutLineSummary}
    (hcl'_eq : cl' = CutLineSummary.mk prevSite .w32
        (.app2 (.cutValue prevSite .w32) t10 (.var .tid)) (.const 1)
        [rawTerm]
        [.app2 (.pbin .and)
          (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const (-1)) (s32Term rawTerm))
            (.app2 (.zcmp .lt) (s32Term rawTerm) (.const 32)))
          (.app2 (.pbin .or) t102 (.app2 (.pbin .or) t105 (.app2 (.zcmp .lt) (s32Term rawTerm) t154)))])
    (hloop_none : summary.loopAt prevSite = none)
    (hbody : summary.CutLineBodyHoldsRV L M₀ rv cl')
    (hmatch : summary.CutValMatchesCutRV L M₀ rv cl')
    {cid : Dim3} (hg0 : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z) :
    ∀ t' : ℕ, t' < 256 →
      let v := rv.cuts prevSite (ctaKeyOf cid) t'
      0 ≤ v ∧ v < 2 ^ 32 ∧ -1 ≤ toSigned .w32 v ∧ toSigned .w32 v < 32 ∧
      (cid.x * 8 + t' / 32 < F.S * 16 → toSigned .w32 v < (F.K : ℤ)) := by
  intro t' ht'
  subst hcl'_eq
  have hg' : InGrid L summary.ntid cid t' := ⟨hg0.1, hg0.2.1, hg0.2.2, ht'⟩
  have B' := eval_base (rv := rv) (env := threadEnv L cid t') hSafe F hg' rfl rfl rfl rfl
  have htid' : evalIntRV rv (threadEnv L cid t') M₀ (.var .tid) = some (t' : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, threadEnv]
  have hb' := hbody cid t' hg' rfl 0 (by rw [hloop_none]; rfl)
  have hm' := hmatch cid t' hg' rfl 0 (by rw [hloop_none]; rfl) (ctaKeyOf cid) t'
    (by simpa [hloop_none, LoopSummary.envAt] using B'.hctaKey)
    (by simpa [hloop_none, LoopSummary.envAt] using htid')
  rcases hm' with ⟨raw, hraw_m, hraw_ev⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw_m; rw [hraw_m] at hraw_ev
  rw [hloop_none] at hraw_ev
  obtain ⟨z, hz_ev, hz0, hz32⟩ := hb'.1 rfl rawTerm (List.Mem.head _)
  rw [hloop_none] at hz_ev
  rw [hraw_ev, Option.some.injEq] at hz_ev; subst hz_ev
  have hh := hb'.2 _ (List.Mem.head _)
  rw [hloop_none] at hh
  have ⟨hge, hlt32, hK⟩ := unpack_split_bound_holds B' hraw_ev hz0 (by simpa [Width.bits] using hz32) hh
  exact ⟨hz0, by simpa [Width.bits] using hz32, hge, hlt32, hK⟩

private theorem cuts_hold_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (hSafe : SafeRun L M₀ sz rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAtRV L M₀ rv cl := by
  have hgz := extract_nctaid_z hpre
  intro cl hcl hprev cid t hg hruns iter hit
  have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
  have F := extract_pre_facts hBpos hL hpre
  dsimp only [summary] at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · -- Cut 0 (site 28): max_idx = seqlen_q * H
    have hln : summary.loopAt 28 = none := rfl
    rw [hln] at hit; cases hit
    set env := threadEnv L cid t
    have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
    refine ⟨(fun h => by cases h), fun h hh => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
    rw [hln]; dsimp only [LoopSummary.envAt]
    have hp8 : evalIntRV rv env M₀ (.var (.param 8 .w32)) = some (F.S : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_8, F.h8_eq]
    have hp16 : evalIntRV rv env M₀ (.var (.param 16 .w32)) = some 16 := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_16, F.h16_eq]
    have ht101 : evalIntRV rv env M₀ t101 = some ((F.S * 16 : ℕ) : ℤ) := by
      rw [t101, evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w32⟩) hp8 hp16 rfl, Option.some.injEq]
      have hSH := F.hSH_lt
      simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ (F.S : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (16 : ℤ)) by decide]
      rw [show (F.S : ℤ) * 16 = ((F.S * 16 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hs32 : evalIntRV rv env M₀ (s32Term t101) = some ((F.S * 16 : ℕ) : ℤ) := by
      have hc := evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M₀ 2147483648) ht101
      have hSH := F.hSH_lt
      simp only [Cmp.eval, show ¬((2147483648 : ℤ) ≤ ((F.S * 16 : ℕ) : ℤ)) by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hc
      rw [evalIntRV_selp (va := 0) hc (fun h => by omega) (fun _ => ht101)]; simp
    have heq : evalIntRV rv env M₀ (.app2 (.zcmp .eq) (s32Term t101) t9) = some 1 := by
      rw [evalIntRV_zcmp hs32 B.ht9]; simp [Cmp.eval]
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_or_right heq)).mpr rfl
  · -- Cut 1 (site 83): tOhidx = idx / seqlen_q
    have hln : summary.loopAt 83 = none := rfl
    rw [hln] at hit; cases hit
    set env := threadEnv L cid t
    have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
    refine ⟨(fun h => by cases h), fun h hh => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
    rw [hln]; dsimp only [LoopSummary.envAt]
    by_cases hidx : cid.x * 8 + t / 32 < F.S * 16
    · have hS1 : 1 ≤ F.S := by omega
      have hq : evalIntRV rv env M₀ t104 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
        rw [t104, t103]
        exact eval_fastDivmodV2 (rv := rv) (env := env) F
          (by simp [env, threadEnv, F.hload_196]) (by simp [env, threadEnv, F.hload_200])
          (by simp [env, threadEnv, F.hload_201]) B.ht3 hS1 B.hidx_31
      have ht17 : evalIntRV rv env M₀ t17 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
        rw [t17, evalIntRV_zbin_ediv B.ht14 B.ht7, Option.some.injEq, ← Int.natCast_ediv]
      have heq : evalIntRV rv env M₀ (.app2 (.zcmp .eq) t104 t17) = some 1 := by
        rw [evalIntRV_zcmp hq ht17]; simp [Cmp.eval]
      exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_or_right (evalIntRV_pbin_or_right heq))).mpr rfl
    · have h105 : evalIntRV rv env M₀ t105 = some 1 := by simpa [hidx] using B.ht105
      exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_or_right (evalIntRV_pbin_or_left h105))).mpr rfl
  · -- Cut 2 (site 85): tOmidx = idx % seqlen_q
    have hln : summary.loopAt 85 = none := rfl
    rw [hln] at hit; cases hit
    set env := threadEnv L cid t
    have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
    refine ⟨(fun h => by cases h), fun h hh => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
    rw [hln]; dsimp only [LoopSummary.envAt]
    by_cases hidx : cid.x * 8 + t / 32 < F.S * 16
    · have hS1 : 1 ≤ F.S := by omega
      have h20 := B.ht20_in hidx
      have hp192 : evalIntRV rv env M₀ (.var (.param 192 .w32)) = some (F.S : ℤ) := by
        simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_192, F.h192_eq]
      have hq_lt : (cid.x * 8 + t / 32) / F.S < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hSH := F.hSH_lt
      have hmul : evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t20 (.var (.param 192 .w32))) =
          some ((((cid.x * 8 + t / 32) / F.S) * F.S : ℕ) : ℤ) := by
        rw [evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w32⟩) h20 hp192 rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ)) by omega,
          show ¬((2147483648 : ℤ) ≤ (F.S : ℤ)) by omega]
        rw [show (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) * (F.S : ℤ) = ((((cid.x * 8 + t / 32) / F.S) * F.S : ℕ) : ℤ) by push_cast; ring]
        have hle : ((cid.x * 8 + t / 32) / F.S) * F.S ≤ cid.x * 8 + t / 32 := Nat.div_mul_le_self _ _
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hsub : evalIntRV rv env M₀ t106 =
          some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
        rw [t106, evalIntRV_ibin (op := .sub) (t := ⟨.s, .w32⟩) B.ht3 hmul rfl, Option.some.injEq]
        have hle : ((cid.x * 8 + t / 32) / F.S) * F.S ≤ cid.x * 8 + t / 32 := Nat.div_mul_le_self _ _
        have hdm : ((cid.x * 8 + t / 32 : ℕ) : ℤ) - ((((cid.x * 8 + t / 32) / F.S) * F.S : ℕ) : ℤ) =
            (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
          have := Nat.div_add_mod (cid.x * 8 + t / 32) F.S; rw [Nat.mul_comm] at this; omega
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((cid.x * 8 + t / 32 : ℕ) : ℤ)) by omega,
          show ¬((2147483648 : ℤ) ≤ ((((cid.x * 8 + t / 32) / F.S) * F.S : ℕ) : ℤ)) by omega, hdm]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have ht23 : evalIntRV rv env M₀ t23 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
        rw [t23, evalIntRV_zbin_emod B.ht14 B.ht7, Option.some.injEq, ← Int.natCast_emod]
      have heq : evalIntRV rv env M₀ (.app2 (.zcmp .eq) t106 t23) = some 1 := by
        rw [evalIntRV_zcmp hsub ht23]; simp [Cmp.eval]
      exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_or_right (evalIntRV_pbin_or_right heq))).mpr rfl
    · have h105 : evalIntRV rv env M₀ t105 = some 1 := by simpa [hidx] using B.ht105
      exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_or_right (evalIntRV_pbin_or_left h105))).mpr rfl
  · -- Cut 3 (site 148): max_valid_idx (sLSE swizzle inverse + fsetp -∞)
    have hln : summary.loopAt 148 = none := rfl
    rw [hln] at hit; cases hit
    set env := threadEnv L cid t
    have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
    obtain ⟨_, _, _, _, _, hsh_ok, hmLSEp_fit⟩ := hSafe
    have ⟨ht109_ev, ht138_ev⟩ := eval_t109_t138 B
    set x : ℕ := (t % 32) * 8 + t / 32
    have hx_lt : x < 256 := by dsimp [x]; have := B.ht_lt; omega
    have hx_and7 : x &&& 7 = t / 32 := by
      rw [show (7 : ℕ) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; dsimp [x]; have := B.ht_lt; omega
    have hx_shr3 : x / 8 = t % 32 := by dsimp [x]; have := B.ht_lt; omega
    -- Evaluate t139..t149
    have ht139 : evalIntRV rv env M₀ t139 = some ((cid.x * 8 + t / 32 : ℕ) : ℤ) := by
      rw [t139]
      have ha7 : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t138 (.const 7)) = some ((t / 32 : ℕ) : ℤ) := by
        rw [evalIntRV_ibin (op := .and) (t := ⟨.b, .w32⟩) ht138_ev (evalIntRV_const _ _ _ 7) rfl, Option.some.injEq]
        simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
          Int.emod_eq_of_lt (Int.natCast_nonneg x) (by omega : (x : ℤ) < 4294967296),
          show (7 : ℤ) % 4294967296 = 7 by decide, Int.toNat_natCast, show (7 : ℤ).toNat = 7 from rfl, hx_and7]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [evalIntRV_ibin (op := .or) (t := ⟨.b, .w32⟩) B.ht1 ha7 rfl, Option.some.injEq]
      have hidx31 := B.hidx_31
      simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((cid.x * 8 : ℕ) : ℤ) < 4294967296),
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((t / 32 : ℕ) : ℤ) < 4294967296),
        Int.toNat_natCast, or_mul8 (by have := B.ht_lt; omega : t / 32 < 8)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht140 : evalIntRV rv env M₀ t140 =
        some (if cid.x * 8 + t / 32 < F.S * 16 then 1 else 0) := by
      rw [t140, evalIntRV_pnot (evalIntRV_setp ht139 B.ht12), Option.some.injEq]
      have hidx31 := B.hidx_31; have hSH := F.hSH_lt
      simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ ((cid.x * 8 + t / 32 : ℕ) : ℤ)) by omega,
        show ¬((2147483648 : ℤ) ≤ ((F.S * 16 : ℕ) : ℤ)) by omega, Cmp.eval, decide_eq_true_eq]
      split_ifs <;> omega
    have ht141 : evalIntRV rv env M₀ t141 = some ((t % 32 : ℕ) : ℤ) := by
      rw [t141, evalIntRV_shr ht138_ev (evalIntRV_const _ _ _ 3), Option.some.injEq]
      simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, show min (3 : ℤ).toNat 32 = 3 from rfl, Int.reducePow]
      rw [show (x : ℤ) / 8 = ((x / 8 : ℕ) : ℤ) by omega, hx_shr3]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have hp68 : evalIntRV rv env M₀ (.var (.param 68 .w32)) = some (F.K : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_68, F.h68_eq]
    have ht142 : evalIntRV rv env M₀ t142 =
        some (if F.K ≤ t % 32 then 1 else 0) := by
      rw [t142, evalIntRV_setp ht141 hp68, Option.some.injEq]
      have hK := F.hK_le
      simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ ((t % 32 : ℕ) : ℤ)) by omega,
        show ¬((2147483648 : ℤ) ≤ (F.K : ℤ)) by omega, Cmp.eval, Nat.cast_le, decide_eq_true_eq]
    have ht143 : evalIntRV rv env M₀ t143 = some 1 := by
      rw [t143, evalIntRV_setp ht138_ev (evalIntRV_const _ _ _ 256), Option.some.injEq]
      simp [Cmp.eval, hx_lt]
    have ht144 : evalIntRV rv env M₀ t144 = some 1 := by
      rw [t144]
      have hsh5 : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w32⟩) t138 (.const 5)) = some ((x >>> 5 : ℕ) : ℤ) := by
        rw [evalIntRV_shr ht138_ev (evalIntRV_const _ _ _ 5), Option.some.injEq]
        simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, show min (5 : ℤ).toNat 32 = 5 from rfl, Int.reducePow]
        rw [show (x : ℤ) / 32 = ((x / 32 : ℕ) : ℤ) by omega, Nat.shiftRight_eq_div_pow]; exact Int.emod_eq_of_lt (by omega) (by omega)
      have hxv := evalIntRV_xor_w32 (b := .b) hsh5 ht138_ev (by rw [Nat.shiftRight_eq_div_pow]; omega) (by omega)
      have hv_lt : (x >>> 5) ^^^ x < 256 := Nat.xor_lt_two_pow (n := 8) (by rw [Nat.shiftRight_eq_div_pow]; omega) hx_lt
      have hsh2 : evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) t138 (.const 5)) t138) (.const 2)) = some ((((x >>> 5) ^^^ x) * 4 : ℕ) : ℤ) := by
        simpa [Nat.shiftLeft_eq] using evalIntRV_shl_u32_nat (b := .b) (k := 2) hxv (by decide) (by omega)
      rw [evalIntRV_setp hsh2 ht109_ev, Option.some.injEq]
      simp [Cmp.eval]
    have ht145 : evalIntRV rv env M₀ t145 =
        some (if cid.x * 8 + t / 32 < F.S * 16 ∧ F.K ≤ t % 32 then 1 else 0) := by
      rw [t145, evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and ht140 ht142) ht143) ht144, Option.some.injEq]
      by_cases h1 : cid.x * 8 + t / 32 < F.S * 16 <;> by_cases h2 : F.K ≤ t % 32 <;> simp [h1, h2]
    have ht146 : evalIntRV rv env M₀ t146 =
        some (if x = t then 1 else 0) := by
      have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
        simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
      rw [t146, evalIntRV_setp ht138_ev htid_e, Option.some.injEq]
      simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((9223372036854775808 : ℤ) ≤ (x : ℤ)) by omega,
        show ¬((9223372036854775808 : ℤ) ≤ (t : ℤ)) by have := B.ht_lt; omega, Cmp.eval, Nat.cast_inj, decide_eq_true_eq]
    have ht147 : evalIntRV rv env M₀ t147 =
        some (if cid.x * 8 + t / 32 < F.S * 16 ∧ F.K ≤ t % 32 then 1 else 0) := by
      rw [t147, evalIntRV_pbin_or ht145 (evalIntRV_pbin_and ht146 ht145), Option.some.injEq]
      by_cases h1 : cid.x * 8 + t / 32 < F.S * 16 ∧ F.K ≤ t % 32 <;> by_cases h2 : x = t <;> simp [h1, h2]
    have ht148 : evalIntRV rv env M₀ t148 =
        some (if cid.x * 8 + t / 32 < F.S * 16 ∧ t % 32 < F.K then 1 else 0) := by
      rw [t148, evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and ht140 (evalIntRV_pnot ht142)) ht143) ht144, Option.some.injEq]
      by_cases h1 : cid.x * 8 + t / 32 < F.S * 16 <;> by_cases h2 : F.K ≤ t % 32
      · simp [h1, h2, show ¬(t % 32 < F.K) by omega]
      · simp [h1, h2, show t % 32 < F.K by omega]
      · simp [h1, h2]
      · simp [h1, h2]
    have ht149 : evalIntRV rv env M₀ t149 =
        some (if cid.x * 8 + t / 32 < F.S * 16 ∧ t % 32 < F.K then 1 else 0) := by
      rw [t149, evalIntRV_pbin_or ht148 (evalIntRV_pbin_and ht146 ht148), Option.some.injEq]
      by_cases h1 : cid.x * 8 + t / 32 < F.S * 16 ∧ t % 32 < F.K <;> by_cases h2 : x = t <;> simp [h1, h2]
    -- Evaluate t152 in the 3 mutually exclusive cases!
    have ht152_cases : ∃ z : ℤ,
        evalIntRV rv env M₀ t152 = some z ∧
        0 ≤ z ∧ z < 2 ^ 32 ∧ -1 ≤ toSigned .w32 z ∧ toSigned .w32 z < 32 ∧
        (cid.x * 8 + t / 32 < F.S * 16 → toSigned .w32 z < (F.K : ℤ)) := by
      rw [t152]
      by_cases hidx : cid.x * 8 + t / 32 < F.S * 16
      · by_cases hspl : F.K ≤ t % 32
        · -- Case B: in-row, split ≥ numSplits → -∞ → fsetp = 0 → 4294967295 (-1)
          have h147_1 : evalIntRV rv env M₀ t147 = some 1 := by simpa [hidx, hspl] using ht147
          have h149_0 : evalIntRV rv env M₀ t149 = some 0 := by simpa [hidx, show ¬(t % 32 < F.K) by omega] using ht149
          have hc_top : evalIntRV rv env M₀ (.app2 (.pbin .and) t147 (.app1 .pnot t149)) = some 1 := by
            rw [evalIntRV_pbin_and h147_1 (evalIntRV_pnot h149_0)]; rfl
          have hval : evalRunVal rv env M₀ (.app3 .selp (.app2 (.pbin .and) t147 (.app1 .pnot t149)) (.const 4286578688)
              (.app3 .selp (.app2 (.pbin .and) t149 (.app2 (.pbin .or) (.app1 .pnot t147) (.app2 (.setp .eq ⟨.s, .w64⟩) t138 t138)))
                (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 56 .w64))
                  (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
                    (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 80 .w64)) (.app1 (.cvt false .w32 false .w64 .w64) t141) t66)
                    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) t151)))
                    (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .sub ⟨.s, .w32⟩) t139
                      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t151 (.var (.param 192 .w32)))))) (.const 2))))
                (.app1 (.initShared .w32) t109))) = some (.int 4286578688) := by
            rw [evalRunVal_selp_true hc_top]; rfl
          have hfsetp := evalIntRV_fsetp_f32 hval (evalRunVal_of_evalIntRV (evalIntRV_const rv env M₀ 4286578688)) fp_setp_ne_negInf_self
          have hsel := evalIntRV_selp (a := t0) (va := 0) hfsetp (fun h => by simp at h) (fun _ => evalIntRV_const _ _ _ 4294967295)
          simp at hsel
          refine ⟨4294967295, hsel, by decide, by decide, by simp [toSigned, Width.bits],
            by simp [toSigned, Width.bits], fun _ => by simp [toSigned, Width.bits]; omega⟩
        · -- Case C: in-row, split < numSplits → initCell(mLSE_partial) → fsetp ∈ {0, 1} → t % 32 or -1
          have hspl_lt : t % 32 < F.K := by omega
          have hS1 : 1 ≤ F.S := by omega
          have h147_0 : evalIntRV rv env M₀ t147 = some 0 := by simpa [hidx, hspl] using ht147
          have h149_1 : evalIntRV rv env M₀ t149 = some 1 := by simpa [hidx, hspl_lt] using ht149
          have hc_top : evalIntRV rv env M₀ (.app2 (.pbin .and) t147 (.app1 .pnot t149)) = some 0 :=
            evalIntRV_pbin_and_left0 h147_0
          have hc_mid : evalIntRV rv env M₀ (.app2 (.pbin .and) t149 (.app2 (.pbin .or) (.app1 .pnot t147) (.app2 (.setp .eq ⟨.s, .w64⟩) t138 t138))) = some 1 :=
            evalIntRV_pbin_and h149_1 (evalIntRV_pbin_or_left (by rw [evalIntRV_pnot h147_0]; rfl))
          -- Compute mLSE_partial address for (cid.z, t % 32, (cid.x*8+t/32)/S, (cid.x*8+t/32)%S)
          have ht151 : evalIntRV rv env M₀ t151 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
            rw [t151, t150]
            exact eval_fastDivmodV2 (rv := rv) (env := env) F
              (by simp [env, threadEnv, F.hload_196]) (by simp [env, threadEnv, F.hload_200])
              (by simp [env, threadEnv, F.hload_201]) ht139 hS1 B.hidx_31
          set q := (cid.x * 8 + t / 32) / F.S
          set rem := (cid.x * 8 + t / 32) % F.S
          have hq_lt : q < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
          have hrem_lt : rem < F.S := Nat.mod_lt _ (by omega)
          have hSH := F.hSH_lt
          have hp56 : evalIntRV rv env M₀ (.var (.param 56 .w64)) = some (paramInt L 56 .w64) := by
            simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_56]
          have hp80 : evalIntRV rv env M₀ (.var (.param 80 .w64)) = some (paramInt L 80 .w64) := by
            simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_80]
          have hp88 : evalIntRV rv env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
            simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_88]
          have hp96 : evalIntRV rv env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
            simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_96]
          have hp192 : evalIntRV rv env M₀ (.var (.param 192 .w32)) = some (F.S : ℤ) := by
            simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_192, F.h192_eq]
          have hrem_ev : evalIntRV rv env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t139
              (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t151 (.var (.param 192 .w32)))) = some (rem : ℤ) := by
            have hm : evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t151 (.var (.param 192 .w32))) =
                some ((q * F.S : ℕ) : ℤ) := by
              rw [evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w32⟩) ht151 hp192 rfl, Option.some.injEq]
              simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
                show ¬((2147483648 : ℤ) ≤ (q : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (F.S : ℤ)) by omega]
              rw [show (q : ℤ) * (F.S : ℤ) = ((q * F.S : ℕ) : ℤ) by push_cast; ring]
              have hle : q * F.S ≤ cid.x * 8 + t / 32 := Nat.div_mul_le_self _ _
              exact Int.emod_eq_of_lt (by omega) (by omega)
            rw [evalIntRV_ibin (op := .sub) (t := ⟨.s, .w32⟩) ht139 hm rfl, Option.some.injEq]
            have hle : q * F.S ≤ cid.x * 8 + t / 32 := Nat.div_mul_le_self _ _
            have hdm : ((cid.x * 8 + t / 32 : ℕ) : ℤ) - ((q * F.S : ℕ) : ℤ) = (rem : ℤ) := by
              have := Nat.div_add_mod (cid.x * 8 + t / 32) F.S; dsimp only [q, rem]; zify at this ⊢; linarith
            simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
              show ¬((2147483648 : ℤ) ≤ ((cid.x * 8 + t / 32 : ℕ) : ℤ)) by have := B.hidx_31; omega,
              show ¬((2147483648 : ℤ) ≤ ((q * F.S : ℕ) : ℤ)) by have := B.hidx_31; omega, hdm]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          set bF : Fin sz.B := ⟨cid.z, B.hcz_lt⟩
          set sF : Fin (sz.numSplits bF) := ⟨t % 32, by rw [F.hspl_eq]; exact hspl_lt⟩
          set hF : Fin sz.H := ⟨q, by rw [F.hH_eq]; exact hq_lt⟩
          set rF : Fin (sz.seqlen_q bF) := ⟨rem, by rw [F.hseq_eq]; exact hrem_lt⟩
          have ⟨haddr_nn, vcell, hvcell_load, hvcell_fp⟩ := F.hmLSEp_load bF sF hF rF
          have haddr_lt64 := hmLSEp_fit bF sF hF rF
          set exactAddr : ℤ := paramInt L 56 .w64 + ((rem : ℤ) + (t % 32 : ℕ) * signedBits .w64 (paramInt L 80 .w64) +
            (q : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4
          have haddr_ev : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 56 .w64))
              (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
                (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 80 .w64)) (.app1 (.cvt false .w32 false .w64 .w64) t141) t66)
                (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) t151)))
                (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .sub ⟨.s, .w32⟩) t139
                  (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t151 (.var (.param 192 .w32)))))) (.const 2))) = some exactAddr := by
            have ht66_ev : evalIntRV rv env M₀ t66 = some ((paramInt L 96 .w64 * (cid.z : ℤ)) % 2 ^ 64) := by
              rw [t66]; exact evalIntRV_mulLo_w64 (b := .s) hp96 B.ht22
            have hmad := evalIntRV_madLo_w64 (b := .s) hp80 (evalIntRV_cvt_nn_w32_w64 (ds := false) (ss := false) ht141 (Int.natCast_nonneg _) (by omega)) ht66_ev
            have hmulh := evalIntRV_mulLo_w64 (b := .s) hp88 (evalIntRV_cvt_nn_w32_w64 (ds := true) (ss := true) ht151 (Int.natCast_nonneg _) (by omega))
            have ha1 := evalIntRV_add_w64 (b := .s) hmad hmulh
            have ha2 := evalIntRV_add_w64 (b := .s) ha1 (evalIntRV_cvt_nn_w32_w64 (ds := true) (ss := true) hrem_ev (Int.natCast_nonneg _) (by omega))
            have hsh := evalIntRV_shl_w64 (b := .b) (c := 2) (k := 2) (by decide) rfl ha2
            rw [evalIntRV_add_w64 hp56 hsh, Option.some.injEq]
            have hcong : (paramInt L 56 .w64 +
                ((((paramInt L 80 .w64 * ↑(t % 32) + paramInt L 96 .w64 * ↑cid.z % 2 ^ 64) % 2 ^ 64 +
                  paramInt L 88 .w64 * ↑q % 2 ^ 64) % 2 ^ 64 + ↑rem) % 2 ^ 64 * 2 ^ 2 % 2 ^ 64)) % 2 ^ 64 =
                exactAddr % 2 ^ 64 := by
              have s80 := signedBits_w64_emod (paramInt L 80 .w64)
              have s88 := signedBits_w64_emod (paramInt L 88 .w64)
              have s96 := signedBits_w64_emod (paramInt L 96 .w64)
              have hstep : Int.ModEq (2 ^ 64)
                  (paramInt L 56 .w64 +
                    ((((paramInt L 80 .w64 * ↑(t % 32) + paramInt L 96 .w64 * ↑cid.z % 2 ^ 64) % 2 ^ 64 +
                      paramInt L 88 .w64 * ↑q % 2 ^ 64) % 2 ^ 64 + ↑rem) % 2 ^ 64 * 2 ^ 2 % 2 ^ 64))
                  (paramInt L 56 .w64 +
                    (((signedBits .w64 (paramInt L 80 .w64) * ↑(t % 32) +
                       signedBits .w64 (paramInt L 96 .w64) * ↑cid.z) +
                      signedBits .w64 (paramInt L 88 .w64) * ↑q) + ↑rem) * 4) :=
                Int.ModEq.add Int.ModEq.rfl
                  (mod64_mul
                    (mod64_add
                      (mod64_add
                        (mod64_add (Int.ModEq.mul s80.symm Int.ModEq.rfl) (mod64_mul s96.symm Int.ModEq.rfl))
                        (mod64_mul s88.symm Int.ModEq.rfl))
                      Int.ModEq.rfl)
                    Int.ModEq.rfl)
              exact hstep.trans (congrArg (· % 2 ^ 64) (by dsimp [exactAddr]; ring))
            rw [hcong, Int.emod_eq_of_lt haddr_nn haddr_lt64]
          have hval : evalRunVal rv env M₀ (.app3 .selp (.app2 (.pbin .and) t147 (.app1 .pnot t149)) (.const 4286578688)
              (.app3 .selp (.app2 (.pbin .and) t149 (.app2 (.pbin .or) (.app1 .pnot t147) (.app2 (.setp .eq ⟨.s, .w64⟩) t138 t138)))
                (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 56 .w64))
                  (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
                    (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 80 .w64)) (.app1 (.cvt false .w32 false .w64 .w64) t141) t66)
                    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) t151)))
                    (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .sub ⟨.s, .w32⟩) t139
                      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t151 (.var (.param 192 .w32)))))) (.const 2))))
                (.app1 (.initShared .w32) t109))) =
              some vcell := by
            rw [evalRunVal_selp_false hc_top (by decide), evalRunVal_selp_true hc_mid,
              evalRunVal_initCell haddr_ev haddr_nn, hvcell_load]
          obtain ⟨bf, hbf⟩ := fp_setp_ne_negInf_exists (Or.inl hvcell_fp)
          have hfsetp := evalIntRV_fsetp_f32 hval (evalRunVal_of_evalIntRV (evalIntRV_const rv env M₀ 4286578688)) hbf
          have hsel := evalIntRV_selp hfsetp (fun _ => B.ht0) (fun _ => evalIntRV_const _ _ _ 4294967295)
          refine ⟨_, hsel, ?_, ?_, ?_, ?_, ?_⟩
          · cases bf <;> simp <;> omega
          · cases bf <;> simp <;> omega
          · cases bf <;> simp [toSigned, Width.bits] <;> omega
          · cases bf <;> simp [toSigned, Width.bits] <;> omega
          · intro _; cases bf <;> simp [toSigned, Width.bits] <;> omega
      · -- Case A: out-of-row → initShared → fsetp ∈ {0, 1} → t % 32 or -1 (and hidx is false!)
        have h147_0 : evalIntRV rv env M₀ t147 = some 0 := by simpa [hidx] using ht147
        have h149_0 : evalIntRV rv env M₀ t149 = some 0 := by simpa [hidx] using ht149
        have hc_top : evalIntRV rv env M₀ (.app2 (.pbin .and) t147 (.app1 .pnot t149)) = some 0 :=
          evalIntRV_pbin_and_left0 h147_0
        have hc_mid : evalIntRV rv env M₀ (.app2 (.pbin .and) t149 (.app2 (.pbin .or) (.app1 .pnot t147) (.app2 (.setp .eq ⟨.s, .w64⟩) t138 t138))) = some 0 :=
          evalIntRV_pbin_and_left0 h149_0
        obtain ⟨vsh, hvsh_load, hvsh_fp⟩ := hsh_ok (((x >>> 5) ^^^ x) * 4 : ℕ)
        have hval : evalRunVal rv env M₀ (.app3 .selp (.app2 (.pbin .and) t147 (.app1 .pnot t149)) (.const 4286578688)
            (.app3 .selp (.app2 (.pbin .and) t149 (.app2 (.pbin .or) (.app1 .pnot t147) (.app2 (.setp .eq ⟨.s, .w64⟩) t138 t138)))
              (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 56 .w64))
                (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
                  (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 80 .w64)) (.app1 (.cvt false .w32 false .w64 .w64) t141) t66)
                  (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) t151)))
                  (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .sub ⟨.s, .w32⟩) t139
                    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t151 (.var (.param 192 .w32)))))) (.const 2))))
              (.app1 (.initShared .w32) t109))) =
            some vsh := by
          rw [evalRunVal_selp_false hc_top (by decide), evalRunVal_selp_false hc_mid (by decide),
            evalRunVal_initShared ht109_ev, hvsh_load]
        obtain ⟨bf, hbf⟩ := fp_setp_ne_negInf_exists hvsh_fp
        have hfsetp := evalIntRV_fsetp_f32 hval (evalRunVal_of_evalIntRV (evalIntRV_const rv env M₀ 4286578688)) hbf
        have hsel := evalIntRV_selp hfsetp (fun _ => B.ht0) (fun _ => evalIntRV_const _ _ _ 4294967295)
        refine ⟨_, hsel, ?_, ?_, ?_, ?_, fun h => absurd h hidx⟩
        · cases bf <;> simp <;> omega
        · cases bf <;> simp <;> omega
        · cases bf <;> simp [toSigned, Width.bits] <;> omega
        · cases bf <;> simp [toSigned, Width.bits] <;> omega
    obtain ⟨z, hz_ev, hz0, hz32, hge, hlt32, hK⟩ := ht152_cases
    rw [hln]; dsimp only [LoopSummary.envAt]
    refine ⟨fun _ raw hraw => ?_, fun h hh => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw; subst hraw
      exact ⟨z, hz_ev, hz0, by simpa [Width.bits] using hz32⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
      rw [t153]
      exact pack_split_bound_holds B hz_ev hge hlt32 hK
  · -- Cut 4 (site 150): butterfly max mask 16 from site 148
    have hln : summary.loopAt 150 = none := rfl; rw [hln] at hit; cases hit
    have ⟨hb, hm⟩ := hprev (summary.cutLines[3]'(by decide)) (List.getElem_mem _) (by decide)
    have hp := extract_prev_cut_bounds hSafe F (cl' := summary.cutLines[3]'(by decide)) (rawTerm := t152)
      (by dsimp only [summary, List.getElem_cons_zero, List.getElem_cons_succ, t107, t153]; rfl) rfl hb hm ⟨hg.1, hg.2.1, hg.2.2.1⟩
    have ⟨hval, hhold⟩ := bfly_max_cut_step hSafe F (prevSite := 148) (mask := 16) (by decide) hg hp
    rw [hln]; dsimp only [LoopSummary.envAt]
    refine ⟨fun _ raw hraw => ?_, fun h hh => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw; subst hraw
      rw [t156, t107]; simpa [Width.bits] using hval
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
      rw [t157, t156, t107]; exact hhold
  · -- Cut 5 (site 152): butterfly max mask 8 from site 150
    have hln : summary.loopAt 152 = none := rfl; rw [hln] at hit; cases hit
    have ⟨hb, hm⟩ := hprev (summary.cutLines[4]'(by decide)) (List.getElem_mem _) (by decide)
    have hp := extract_prev_cut_bounds hSafe F (cl' := summary.cutLines[4]'(by decide)) (rawTerm := t156)
      (by dsimp only [summary, List.getElem_cons_zero, List.getElem_cons_succ, t155, t157]; rfl) rfl hb hm ⟨hg.1, hg.2.1, hg.2.2.1⟩
    have ⟨hval, hhold⟩ := bfly_max_cut_step hSafe F (prevSite := 150) (mask := 8) (by decide) hg hp
    rw [hln]; dsimp only [LoopSummary.envAt]
    refine ⟨fun _ raw hraw => ?_, fun h hh => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw; subst hraw
      rw [t159, t155]; simpa [Width.bits] using hval
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
      rw [t160, t159, t155]; exact hhold
  · -- Cut 6 (site 154): butterfly max mask 4 from site 152
    have hln : summary.loopAt 154 = none := rfl; rw [hln] at hit; cases hit
    have ⟨hb, hm⟩ := hprev (summary.cutLines[5]'(by decide)) (List.getElem_mem _) (by decide)
    have hp := extract_prev_cut_bounds hSafe F (cl' := summary.cutLines[5]'(by decide)) (rawTerm := t159)
      (by dsimp only [summary, List.getElem_cons_zero, List.getElem_cons_succ, t158, t160]; rfl) rfl hb hm ⟨hg.1, hg.2.1, hg.2.2.1⟩
    have ⟨hval, hhold⟩ := bfly_max_cut_step hSafe F (prevSite := 152) (mask := 4) (by decide) hg hp
    rw [hln]; dsimp only [LoopSummary.envAt]
    refine ⟨fun _ raw hraw => ?_, fun h hh => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw; subst hraw
      rw [t162, t158]; simpa [Width.bits] using hval
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
      rw [t163, t162, t158]; exact hhold
  · -- Cut 7 (site 156): butterfly max mask 2 from site 154
    have hln : summary.loopAt 156 = none := rfl; rw [hln] at hit; cases hit
    have ⟨hb, hm⟩ := hprev (summary.cutLines[6]'(by decide)) (List.getElem_mem _) (by decide)
    have hp := extract_prev_cut_bounds hSafe F (cl' := summary.cutLines[6]'(by decide)) (rawTerm := t162)
      (by dsimp only [summary, List.getElem_cons_zero, List.getElem_cons_succ, t161, t163]; rfl) rfl hb hm ⟨hg.1, hg.2.1, hg.2.2.1⟩
    have ⟨hval, hhold⟩ := bfly_max_cut_step hSafe F (prevSite := 154) (mask := 2) (by decide) hg hp
    rw [hln]; dsimp only [LoopSummary.envAt]
    refine ⟨fun _ raw hraw => ?_, fun h hh => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw; subst hraw
      rw [t165, t161]; simpa [Width.bits] using hval
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
      rw [t166, t165, t161]; exact hhold
  · -- Cut 8 (site 158): butterfly max mask 1 from site 156
    have hln : summary.loopAt 158 = none := rfl; rw [hln] at hit; cases hit
    have ⟨hb, hm⟩ := hprev (summary.cutLines[7]'(by decide)) (List.getElem_mem _) (by decide)
    have hp := extract_prev_cut_bounds hSafe F (cl' := summary.cutLines[7]'(by decide)) (rawTerm := t165)
      (by dsimp only [summary, List.getElem_cons_zero, List.getElem_cons_succ, t164, t166]; rfl) rfl hb hm ⟨hg.1, hg.2.1, hg.2.2.1⟩
    have ⟨hval, hhold⟩ := bfly_max_cut_step hSafe F (prevSite := 156) (mask := 1) (by decide) hg hp
    rw [hln]; dsimp only [LoopSummary.envAt]
    refine ⟨fun _ raw hraw => ?_, fun h hh => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw; subst hraw
      rw [t167, t164]; simpa [Width.bits] using hval
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
      rw [t168, t167, t164]; exact hhold
  · -- Cut 9 (site 200): thr_max_valid_split read from sMaxValidSplit[t / 32] (writer thread (t / 32) * 32)
    have hln : summary.loopAt 200 = none := rfl; rw [hln] at hit; cases hit
    have ⟨hb, hm⟩ := hprev (summary.cutLines[8]'(by decide)) (List.getElem_mem _) (by decide)
    have hp := extract_prev_cut_bounds hSafe F (cl' := summary.cutLines[8]'(by decide)) (rawTerm := t167)
      (by dsimp only [summary, List.getElem_cons_zero, List.getElem_cons_succ, t168]; rfl) rfl hb hm ⟨hg.1, hg.2.1, hg.2.2.1⟩
    set env := threadEnv L cid t
    have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
    have ht_lt := B.ht_lt
    set t0_row : ℕ := (t / 32) * 32
    have ht0_lt : t0_row < 256 := by dsimp [t0_row]; omega
    have ht0_div : t0_row / 32 = t / 32 := by dsimp [t0_row]; omega
    have h158 := hp t0_row ht0_lt
    have ht169 : evalIntRV rv env M₀ t169 = some (((t / 32) * 4 + 1024 : ℕ) : ℤ) := by
      rw [t169]
      have hsh : evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w32⟩) t2 (.const 2)) = some (((t / 32) * 4 : ℕ) : ℤ) := by
        simpa [Nat.shiftLeft_eq] using evalIntRV_shl_u32_nat (b := .b) (k := 2) B.ht2 (by decide) (by omega)
      rw [evalIntRV_ibin (op := .add) (t := ⟨.b, .w32⟩) hsh (evalIntRV_const _ _ _ 1024) rfl, Option.some.injEq]
      simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Int.reducePow]
      rw [show ((t / 32) * 4 : ℕ) + (1024 : ℤ) = (((t / 32) * 4 + 1024 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht170 : evalIntRV rv env M₀ t170 = some (t0_row : ℤ) := by
      rw [t170]
      have hsub : evalIntRV rv env M₀ (.app2 (.ibin .sub ⟨.b, .w32⟩) t169 (.const 1024)) = some (((t / 32) * 4 : ℕ) : ℤ) := by
        rw [evalIntRV_ibin (op := .sub) (t := ⟨.b, .w32⟩) ht169 (evalIntRV_const _ _ _ 1024) rfl, Option.some.injEq]
        simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Int.reducePow]
        rw [show (((t / 32) * 4 + 1024 : ℕ) : ℤ) - 1024 = (((t / 32) * 4 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hshr : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w32⟩) t169 (.const 1024)) (.const 2)) =
          some ((t / 32 : ℕ) : ℤ) := by
        rw [evalIntRV_shr hsub (evalIntRV_const _ _ _ 2), Option.some.injEq]
        simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, show min (2 : ℤ).toNat 32 = 2 from rfl, Int.reducePow]
        rw [show (((t / 32) * 4 : ℕ) : ℤ) / 4 = ((t / 32 : ℕ) : ℤ) by omega]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      simpa [Nat.shiftLeft_eq, t0_row] using evalIntRV_shl_u32_nat (b := .u) (k := 5) hshr (by decide) (by omega)
    have hc1 : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.setp .ne ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) t170 (.const 31)) (.const 0))) = some 1 := by
      have ha : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t170 (.const 31)) = some 0 := by
        rw [evalIntRV_ibin (op := .and) (t := ⟨.b, .w32⟩) ht170 (evalIntRV_const _ _ _ 31) rfl, Option.some.injEq]
        simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (t0_row : ℤ) < 4294967296),
          show (31 : ℤ) % 4294967296 = 31 by decide, Int.toNat_natCast, show (31 : ℤ).toNat = 31 from rfl,
          show t0_row &&& 31 = 0 by rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; dsimp [t0_row]; omega]
        rfl
      rw [evalIntRV_pnot (evalIntRV_setp ha (evalIntRV_const _ _ _ 0))]; simp [Cmp.eval]
    have hc2 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.u, .w64⟩) t170 (.const 256)) = some 1 := by
      rw [evalIntRV_setp ht170 (evalIntRV_const _ _ _ 256)]; simp [Cmp.eval, ht0_lt]
    have hc3 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 5)) (.const 2)) (.const 1024))
        t169) = some 1 := by
      have hshr : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 5)) = some ((t / 32 : ℕ) : ℤ) := by
        rw [evalIntRV_shr ht170 (evalIntRV_const _ _ _ 5), Option.some.injEq]
        simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, show min (5 : ℤ).toNat 32 = 5 from rfl, Int.reducePow]
        rw [show (t0_row : ℤ) / 32 = ((t / 32 : ℕ) : ℤ) by omega]; exact Int.emod_eq_of_lt (by omega) (by omega)
      have hsh : evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 5)) (.const 2)) =
          some (((t / 32) * 4 : ℕ) : ℤ) := by
        simpa [Nat.shiftLeft_eq] using evalIntRV_shl_u32_nat (b := .b) (k := 2) hshr (by decide) (by omega)
      have hadd : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 5)) (.const 2)) (.const 1024)) =
          some (((t / 32) * 4 + 1024 : ℕ) : ℤ) := by
        rw [evalIntRV_ibin (op := .add) (t := ⟨.b, .w32⟩) hsh (evalIntRV_const _ _ _ 1024) rfl, Option.some.injEq]
        simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Int.reducePow]
        rw [show ((t / 32) * 4 : ℕ) + (1024 : ℤ) = (((t / 32) * 4 + 1024 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [evalIntRV_setp hadd ht169]; simp [Cmp.eval]
    have ht171 : evalIntRV rv env M₀ t171 = some 1 := by
      rw [t171]
      have h := evalIntRV_pbin_and (evalIntRV_pbin_and hc1 hc2) hc3
      simpa using h
    have hcond := evalIntRV_pbin_or_left (b := .app2 (.pbin .and) (.app2 (.setp .eq ⟨.s, .w64⟩) t170 (.var .tid)) t171) ht171
    have hcut158 := evalIntRV_cutValue (s := 158) (w := .w32) B.hctaKey ht170
    have ht172 : evalIntRV rv env M₀ t172 = some (rv.cuts 158 (ctaKeyOf cid) t0_row) := by
      rw [t172, evalIntRV_selp (vb := 0) hcond (fun _ => hcut158) (fun h => absurd rfl h)]; simp
    rw [hln]; dsimp only [LoopSummary.envAt]
    refine ⟨fun _ raw hraw => ?_, fun h hh => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw; subst hraw
      exact ⟨rv.cuts 158 (ctaKeyOf cid) t0_row, ht172, h158.1, by simpa [Width.bits] using h158.2.1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
      rw [t173]
      exact pack_split_bound_holds B ht172 h158.2.2.1 h158.2.2.2.1 (fun h => h158.2.2.2.2 (by rwa [ht0_div]))
  · -- Cuts 10..14 (sites 383, 229, 265, 301, 337, 383): isValueCutCall = false, rawHolds = [.const 1]
    refine ⟨(fun h => by cases h), fun h hh => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh; rfl
  · refine ⟨(fun h => by cases h), fun h hh => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh; rfl
  · refine ⟨(fun h => by cases h), fun h hh => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh; rfl
  · refine ⟨(fun h => by cases h), fun h hh => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh; rfl
  · refine ⟨(fun h => by cases h), fun h hh => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh; rfl
  · refine ⟨(fun h => by cases h), fun h hh => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh; rfl


/-! ## 6. Cut-Fact Extraction, `writes_land_under`, & `read_events_land_under` -/

private theorem extract_t73_bounds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} (hSafe : SafeRun L M₀ sz rv) (F : PreFacts L M₀ sz i)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    {cid : Dim3} {t : ℕ} (hg : InGrid L summary.ntid cid t) :
    let v := rv.cuts 200 (ctaKeyOf cid) t
    0 ≤ v ∧ v < 2 ^ 32 ∧
    (v = 4294967295 ∨ (0 ≤ v ∧ v < 32 ∧ toSigned .w32 v = v ∧
      (cid.x * 8 + t / 32 < F.S * 16 → v < (F.K : ℤ)))) := by
  set env := threadEnv L cid t
  have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
  have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
  have ht73 : evalIntRV rv env M₀ t73 = some (rv.cuts 200 (ctaKeyOf cid) t) := by
    rw [t73]; exact evalIntRV_cutValue (s := 200) (w := .w32) B.hctaKey htid_e
  have hf8 := hcuts (summary.cutFacts[8]'(by decide)) (List.getElem_mem _) cid t hg
  have hf9 := hcuts (summary.cutFacts[9]'(by decide)) (List.getElem_mem _) cid t hg
  dsimp only [summary, List.getElem_cons_zero, List.getElem_cons_succ] at hf8 hf9
  have ⟨hf8a, hf8b⟩ := holdsInRV_pbin_and_elim hf8
  have hv0 : 0 ≤ rv.cuts 200 (ctaKeyOf cid) t := by
    have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ 0) ht73)).mp hf8a
    simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
  have hv32 : rv.cuts 200 (ctaKeyOf cid) t < 2 ^ 32 := by
    have h := (holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) ht73 (evalIntRV_const _ _ _ 4294967296))).mp hf8b
    simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
  rw [t878] at hf9
  have ⟨hge, hlt32, hK⟩ := unpack_split_bound_holds B ht73 hv0 hv32 hf9
  refine ⟨hv0, hv32, ?_⟩
  unfold toSigned at hge hlt32 hK
  simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hge hlt32 hK
  by_cases hneg : 2147483648 ≤ rv.cuts 200 (ctaKeyOf cid) t
  · simp only [hneg, ↓reduceIte] at hge hlt32 hK
    exact Or.inl (by omega)
  · simp only [hneg, ↓reduceIte] at hge hlt32 hK
    refine Or.inr ⟨hv0, hlt32, ?_, hK⟩
    unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow, hneg, ↓reduceIte]

private theorem eval_t46 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {F : PreFacts L M₀ sz i} {cid : Dim3} {t : ℕ}
    (B : BaseEval rv env F cid t)
    (hp104 : env (.param 104 .w64) = some (.int (paramInt L 104 .w64)))
    (hp128 : env (.param 128 .w64) = some (.int (paramInt L 128 .w64)))
    (hp136 : env (.param 136 .w64) = some (.int (paramInt L 136 .w64)))
    (hp144 : env (.param 144 .w64) = some (.int (paramInt L 144 .w64)))
    (hidx : cid.x * 8 + t / 32 < F.S * 16) :
    let q := (cid.x * 8 + t / 32) / F.S
    let rem := (cid.x * 8 + t / 32) % F.S
    evalIntRV rv env M₀ t46 = some ((paramInt L 104 .w64 +
      ((rem : ℤ) * signedBits .w64 (paramInt L 128 .w64) + ((t % 32) * 4 : ℕ) +
       (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
       (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2) % 2 ^ 64) := by
  have hS1 : 1 ≤ F.S := by omega
  have hSH := F.hSH_lt
  set q := (cid.x * 8 + t / 32) / F.S
  set rem := (cid.x * 8 + t / 32) % F.S
  have hq_lt : q < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hrem_lt : rem < F.S := Nat.mod_lt _ (by omega)
  have ht26 : evalIntRV rv env M₀ t26 = some (rem : ℤ) := by
    rw [t26]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
  have ht43 : evalIntRV rv env M₀ t43 = some (q : ℤ) := by
    rw [t43]; exact evalIntRV_cvt_nn_w32_w64 (B.ht40_in hidx) (Int.natCast_nonneg _) (by omega)
  have hp104_e : evalIntRV rv env M₀ (.var (.param 104 .w64)) = some (paramInt L 104 .w64) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp104]
  have hp128_e : evalIntRV rv env M₀ (.var (.param 128 .w64)) = some (paramInt L 128 .w64) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp128]
  have hp136_e : evalIntRV rv env M₀ (.var (.param 136 .w64)) = some (paramInt L 136 .w64) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp136]
  have hp144_e : evalIntRV rv env M₀ (.var (.param 144 .w64)) = some (paramInt L 144 .w64) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp144]
  have hcvt44 : evalIntRV rv env M₀ (.app1 (.cvt false .w64 false .w32 .w32) t44) = some (((t % 32) * 4 : ℕ) : ℤ) := by
    rw [evalIntRV_cvt B.ht44, Option.some.injEq]
    simp only [Width.bits, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Int.reducePow,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (((t % 32) * 4 : ℕ) : ℤ) < 18446744073709551616),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (((t % 32) * 4 : ℕ) : ℤ) < 4294967296)]
  have hadd44 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app1 (.cvt false .w64 false .w32 .w32) t44) t45) =
      some (((t % 32) * 4 : ℕ) : ℤ) := by
    rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) hcvt44 B.ht45 rfl, Option.some.injEq]
    simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
      show ¬((2147483648 : ℤ) ≤ (((t % 32) * 4 : ℕ) : ℤ)) by omega,
      show ¬((2147483648 : ℤ) ≤ (0 : ℤ)) by decide, add_zero]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcvt64 := evalIntRV_cvt_nn_w32_w64 (ds := false) (ss := false) hadd44 (Int.natCast_nonneg _) (by omega)
  have hm144 := evalIntRV_mulLo_w64 (b := .s) hp144_e B.ht22
  have hadd1 := evalIntRV_add_w64 (b := .s) hm144 hcvt64
  have hmad1 := evalIntRV_madLo_w64 (b := .s) hp136_e ht43 hadd1
  have hmad2 := evalIntRV_madLo_w64 (b := .s) hp128_e ht26 hmad1
  have hsh := evalIntRV_shl_w64 (b := .b) (c := 1) (k := 1) (by decide) rfl hmad2
  rw [t46, evalIntRV_add_w64 (b := .s) hp104_e hsh, Option.some.injEq]
  exact (Int.ModEq.add Int.ModEq.rfl (mod64_mul
    (mod64_mad (signedBits_w64_emod _).symm Int.ModEq.rfl
      (mod64_mad (signedBits_w64_emod _).symm Int.ModEq.rfl
        (mod64_add (mod64_mul (signedBits_w64_emod _).symm Int.ModEq.rfl) Int.ModEq.rfl)))
    Int.ModEq.rfl)).trans (congrArg (· % 2 ^ 64) (by ring))

private theorem mO_write_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} (F : PreFacts L M₀ sz i)
    {cid : Dim3} {t : ℕ} (B : BaseEval rv env F cid t)
    (hidx : cid.x * 8 + t / 32 < F.S * 16)
    (w : WriteEventSummary) {off : ℕ} (hoff : off = 0 ∨ off = 2)
    (hview : w.elem.view = 0) (hspan : w.span = 2) (hbytes : w.bytes = 4)
    (hindices : w.elem.indicesAtRV rv env M₀ =
      some [(cid.z : ℤ), (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ),
            (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ), (((t % 32) * 4 + off : ℕ) : ℤ)])
    (haddr : evalIntRV rv env M₀ w.addr =
      some ((paramInt L 104 .w64 +
        ((((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         (((t % 32) * 4 + off : ℕ) : ℤ) +
         (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
         (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2) % 2 ^ 64))
    (layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.outputs[w.elem.view]? = some view ∧
      ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, w.elem.indicesAtRV rv env M₀ = some idx ∧
      ∃ start, evalIntRV rv env M₀ w.addr = some start ∧ 0 < w.span ∧
        (widthOfBytes w.bytes).isSome ∧
        (∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
            (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionForwardCombine_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rw [hview, hspan, hbytes]
  refine ⟨_, rfl, _, rfl, _, hindices, _, haddr, by decide, rfl, ?_⟩
  have hS1 : 1 ≤ F.S := by omega
  set q := (cid.x * 8 + t / 32) / F.S
  set rem := (cid.x * 8 + t / 32) % F.S
  set d0 := (t % 32) * 4 + off
  have hq_lt : q < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hrem_lt : rem < F.S := Nat.mod_lt _ (by omega)
  have hcz_lt := B.hcz_lt
  have ht_lt := B.ht_lt
  intro k hk
  have hd_lt : d0 + k < 128 := by dsimp [d0]; omega
  refine ⟨?_, ?_⟩
  · simp only [bumpLast, Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape]
    exact ⟨⟨Int.natCast_nonneg _, by exact_mod_cast hcz_lt⟩,
           ⟨Int.natCast_nonneg _, by rw [F.hseq_eq]; exact_mod_cast hrem_lt⟩,
           ⟨Int.natCast_nonneg _, by rw [F.hH_eq]; exact_mod_cast hq_lt⟩,
           ⟨by omega, by rw [F.hDv_eq]; dsimp [d0] at hd_lt; omega⟩, trivial⟩
  · intro e he
    rcases e with ⟨eb, er, eh, ed, ⟨⟩⟩
    simp only [bumpLast, Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
    rcases he with ⟨heb, her, heh, hed⟩
    have heb' : eb.val = cid.z := by omega
    have her' : er.val = rem := by omega
    have heh' : eh.val = q := by omega
    have hed' : ed.val = d0 + k := by omega
    refine ⟨paramInt L 104 .w64 + ((rem : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
      ((d0 + k : ℕ) : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
      (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2, .float .bf16, .w16, ?_, rfl, rfl, ?_, Or.inr ?_⟩
    · dsimp (config := { instances := true }) only [MemSpec.of, memSpec, Spec.TensorLayout.of,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      simp only [cast_eq, Option.map_some]
      rw [heb', her', heh', hed']
      exact eval_mO_addr F.hint_104 F.hint_128 F.hint_136 F.hint_144 cid.z rem q (d0 + k)
    · simp only [Width.bytes]
      congr 1; push_cast; ring
    · simp only [Width.bytes, Nat.cast_ofNat]
      have hsub : paramInt L 104 .w64 + ((rem : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
          ((d0 + k : ℕ) : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2 - (k : ℤ) * 2 =
          paramInt L 104 .w64 + ((rem : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
          (d0 : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2 := by push_cast; ring
      rw [hsub]
      have h0 := F.hmO_al; have hs0 := F.hmO_st0; have hs2 := F.hmO_st2; have hs3 := F.hmO_st3
      have hd0_even : (d0 : ℤ) % 2 = 0 := by dsimp [d0]; omega
      have hm1 : ((rem : ℤ) * signedBits .w64 (paramInt L 128 .w64)) % 2 = 0 := by rw [Int.mul_emod, show signedBits .w64 (paramInt L 128 .w64) % 2 = 0 by omega]; simp
      have hm2 : ((q : ℤ) * signedBits .w64 (paramInt L 136 .w64)) % 2 = 0 := by rw [Int.mul_emod, show signedBits .w64 (paramInt L 136 .w64) % 2 = 0 by omega]; simp
      have hm3 : ((cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64)) % 2 = 0 := by rw [Int.mul_emod, show signedBits .w64 (paramInt L 144 .w64) % 2 = 0 by omega]; simp
      omega

private theorem writes_land_inShape_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (hSafe : SafeRun L M₀ sz rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∀ w ∈ summary.writes, ∀ cid t, InGrid L summary.ntid cid t →
      LoopSummary.TripsCountedRV rv w.loop (threadEnv L cid t) M₀ ∧
      ∀ iter, LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter →
        HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
          ∃ view, layout.outputs[w.elem.view]? = some view ∧
            ∃ f_layout, view.f_layout = some f_layout ∧
            ∃ idx, w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx ∧
            ∃ start, evalIntRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.addr = some start ∧
              0 < w.span ∧ (widthOfBytes w.bytes).isSome ∧
              ∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
                ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
                  target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
                  (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) := by
  have hgz := extract_nctaid_z hpre
  intro w hw cid t hg
  have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
  have F := extract_pre_facts hBpos hL hpre
  set env := threadEnv L cid t
  have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · -- Write 0 (site 198): mLSE, view 1, span = 1, bytes = 4
    refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    cases hit
    dsimp only [LoopSummary.envAt] at hgd ⊢
    -- Unpack guard: ¬((t0 ||| ctaidY) ≠ 0 ∨ t3 ≥ t12)
    have hcy_e : evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some 0 := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, B.hcy0]
    have hor0 : evalIntRV rv env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t0 (.var (.sreg .ctaidY))) = some ((t % 32 : ℕ) : ℤ) := by
      rw [evalIntRV_ibin (op := .or) (t := ⟨.b, .w32⟩) B.ht0 hcy_e rfl, Option.some.injEq]
      simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((t % 32 : ℕ) : ℤ) < 4294967296),
        show (0 : ℤ) % 4294967296 = 0 by decide, Int.toNat_natCast, Int.toNat_zero, Nat.or_zero]
    have hne0 : evalIntRV rv env M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) (.app2 (.ibin .or ⟨.b, .w32⟩) t0 (.var (.sreg .ctaidY))) (.const 0)) =
        some (if t % 32 ≠ 0 then 1 else 0) := by
      rw [evalIntRV_setp hor0 (evalIntRV_const _ _ _ 0), Option.some.injEq]
      simp only [reduceCtorEq, ↓reduceIte, Cmp.eval, show ((t % 32 : ℕ) : ℤ) ≠ 0 ↔ t % 32 ≠ 0 by omega, decide_eq_true_eq]
    have hge_ev : evalIntRV rv env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t3 t12) =
        some (if F.S * 16 ≤ cid.x * 8 + t / 32 then 1 else 0) := by
      rw [evalIntRV_setp B.ht3 B.ht12, Option.some.injEq]
      have hidx31 := B.hidx_31; have hSH := F.hSH_lt
      simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ ((cid.x * 8 + t / 32 : ℕ) : ℤ)) by omega,
        show ¬((2147483648 : ℤ) ≤ ((F.S * 16 : ℕ) : ℤ)) by omega, Cmp.eval, Nat.cast_le, decide_eq_true_eq]
    have hgd_ev := evalIntRV_pnot (evalIntRV_pbin_or hne0 hge_ev)
    have hgd_1 := (holdsInRV_iff_evalIntRV hgd_ev).mp hgd
    have hidx : cid.x * 8 + t / 32 < F.S * 16 := by
      by_cases h1 : t % 32 ≠ 0 <;> by_cases h2 : F.S * 16 ≤ cid.x * 8 + t / 32 <;> simp [h1, h2] at hgd_1 <;> omega
    have hS1 : 1 ≤ F.S := by omega
    have hSH := F.hSH_lt
    set q := (cid.x * 8 + t / 32) / F.S
    set rem := (cid.x * 8 + t / 32) % F.S
    have hq_lt : q < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hrem_lt : rem < F.S := Nat.mod_lt _ (by omega)
    have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
    have ht21 : evalIntRV rv env M₀ t21 = some (q : ℤ) := by
      rw [t21]; exact evalIntRV_cvt_nn_w32_w64 (B.ht20_in hidx) (Int.natCast_nonneg _) (by omega)
    have ht26 : evalIntRV rv env M₀ t26 = some (rem : ℤ) := by
      rw [t26]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
    have ht27 : evalIntRV rv env M₀ t27 = some (q : ℤ) := by
      rw [t27]; exact evalIntRV_cvt_nn_w32_w64 (B.ht20_in hidx) (Int.natCast_nonneg _) (by omega)
    have ht28 : evalIntRV rv env M₀ t28 = some (rem : ℤ) := by
      rw [t28]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
    have hindices : ({ view := 1, indices := [.var (.sreg .ctaidZ), t27, t28] } : ViewElem).indicesAtRV rv env M₀ =
        some [(cid.z : ℤ), (q : ℤ), (rem : ℤ)] := by
      simp [ViewElem.indicesAtRV, hcz_e, ht27, ht28]
    have hp152 : evalIntRV rv env M₀ (.var (.param 152 .w64)) = some (paramInt L 152 .w64) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_152]
    have hp176 : evalIntRV rv env M₀ (.var (.param 176 .w64)) = some (paramInt L 176 .w64) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_176]
    have hp184 : evalIntRV rv env M₀ (.var (.param 184 .w64)) = some (paramInt L 184 .w64) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_184]
    have haddr : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 152 .w64))
        (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 176 .w64)) t21
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 184 .w64)) t22)) t26) (.const 2))) =
        some ((paramInt L 152 .w64 + ((rem : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 176 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 184 .w64)) * 4) % 2 ^ 64) := by
      have hm184 := evalIntRV_mulLo_w64 (b := .s) hp184 B.ht22
      have hmad := evalIntRV_madLo_w64 (b := .s) hp176 ht21 hm184
      have hadd := evalIntRV_add_w64 (b := .s) hmad ht26
      have hsh := evalIntRV_shl_w64 (b := .b) (c := 2) (k := 2) (by decide) rfl hadd
      rw [evalIntRV_add_w64 (b := .s) hp152 hsh, Option.some.injEq]
      exact (Int.ModEq.add Int.ModEq.rfl (mod64_mul
        (mod64_add (mod64_mad (signedBits_w64_emod _).symm Int.ModEq.rfl
          (mod64_mul (signedBits_w64_emod _).symm Int.ModEq.rfl)) Int.ModEq.rfl)
        Int.ModEq.rfl)).trans (congrArg (· % 2 ^ 64) (by ring))
    dsimp only [MemSpec.of, memSpec, FlashAttentionForwardCombine_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, _, hindices, _, haddr, by decide, rfl, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨?_, ?_⟩
    · simp only [bumpLast, Nat.cast_zero, add_zero, Spec.TensorLayout.of, Spec.TensorLayout.withBuffer,
        Spec.TensorLayout.withTolerance, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape]
      exact ⟨⟨Int.natCast_nonneg _, by exact_mod_cast B.hcz_lt⟩,
             ⟨Int.natCast_nonneg _, by rw [F.hH_eq]; exact_mod_cast hq_lt⟩,
             ⟨Int.natCast_nonneg _, by rw [F.hseq_eq]; exact_mod_cast hrem_lt⟩, trivial⟩
    · intro e he
      rcases e with ⟨eb, eh, er, ⟨⟩⟩
      simp only [bumpLast, Nat.cast_zero, add_zero, Spec.TensorLayout.of, Spec.TensorLayout.withBuffer,
        Spec.TensorLayout.withTolerance, Spec.HasShape.shape_dim,
        Spec.HasShape.shape_scalar, Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
      rcases he with ⟨heb, heh, her⟩
      have heb' : eb.val = cid.z := by omega
      have heh' : eh.val = q := by omega
      have her' : er.val = rem := by omega
      refine ⟨paramInt L 152 .w64 + ((rem : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 176 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 184 .w64)) * 4, .float .fp32, .w32, ?_, rfl, rfl, ?_, Or.inl rfl⟩
      · dsimp (config := { instances := true }) only [MemSpec.of, memSpec, Spec.TensorLayout.of,
          Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.Shape.getElem_eq_at,
          GetElem.getElem, Spec.Shape.at, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
        simp only [cast_eq, Option.map_some]
        rw [heb', heh', her']
        exact eval_mLSE_addr F.hint_152 F.hint_176 F.hint_184 cid.z q rem
      · simp
  · -- Write 1 (site 439, first bf16x2): mO, view 0, span = 2, bytes = 4
    refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    cases hit; dsimp only [LoopSummary.envAt] at hgd ⊢
    have hgd1 := (holdsInRV_iff_evalIntRV B.ht42).mp hgd
    have hidx : cid.x * 8 + t / 32 < F.S * 16 := by split_ifs at hgd1 <;> omega
    have hS1 : 1 ≤ F.S := by omega
    have hSH := F.hSH_lt
    have hq_lt : (cid.x * 8 + t / 32) / F.S < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hrem_lt : (cid.x * 8 + t / 32) % F.S < F.S := Nat.mod_lt _ (by omega)
    have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
    have ht28 : evalIntRV rv env M₀ t28 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
      rw [t28]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
    have ht43 : evalIntRV rv env M₀ t43 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
      rw [t43]; exact evalIntRV_cvt_nn_w32_w64 (B.ht40_in hidx) (Int.natCast_nonneg _) (by omega)
    have hindices : ({ view := 0, indices := [.var (.sreg .ctaidZ), t28, t43, t48] } : ViewElem).indicesAtRV rv env M₀ =
        some [(cid.z : ℤ), (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ),
              (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ), (((t % 32) * 4 + 0 : ℕ) : ℤ)] := by
      simp [ViewElem.indicesAtRV, hcz_e, ht28, ht43, B.ht48]
    have haddr := eval_t46 B
      (by simp [env, threadEnv, F.hload_104]) (by simp [env, threadEnv, F.hload_128])
      (by simp [env, threadEnv, F.hload_136]) (by simp [env, threadEnv, F.hload_144]) hidx
    exact mO_write_lands F B hidx (summary.writes[1]'(by decide)) (off := 0) (Or.inl rfl) rfl rfl rfl hindices
      (by change evalIntRV rv env M₀ t46 = _; simpa only [add_zero] using haddr) layout hlay
  · -- Write 2 (site 439, second bf16x2): mO, view 0, span = 2, bytes = 4
    refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    cases hit; dsimp only [LoopSummary.envAt] at hgd ⊢
    have hgd1 := (holdsInRV_iff_evalIntRV B.ht42).mp hgd
    have hidx : cid.x * 8 + t / 32 < F.S * 16 := by split_ifs at hgd1 <;> omega
    have hS1 : 1 ≤ F.S := by omega
    have hSH := F.hSH_lt
    have hq_lt : (cid.x * 8 + t / 32) / F.S < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hrem_lt : (cid.x * 8 + t / 32) % F.S < F.S := Nat.mod_lt _ (by omega)
    have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
    have ht28 : evalIntRV rv env M₀ t28 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
      rw [t28]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
    have ht43 : evalIntRV rv env M₀ t43 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
      rw [t43]; exact evalIntRV_cvt_nn_w32_w64 (B.ht40_in hidx) (Int.natCast_nonneg _) (by omega)
    have hd2 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 2) t47) t44) =
        some (((t % 32) * 4 + 2 : ℕ) : ℤ) := by
      have h1 := evalIntRV_add_w64 (b := .s) (evalIntRV_const rv env M₀ 2) B.ht47
      rw [evalIntRV_add_w64 (b := .s) h1 B.ht44, Option.some.injEq]
      simp only [add_zero, show (2 : ℤ) % 2 ^ 64 = 2 by decide]
      rw [show (2 : ℤ) + (((t % 32) * 4 : ℕ) : ℤ) = (((t % 32) * 4 + 2 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hindices : ({ view := 0, indices := [.var (.sreg .ctaidZ), t28, t43,
        .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 2) t47) t44] } : ViewElem).indicesAtRV rv env M₀ =
        some [(cid.z : ℤ), (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ),
              (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ), (((t % 32) * 4 + 2 : ℕ) : ℤ)] := by
      simp [ViewElem.indicesAtRV, hcz_e, ht28, ht43, hd2]
    have ht46_ev := eval_t46 B
      (by simp [env, threadEnv, F.hload_104]) (by simp [env, threadEnv, F.hload_128])
      (by simp [env, threadEnv, F.hload_136]) (by simp [env, threadEnv, F.hload_144]) hidx
    have haddr : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t46 (.const 4)) =
        some ((paramInt L 104 .w64 +
          ((((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
           (((t % 32) * 4 + 2 : ℕ) : ℤ) +
           (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
           (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2) % 2 ^ 64) := by
      rw [evalIntRV_add_w64 (b := .b) ht46_ev (evalIntRV_const _ _ _ 4), Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; push_cast; ring
    exact mO_write_lands F B hidx (summary.writes[2]'(by decide)) (off := 2) (Or.inr rfl) rfl rfl rfl hindices haddr layout hlay

private theorem writes_land_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (hSafe : SafeRun L M₀ sz rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∀ w ∈ summary.writes, summary.WriteEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv w := by
  intro w hw cid t hg
  obtain ⟨htrips, hbody⟩ := writes_land_inShape_under hSafe hL hpre w hw cid t hg
  refine ⟨htrips, fun iter hit hgd layout hlay => ?_⟩
  obtain ⟨view, hv, fl, hfl, idx, hidx, start, hst, hsp, hwb, hrun⟩ := hbody iter hit hgd layout hlay
  exact ⟨view, hv, fl, hfl, idx, hidx, start, hst, hsp, hwb, Or.inl hrun⟩

private theorem eval_t72 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {F : PreFacts L M₀ sz i} {cid : Dim3} {t : ℕ}
    (B : BaseEval rv env F cid t)
    (hp0 : env (.param 0 .w64) = some (.int (paramInt L 0 .w64)))
    (hp24 : env (.param 24 .w64) = some (.int (paramInt L 24 .w64)))
    (hp40 : env (.param 40 .w64) = some (.int (paramInt L 40 .w64)))
    (hp48 : env (.param 48 .w64) = some (.int (paramInt L 48 .w64)))
    (hidx : cid.x * 8 + t / 32 < F.S * 16) :
    let q := (cid.x * 8 + t / 32) / F.S
    let rem := (cid.x * 8 + t / 32) % F.S
    evalIntRV rv env M₀ t72 = some ((paramInt L 0 .w64 +
      ((rem : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
       (q : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
       (cid.z : ℤ) * signedBits .w64 (paramInt L 48 .w64)) * 4) % 2 ^ 64) := by
  have hS1 : 1 ≤ F.S := by omega
  have hSH := F.hSH_lt
  set q := (cid.x * 8 + t / 32) / F.S
  set rem := (cid.x * 8 + t / 32) % F.S
  have hq_lt : q < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hrem_lt : rem < F.S := Nat.mod_lt _ (by omega)
  have ht21 : evalIntRV rv env M₀ t21 = some (q : ℤ) := by
    rw [t21]; exact evalIntRV_cvt_nn_w32_w64 (B.ht20_in hidx) (Int.natCast_nonneg _) (by omega)
  have ht26 : evalIntRV rv env M₀ t26 = some (rem : ℤ) := by
    rw [t26]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
  have hp0_e : evalIntRV rv env M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp0]
  have hp24_e : evalIntRV rv env M₀ (.var (.param 24 .w64)) = some (paramInt L 24 .w64) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp24]
  have hp40_e : evalIntRV rv env M₀ (.var (.param 40 .w64)) = some (paramInt L 40 .w64) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp40]
  have hp48_e : evalIntRV rv env M₀ (.var (.param 48 .w64)) = some (paramInt L 48 .w64) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp48]
  have hcvt45 : evalIntRV rv env M₀ (.app1 (.cvt false .w32 false .w64 .w64) t45) = some 0 :=
    evalIntRV_cvt_nn_w32_w64 B.ht45 (by decide) (by decide)
  have hmad1 := evalIntRV_madLo_w64 (b := .s) hp48_e B.ht22 hcvt45
  have hmad2 := evalIntRV_madLo_w64 (b := .s) hp40_e ht21 hmad1
  have hmad3 := evalIntRV_madLo_w64 (b := .s) hp24_e ht26 hmad2
  have hsh := evalIntRV_shl_w64 (b := .b) (c := 2) (k := 2) (by decide) rfl hmad3
  rw [t72, evalIntRV_add_w64 (b := .s) hp0_e hsh, Option.some.injEq]
  exact (Int.ModEq.add Int.ModEq.rfl (mod64_mul
    (mod64_mad (signedBits_w64_emod _).symm Int.ModEq.rfl
      (mod64_mad (signedBits_w64_emod _).symm Int.ModEq.rfl
        (mod64_mad (signedBits_w64_emod _).symm Int.ModEq.rfl Int.ModEq.rfl)))
    Int.ModEq.rfl)).trans (congrArg (· % 2 ^ 64) (by ring))

private theorem mO_partial_read_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {st : (memSpec (𝕜 := 𝕜)).State sz} {inp : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} (F : PreFacts L M₀ sz inp)
    {cid : Dim3} {t : ℕ} (B : BaseEval rv env F cid t)
    (hidx : cid.x * 8 + t / 32 < F.S * 16)
    {sVal : ℕ} (hsVal : sVal < F.K)
    {elem : ViewElem} {addrT : SymTerm}
    (hview : elem.view = 3)
    (hindices : elem.indicesAtRV rv env M₀ =
      some [(cid.z : ℤ), (sVal : ℤ), (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ),
            (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ), (((t % 32) * 4 : ℕ) : ℤ)])
    (haddr : evalIntRV rv env M₀ addrT =
      some ((paramInt L 0 .w64 +
        ((((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
         (((t % 32) * 4 : ℕ) : ℤ) +
         (sVal : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
         (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
         (cid.z : ℤ) * signedBits .w64 (paramInt L 48 .w64)) * 4) % 2 ^ 64))
    (layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.inputs[elem.view]? = some view ∧
      ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, elem.indicesAtRV rv env M₀ = some idx ∧
      ∃ start, evalIntRV rv env M₀ addrT = some start ∧ 0 < (4 : ℕ) ∧
        ∀ j < (4 : ℕ), ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 4 * w_t.bytes = 16 ∧
              start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 4 * w_t.bytes = 16 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
            ((4 : ℕ) = 1 ∨ (p - j * w_t.bytes) % 16 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞(view.tensor (st, inp))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionForwardCombine_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rw [hview]
  refine ⟨_, rfl, _, rfl, _, hindices, _, haddr, by decide, ?_⟩
  have hS1 : 1 ≤ F.S := by omega
  set q := (cid.x * 8 + t / 32) / F.S
  set rem := (cid.x * 8 + t / 32) % F.S
  have hq_lt : q < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hrem_lt : rem < F.S := Nat.mod_lt _ (by omega)
  have hcz_lt := B.hcz_lt
  intro j hj
  have hd_lt : (t % 32) * 4 + j < 128 := by omega
  refine ⟨Or.inr ?_, ?_⟩
  · simp only [bumpLast, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.InShape]
    exact ⟨⟨Int.natCast_nonneg _, by exact_mod_cast hcz_lt⟩,
           ⟨Int.natCast_nonneg _, by rw [F.hspl_eq]; exact_mod_cast hsVal⟩,
           ⟨Int.natCast_nonneg _, by rw [F.hseq_eq]; exact_mod_cast hrem_lt⟩,
           ⟨Int.natCast_nonneg _, by rw [F.hH_eq]; exact_mod_cast hq_lt⟩,
           ⟨by omega, by rw [F.hDv_eq]; omega⟩, trivial⟩
  · intro e he
    rcases e with ⟨eb, es, er, eh, ed, ⟨⟩⟩
    simp only [bumpLast, Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
    rcases he with ⟨heb, hes, her, heh, hed⟩
    have heb' : eb.val = cid.z := by omega
    have hes' : es.val = sVal := by omega
    have her' : er.val = rem := by omega
    have heh' : eh.val = q := by omega
    have hed' : ed.val = (t % 32) * 4 + j := by omega
    refine ⟨paramInt L 0 .w64 + ((rem : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
      (((t % 32) * 4 + j : ℕ) : ℤ) + (sVal : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
      (q : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
      (cid.z : ℤ) * signedBits .w64 (paramInt L 48 .w64)) * 4, .float .fp32, .w32, ?_, rfl, rfl, ?_, Or.inr ⟨?_, ⟨.fp32, rfl⟩, ?_⟩⟩
    · dsimp (config := { instances := true }) only [MemSpec.of, memSpec, Spec.TensorLayout.of,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      simp only [cast_eq, Option.map_some]
      rw [heb', hes', her', heh', hed']
      exact eval_mO_partial_addr F.hint_0 F.hint_24 F.hint_32 F.hint_40 F.hint_48 cid.z sVal rem q ((t % 32) * 4 + j)
    · simp only [Width.bytes]
      congr 1; push_cast; ring
    · simp only [Width.bytes, Nat.cast_ofNat]
      have hsub : paramInt L 0 .w64 + ((rem : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
          (((t % 32) * 4 + j : ℕ) : ℤ) + (sVal : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
          (q : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 48 .w64)) * 4 - (j : ℤ) * 4 =
          paramInt L 0 .w64 + ((rem : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
          (((t % 32) * 4 : ℕ) : ℤ) + (sVal : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
          (q : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 48 .w64)) * 4 := by push_cast; ring
      rw [hsub]
      have h0 := F.hmOp_al; have hs0 := F.hmOp_st0; have hs2 := F.hmOp_st2; have hs3 := F.hmOp_st3; have hs4 := F.hmOp_st4
      have hm1 : ((rem : ℤ) * signedBits .w64 (paramInt L 24 .w64)) % 4 = 0 := by rw [Int.mul_emod, hs0]; simp
      have hm2 : ((sVal : ℤ) * signedBits .w64 (paramInt L 32 .w64)) % 4 = 0 := by rw [Int.mul_emod, hs2]; simp
      have hm3 : ((q : ℤ) * signedBits .w64 (paramInt L 40 .w64)) % 4 = 0 := by rw [Int.mul_emod, hs3]; simp
      have hm4 : ((cid.z : ℤ) * signedBits .w64 (paramInt L 48 .w64)) % 4 = 0 := by rw [Int.mul_emod, hs4]; simp
      omega
    · refine ⟨↑(inp.mO_partial eb es er eh ed), ?_⟩
      dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer,
        Spec.TensorLayout.withTolerance, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp [cast_eq, Spec.Lowering.srcValue_real]

private theorem and_4294967292_small (n : Fin 33) : n.val &&& 4294967292 = (n.val / 4) * 4 := by
  revert n; decide

/-- Shared evaluation of `t74, t75, t76, t86, t78, t79, t90, t100` and both loop trip counts from `v73`. -/
private theorem eval_split_loop_ctrl {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {F : PreFacts L M₀ sz i} {cid : Dim3} {t : ℕ}
    (B : BaseEval rv env F cid t) (htid_v : env .tid = some (.int t))
    (hv_rng : 0 ≤ rv.cuts 200 (ctaKeyOf cid) t ∧ rv.cuts 200 (ctaKeyOf cid) t < 2 ^ 32 ∧
      (rv.cuts 200 (ctaKeyOf cid) t = 4294967295 ∨
        (0 ≤ rv.cuts 200 (ctaKeyOf cid) t ∧ rv.cuts 200 (ctaKeyOf cid) t < 32 ∧
          toSigned .w32 (rv.cuts 200 (ctaKeyOf cid) t) = rv.cuts 200 (ctaKeyOf cid) t ∧
          (cid.x * 8 + t / 32 < F.S * 16 → rv.cuts 200 (ctaKeyOf cid) t < (F.K : ℤ))))) :
    let v := rv.cuts 200 (ctaKeyOf cid) t
    evalIntRV rv env M₀ t73 = some v ∧
    evalIntRV rv env M₀ t74 = some (if v < 32 then 1 else 0) ∧
    evalIntRV rv env M₀ t75 = some (if v < 3 then 1 else 0) ∧
    evalIntRV rv env M₀ t76 = some (if v < 3 then 1 else 0) ∧
    evalIntRV rv env M₀ t86 = some (if 3 ≤ v ∧ v < 32 then 1 else 0) ∧
    (v < 32 →
      evalIntRV rv env M₀ t78 = some (v + 1) ∧
      evalIntRV rv env M₀ t79 = some ((v + 1) % 4) ∧
      evalIntRV rv env M₀ t82 = some ((v + 1) % 4) ∧
      ((v + 1) % 4 ≠ 0 → HoldsInRV rv env M₀ t83) ∧
      evalIntRV rv env M₀ t90 = some (((v + 1) / 4) * 4) ∧
      (3 ≤ v → evalIntRV rv env M₀ t94 = some ((v + 1) / 4) ∧ HoldsInRV rv env M₀ t95)) ∧
    evalIntRV rv env M₀ t100 = some (if 3 ≤ v ∧ v < 32 ∧ (v + 1) % 4 ≠ 0 then 1 else 0) := by
  obtain ⟨hv0, hv32, hv_cases⟩ := hv_rng
  set v := rv.cuts 200 (ctaKeyOf cid) t
  have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, htid_v]
  have ht73 : evalIntRV rv env M₀ t73 = some v := by
    rw [t73]; exact evalIntRV_cutValue (s := 200) (w := .w32) B.hctaKey htid_e
  have ht74 : evalIntRV rv env M₀ t74 = some (if v < 32 then 1 else 0) := by
    rw [t74, evalIntRV_pnot (evalIntRV_setp ht73 (evalIntRV_const _ _ _ 2147483646)), Option.some.injEq]
    simp only [reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq]
    rcases hv_cases with h | h <;> split_ifs <;> omega
  have ht75 : evalIntRV rv env M₀ t75 = some (if v < 3 then 1 else 0) := by
    rw [t75, evalIntRV_setp ht73 (evalIntRV_const _ _ _ 3), Option.some.injEq]
    simp [Cmp.eval]
  have ht76 : evalIntRV rv env M₀ t76 = some (if v < 3 then 1 else 0) := by
    rw [t76, evalIntRV_pbin_and ht74 ht75, Option.some.injEq]
    rcases hv_cases with h | h <;> by_cases h1 : v < 32 <;> by_cases h2 : v < 3 <;> simp [h1, h2] <;> omega
  have ht86 : evalIntRV rv env M₀ t86 = some (if 3 ≤ v ∧ v < 32 then 1 else 0) := by
    rw [t86, evalIntRV_pbin_and ht74 (evalIntRV_pnot ht75), Option.some.injEq]
    rcases hv_cases with h | h <;> by_cases h1 : v < 32 <;> by_cases h2 : v < 3 <;> simp [h1, h2] <;> omega
  have hsmall : v < 32 →
      evalIntRV rv env M₀ t78 = some (v + 1) ∧
      evalIntRV rv env M₀ t79 = some ((v + 1) % 4) ∧
      evalIntRV rv env M₀ t82 = some ((v + 1) % 4) ∧
      ((v + 1) % 4 ≠ 0 → HoldsInRV rv env M₀ t83) ∧
      evalIntRV rv env M₀ t90 = some (((v + 1) / 4) * 4) ∧
      (3 ≤ v → evalIntRV rv env M₀ t94 = some ((v + 1) / 4) ∧ HoldsInRV rv env M₀ t95) := by
    intro hlt32
    set m : ℕ := (v + 1).toNat
    have hm_eq : (m : ℤ) = v + 1 := by omega
    have hm_lt : m < 33 := by omega
    have ht78 : evalIntRV rv env M₀ t78 = some (v + 1) := by
      rw [t78, evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) ht73 (evalIntRV_const _ _ _ 1) rfl, Option.some.injEq]
      simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ v) by omega, show ¬((2147483648 : ℤ) ≤ (1 : ℤ)) by decide]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht79 : evalIntRV rv env M₀ t79 = some ((v + 1) % 4) := by
      rw [t79, evalIntRV_ibin (op := .and) (t := ⟨.b, .w32⟩) ht78 (evalIntRV_const _ _ _ 3) rfl, Option.some.injEq]
      simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
        Int.emod_eq_of_lt (by omega : 0 ≤ v + 1) (by omega : v + 1 < 4294967296),
        show (3 : ℤ) % 4294967296 = 3 by decide, show (3 : ℤ).toNat = 3 from rfl,
        show (v + 1).toNat &&& 3 = (v + 1).toNat % 4 from by
          rw [show (3 : ℕ) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]]
      have hcast : (((v + 1).toNat % 4 : ℕ) : ℤ) = (v + 1) % 4 := by omega
      rw [hcast]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht80 : evalIntRV rv env M₀ t80 = some ((v + 1) % 4) := by
      rw [t80]; exact evalIntRV_cvt_nn_w32_w64 ht79 (by omega) (by omega)
    have ht81 : evalIntRV rv env M₀ t81 = some ((((v + 1) % 4) - 1) % 2 ^ 64) := by
      rw [t81, evalIntRV_ibin (op := .sub) (t := ⟨.s, .w64⟩) ht80 (evalIntRV_const _ _ _ 1) rfl, Option.some.injEq]
      simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((9223372036854775808 : ℤ) ≤ (v + 1) % 4) by omega,
        show ¬((9223372036854775808 : ℤ) ≤ (1 : ℤ)) by decide]
    have ht82 : evalIntRV rv env M₀ t82 = some ((v + 1) % 4) := by
      rw [t82, evalIntRV_add_w64 (b := .s) ht81 (evalIntRV_const _ _ _ 1), Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht83 : (v + 1) % 4 ≠ 0 → HoldsInRV rv env M₀ t83 := by
      intro hne0
      have ht81' : evalIntRV rv env M₀ t81 = some ((v + 1) % 4 - 1) := by
        rw [ht81, Option.some.injEq]; exact Int.emod_eq_of_lt (by omega) (by omega)
      have hc1 : evalIntRV rv env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) t80) = some 1 := by
        rw [evalIntRV_setp (evalIntRV_const _ _ _ 1) ht80, Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((9223372036854775808 : ℤ) ≤ (1 : ℤ)) by decide,
          show ¬((9223372036854775808 : ℤ) ≤ (v + 1) % 4) by omega, Cmp.eval]
        simp [show (1 : ℤ) ≤ (v + 1) % 4 by omega]
      have hrem : evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t81 (.const 1)) = some 0 := by
        rw [evalIntRV_ibin (op := .rem) (t := ⟨.s, .w64⟩) ht81' (evalIntRV_const _ _ _ 1) (r := 0) (by
          simp only [IBin.eval, ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
            show ¬((9223372036854775808 : ℤ) ≤ (v + 1) % 4 - 1) by omega,
            show ¬((9223372036854775808 : ℤ) ≤ (1 : ℤ)) by decide,
            show (1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ -1 by decide, and_false, or_false, reduceCtorEq, ↓reduceIte, Int.tmod_one]), Option.some.injEq]
        rfl
      have hc2 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t81 (.const 1)) (.const 0)) = some 1 := by
        rw [evalIntRV_setp hrem (evalIntRV_const _ _ _ 0)]; simp [Cmp.eval]
      have hmul := evalIntRV_mulLo_w64 (b := .s) (evalIntRV_const rv env M₀ 1) ht81'
      have hadd := evalIntRV_add_w64 (b := .s) (evalIntRV_const rv env M₀ 1) hmul
      have hadd' : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t81)) =
          some ((v + 1) % 4) := by
        rw [hadd, Option.some.injEq, one_mul, Int.add_emod, Int.emod_emod, ← Int.add_emod,
          show (1 : ℤ) + ((v + 1) % 4 - 1) = (v + 1) % 4 by ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hc3 : evalIntRV rv env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t81)) (.const 4294967295)) = some 1 := by
        rw [evalIntRV_setp hadd' (evalIntRV_const _ _ _ 4294967295), Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((9223372036854775808 : ℤ) ≤ (v + 1) % 4) by omega,
          show ¬((9223372036854775808 : ℤ) ≤ (4294967295 : ℤ)) by decide, Cmp.eval]
        simp [show (v + 1) % 4 ≤ 4294967295 by omega]
      rw [t83]
      exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and hc1 hc2) hc3)).mpr rfl
    have ht90 : evalIntRV rv env M₀ t90 = some (((v + 1) / 4) * 4) := by
      rw [t90, evalIntRV_ibin (op := .and) (t := ⟨.b, .w32⟩) ht78 (evalIntRV_const _ _ _ 4294967292) rfl, Option.some.injEq]
      simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
        Int.emod_eq_of_lt (by omega : 0 ≤ v + 1) (by omega : v + 1 < 4294967296),
        show (4294967292 : ℤ) % 4294967296 = 4294967292 by decide,
        show (4294967292 : ℤ).toNat = 4294967292 from rfl]
      have hbit := and_4294967292_small ⟨m, hm_lt⟩
      dsimp only [m] at hbit
      rw [hbit]
      have hcast : ((((v + 1).toNat / 4) * 4 : ℕ) : ℤ) = ((v + 1) / 4) * 4 := by omega
      rw [hcast]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have hge3 : 3 ≤ v → evalIntRV rv env M₀ t94 = some ((v + 1) / 4) ∧ HoldsInRV rv env M₀ t95 := by
      intro hv3
      have ht91 : evalIntRV rv env M₀ t91 = some (((v + 1) / 4) * 4) := by
        rw [t91]; exact evalIntRV_cvt_nn_w32_w64 ht90 (by omega) (by omega)
      have ht92 : evalIntRV rv env M₀ t92 = some (((v + 1) / 4) * 4 - 4) := by
        rw [t92, evalIntRV_ibin (op := .sub) (t := ⟨.s, .w64⟩) ht91 (evalIntRV_const _ _ _ 4) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((9223372036854775808 : ℤ) ≤ ((v + 1) / 4) * 4) by omega,
          show ¬((9223372036854775808 : ℤ) ≤ (4 : ℤ)) by decide]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have ht93 : evalIntRV rv env M₀ t93 = some ((v + 1) / 4 - 1) := by
        rw [t93, evalIntRV_ibin (op := .div) (t := ⟨.s, .w64⟩) ht92 (evalIntRV_const _ _ _ 4) (r := (v + 1) / 4 - 1) (by
          simp only [IBin.eval, ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
            show ¬((9223372036854775808 : ℤ) ≤ ((v + 1) / 4) * 4 - 4) by omega,
            show ¬((9223372036854775808 : ℤ) ≤ (4 : ℤ)) by decide,
            show (4 : ℤ) ≠ 0 by decide, show (4 : ℤ) ≠ -1 by decide, and_false, or_false, ↓reduceIte,
            show (((v + 1) / 4) * 4 - 4).tdiv 4 = (v + 1) / 4 - 1 from by
              rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega]), Option.some.injEq]
        simp only [Width.bits, Int.reducePow]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have ht94 : evalIntRV rv env M₀ t94 = some ((v + 1) / 4) := by
        rw [t94, evalIntRV_add_w64 (b := .s) ht93 (evalIntRV_const _ _ _ 1), Option.some.injEq, sub_add_cancel]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      refine ⟨ht94, ?_⟩
      have hc1 : evalIntRV rv env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 4) t91) = some 1 := by
        rw [evalIntRV_setp (evalIntRV_const _ _ _ 4) ht91, Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((9223372036854775808 : ℤ) ≤ (4 : ℤ)) by decide,
          show ¬((9223372036854775808 : ℤ) ≤ ((v + 1) / 4) * 4) by omega, Cmp.eval]
        simp [show (4 : ℤ) ≤ ((v + 1) / 4) * 4 by omega]
      have hrem : evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t92 (.const 4)) = some 0 := by
        rw [evalIntRV_ibin (op := .rem) (t := ⟨.s, .w64⟩) ht92 (evalIntRV_const _ _ _ 4) (r := 0) (by
          simp only [IBin.eval, ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
            show ¬((9223372036854775808 : ℤ) ≤ ((v + 1) / 4) * 4 - 4) by omega,
            show ¬((9223372036854775808 : ℤ) ≤ (4 : ℤ)) by decide,
            show (4 : ℤ) ≠ 0 by decide, show (4 : ℤ) ≠ -1 by decide, and_false, or_false, reduceCtorEq, ↓reduceIte,
            show (((v + 1) / 4) * 4 - 4).tmod 4 = 0 from by
              rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega]), Option.some.injEq]
        rfl
      have hc2 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t92 (.const 4)) (.const 0)) = some 1 := by
        rw [evalIntRV_setp hrem (evalIntRV_const _ _ _ 0)]; simp [Cmp.eval]
      have hmul := evalIntRV_mulLo_w64 (b := .s) (evalIntRV_const rv env M₀ 4) ht93
      have hadd := evalIntRV_add_w64 (b := .s) (evalIntRV_const rv env M₀ 4) hmul
      have hadd' : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 4) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 4) t93)) =
          some (((v + 1) / 4) * 4) := by
        rw [hadd, Option.some.injEq, Int.add_emod, Int.emod_emod, ← Int.add_emod,
          show (4 : ℤ) + 4 * ((v + 1) / 4 - 1) = ((v + 1) / 4) * 4 by ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hc3 : evalIntRV rv env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 4) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 4) t93)) (.const 4294967295)) = some 1 := by
        rw [evalIntRV_setp hadd' (evalIntRV_const _ _ _ 4294967295), Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((9223372036854775808 : ℤ) ≤ ((v + 1) / 4) * 4) by omega,
          show ¬((9223372036854775808 : ℤ) ≤ (4294967295 : ℤ)) by decide, Cmp.eval]
        simp [show ((v + 1) / 4) * 4 ≤ 4294967295 by omega]
      rw [t95]
      exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and hc1 hc2) hc3)).mpr rfl
    exact ⟨ht78, ht79, ht82, ht83, ht90, hge3⟩
  have ht100 : evalIntRV rv env M₀ t100 = some (if 3 ≤ v ∧ v < 32 ∧ (v + 1) % 4 ≠ 0 then 1 else 0) := by
    rw [t100]
    by_cases h86 : 3 ≤ v ∧ v < 32
    · have h86_1 : evalIntRV rv env M₀ t86 = some 1 := by simpa [h86] using ht86
      have h79 := (hsmall h86.2).2.1
      have hne : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.setp .eq ⟨.b, .w32⟩) t79 (.const 0))) =
          some (if (v + 1) % 4 ≠ 0 then 1 else 0) := by
        rw [evalIntRV_pnot (evalIntRV_setp h79 (evalIntRV_const _ _ _ 0)), Option.some.injEq]
        simp only [reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq]
        split_ifs <;> omega
      rw [evalIntRV_pbin_and h86_1 hne, Option.some.injEq]
      split_ifs <;> simp_all
    · have h86_0 : evalIntRV rv env M₀ t86 = some 0 := by simpa [h86] using ht86
      rw [evalIntRV_pbin_and_left0 h86_0, Option.some.injEq]
      split_ifs <;> simp_all
  exact ⟨ht73, ht74, ht75, ht76, ht86, hsmall, ht100⟩

private theorem eval_mO_partial_split_addr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {F : PreFacts L M₀ sz i} {cid : Dim3} {t : ℕ}
    (B : BaseEval rv env F cid t)
    (hp0 : env (.param 0 .w64) = some (.int (paramInt L 0 .w64)))
    (hp24 : env (.param 24 .w64) = some (.int (paramInt L 24 .w64)))
    (hp32 : env (.param 32 .w64) = some (.int (paramInt L 32 .w64)))
    (hp40 : env (.param 40 .w64) = some (.int (paramInt L 40 .w64)))
    (hp48 : env (.param 48 .w64) = some (.int (paramInt L 48 .w64)))
    (hidx : cid.x * 8 + t / 32 < F.S * 16)
    {sT : SymTerm} {sVal : ℕ} (hsT : evalIntRV rv env M₀ sT = some (sVal : ℤ)) :
    evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t72
      (.app2 (.shl ⟨.b, .w64⟩) (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 32 .w64)) sT t44) (.const 2))) =
      some ((paramInt L 0 .w64 +
        ((((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
         (((t % 32) * 4 : ℕ) : ℤ) +
         (sVal : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
         (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
         (cid.z : ℤ) * signedBits .w64 (paramInt L 48 .w64)) * 4) % 2 ^ 64) := by
  have ht72_ev := eval_t72 B hp0 hp24 hp40 hp48 hidx
  have hp32_e : evalIntRV rv env M₀ (.var (.param 32 .w64)) = some (paramInt L 32 .w64) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp32]
  have hmad := evalIntRV_madLo_w64 (b := .s) hp32_e hsT B.ht44
  have hsh := evalIntRV_shl_w64 (b := .b) (c := 2) (k := 2) (by decide) rfl hmad
  rw [evalIntRV_add_w64 (b := .s) ht72_ev hsh, Option.some.injEq]
  exact (Int.ModEq.add (Int.mod_modEq _ _)
    (mod64_mul (mod64_mad (signedBits_w64_emod _).symm Int.ModEq.rfl Int.ModEq.rfl) Int.ModEq.rfl)).trans
    (congrArg (· % 2 ^ 64) (by ring))

private theorem read_events_land_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (hSafe : SafeRun L M₀ sz rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) :
    ∀ r ∈ summary.reads, summary.ReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv r := by
  have hgz := extract_nctaid_z hpre
  intro r hr
  dsimp only [summary] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Read 0 (site 62): mLSE_partial, view 4, span = 1, bytes = 4
    intro cid t hg
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    set env := threadEnv L cid t
    have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
    refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    cases hit; dsimp only [LoopSummary.envAt] at hgd ⊢
    have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
    have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
    have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
    have ht_lt := B.ht_lt
    have ht62 : evalIntRV rv env M₀ t62 = some ((t % 8 : ℕ) : ℤ) := by
      rw [t62, evalIntRV_ibin (op := .and) (t := ⟨.b, .w32⟩) htid_e (evalIntRV_const _ _ _ 7) rfl, Option.some.injEq]
      simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
        Int.emod_eq_of_lt (Int.natCast_nonneg t) (by omega : (t : ℤ) < 4294967296),
        show (7 : ℤ) % 4294967296 = 7 by decide, Int.toNat_natCast, show (7 : ℤ).toNat = 7 from rfl,
        show t &&& 7 = t % 8 from by rw [show (7 : ℕ) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hidx'_31 : cid.x * 8 + t % 8 < 2 ^ 31 := by have := B.hidx_31; omega
    have ht63 : evalIntRV rv env M₀ t63 = some ((cid.x * 8 + t % 8 : ℕ) : ℤ) := by
      rw [t63, evalIntRV_ibin (op := .or) (t := ⟨.b, .w32⟩) B.ht1 ht62 rfl, Option.some.injEq]
      simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((cid.x * 8 : ℕ) : ℤ) < 4294967296),
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((t % 8 : ℕ) : ℤ) < 4294967296),
        Int.toNat_natCast, or_mul8 (by omega : t % 8 < 8)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht64 : evalIntRV rv env M₀ t64 = some ((t / 8 : ℕ) : ℤ) := by
      rw [t64, evalIntRV_shr htid_e (evalIntRV_const _ _ _ 3), Option.some.injEq]
      simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, show min (3 : ℤ).toNat 32 = 3 from rfl, Int.reducePow]
      rw [show (t : ℤ) / 8 = ((t / 8 : ℕ) : ℤ) by omega]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht65 : evalIntRV rv env M₀ t65 = some ((t / 8 : ℕ) : ℤ) := by
      rw [t65]; exact evalIntRV_cvt_nn_w32_w64 ht64 (by omega) (by omega)
    have hp68 : evalIntRV rv env M₀ (.var (.param 68 .w32)) = some (F.K : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_68, F.h68_eq]
    have hc1 : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) t63 t12)) =
        some (if cid.x * 8 + t % 8 < F.S * 16 then 1 else 0) := by
      rw [evalIntRV_pnot (evalIntRV_setp ht63 B.ht12), Option.some.injEq]
      have hSH := F.hSH_lt
      simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ ((cid.x * 8 + t % 8 : ℕ) : ℤ)) by omega,
        show ¬((2147483648 : ℤ) ≤ ((F.S * 16 : ℕ) : ℤ)) by omega, Cmp.eval, decide_eq_true_eq]
      split_ifs <;> omega
    have hc2 : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) t64 (.var (.param 68 .w32)))) =
        some (if t / 8 < F.K then 1 else 0) := by
      rw [evalIntRV_pnot (evalIntRV_setp ht64 hp68), Option.some.injEq]
      have hK := F.hK_le
      simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ ((t / 8 : ℕ) : ℤ)) by omega,
        show ¬((2147483648 : ℤ) ≤ (F.K : ℤ)) by omega, Cmp.eval, decide_eq_true_eq]
      split_ifs <;> omega
    have hgd1 := (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and hc1 hc2)).mp hgd
    have ⟨hidx', hspl'⟩ : cid.x * 8 + t % 8 < F.S * 16 ∧ t / 8 < F.K := by
      by_cases h1 : cid.x * 8 + t % 8 < F.S * 16 <;> by_cases h2 : t / 8 < F.K <;> simp [h1, h2] at hgd1 <;> exact ⟨h1, h2⟩
    have hS1 : 1 ≤ F.S := by omega
    have hSH := F.hSH_lt
    set q' := (cid.x * 8 + t % 8) / F.S
    set rem' := (cid.x * 8 + t % 8) % F.S
    have hq'_lt : q' < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hrem'_lt : rem' < F.S := Nat.mod_lt _ (by omega)
    have ht70 : evalIntRV rv env M₀ t70 = some (q' : ℤ) := by
      rw [t70, t67]
      exact eval_fastDivmodV2 (rv := rv) (env := env) F
        (by simp [env, threadEnv, F.hload_196]) (by simp [env, threadEnv, F.hload_200])
        (by simp [env, threadEnv, F.hload_201]) ht63 hS1 hidx'_31
    have ht71 : evalIntRV rv env M₀ t71 = some (q' : ℤ) := by
      rw [t71]; exact evalIntRV_cvt_nn_w32_w64 ht70 (Int.natCast_nonneg _) (by omega)
    have hp192 : evalIntRV rv env M₀ (.var (.param 192 .w32)) = some (F.S : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_192, F.h192_eq]
    have hrem64 : evalIntRV rv env M₀ (.app2 (.ibin .sub ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 8))
          (.app1 (.cvt true .w32 false .w64 .w64) t62))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) t71
          (.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 192 .w32))))) = some (rem' : ℤ) := by
      have hcx64 := evalIntRV_cvt_nn_w32_w64 (ss := true) (ds := false) hcx_e (Int.natCast_nonneg _) (by omega)
      have hm8 := evalIntRV_mulLo_w64 (b := .s) hcx64 (evalIntRV_const _ _ _ 8)
      have h62_64 := evalIntRV_cvt_nn_w32_w64 (ss := true) (ds := false) ht62 (Int.natCast_nonneg _) (by omega)
      have ha8 := evalIntRV_add_w64 (b := .s) hm8 h62_64
      have ha8' : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 8))
          (.app1 (.cvt true .w32 false .w64 .w64) t62)) = some ((cid.x * 8 + t % 8 : ℕ) : ℤ) := by
        rw [ha8, Option.some.injEq, Int.add_emod, Int.emod_emod, ← Int.add_emod,
          show (cid.x : ℤ) * 8 + ((t % 8 : ℕ) : ℤ) = ((cid.x * 8 + t % 8 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hp192_64 := evalIntRV_cvt_nn_w32_w64 (ss := true) (ds := false) hp192 (Int.natCast_nonneg _) (by omega)
      have hmul := evalIntRV_mulLo_w64 (b := .s) ht71 hp192_64
      have hle : q' * F.S ≤ cid.x * 8 + t % 8 := Nat.div_mul_le_self _ _
      have hmul' : evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) t71
          (.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 192 .w32)))) = some ((q' * F.S : ℕ) : ℤ) := by
        rw [hmul, Option.some.injEq, show (q' : ℤ) * (F.S : ℤ) = ((q' * F.S : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [evalIntRV_ibin (op := .sub) (t := ⟨.s, .w64⟩) ha8' hmul' rfl, Option.some.injEq]
      have hdm : ((cid.x * 8 + t % 8 : ℕ) : ℤ) - ((q' * F.S : ℕ) : ℤ) = (rem' : ℤ) := by
        have := Nat.div_add_mod (cid.x * 8 + t % 8) F.S; dsimp only [q', rem']; zify at this ⊢; linarith
      simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((9223372036854775808 : ℤ) ≤ ((cid.x * 8 + t % 8 : ℕ) : ℤ)) by omega,
        show ¬((9223372036854775808 : ℤ) ≤ ((q' * F.S : ℕ) : ℤ)) by omega, hdm]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    have hrem32 : evalIntRV rv env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t63
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t70 (.var (.param 192 .w32)))) = some (rem' : ℤ) := by
      have hle : q' * F.S ≤ cid.x * 8 + t % 8 := Nat.div_mul_le_self _ _
      have hm : evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t70 (.var (.param 192 .w32))) = some ((q' * F.S : ℕ) : ℤ) := by
        rw [evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w32⟩) ht70 hp192 rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ (q' : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (F.S : ℤ)) by omega]
        rw [show (q' : ℤ) * (F.S : ℤ) = ((q' * F.S : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      rw [evalIntRV_ibin (op := .sub) (t := ⟨.s, .w32⟩) ht63 hm rfl, Option.some.injEq]
      have hdm : ((cid.x * 8 + t % 8 : ℕ) : ℤ) - ((q' * F.S : ℕ) : ℤ) = (rem' : ℤ) := by
        have := Nat.div_add_mod (cid.x * 8 + t % 8) F.S; dsimp only [q', rem']; zify at this ⊢; linarith
      simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ ((cid.x * 8 + t % 8 : ℕ) : ℤ)) by omega,
        show ¬((2147483648 : ℤ) ≤ ((q' * F.S : ℕ) : ℤ)) by omega, hdm]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    have hp56 : evalIntRV rv env M₀ (.var (.param 56 .w64)) = some (paramInt L 56 .w64) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_56]
    have hp80 : evalIntRV rv env M₀ (.var (.param 80 .w64)) = some (paramInt L 80 .w64) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_80]
    have hp88 : evalIntRV rv env M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_88]
    have hp96 : evalIntRV rv env M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_96]
    have haddr : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 56 .w64))
        (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 80 .w64)) t65 t66)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) t70)))
          (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .sub ⟨.s, .w32⟩) t63
            (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t70 (.var (.param 192 .w32)))))) (.const 2))) =
        some ((paramInt L 56 .w64 + ((rem' : ℤ) + ((t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
          (q' : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4) % 2 ^ 64) := by
      have ht66_ev : evalIntRV rv env M₀ t66 = some ((paramInt L 96 .w64 * (cid.z : ℤ)) % 2 ^ 64) := by
        rw [t66]; exact evalIntRV_mulLo_w64 (b := .s) hp96 B.ht22
      have hmad := evalIntRV_madLo_w64 (b := .s) hp80 ht65 ht66_ev
      have hmulh := evalIntRV_mulLo_w64 (b := .s) hp88 (evalIntRV_cvt_nn_w32_w64 (ds := true) (ss := true) ht70 (Int.natCast_nonneg _) (by omega))
      have ha1 := evalIntRV_add_w64 (b := .s) hmad hmulh
      have ha2 := evalIntRV_add_w64 (b := .s) ha1 (evalIntRV_cvt_nn_w32_w64 (ds := true) (ss := true) hrem32 (Int.natCast_nonneg _) (by omega))
      have hsh := evalIntRV_shl_w64 (b := .b) (c := 2) (k := 2) (by decide) rfl ha2
      rw [evalIntRV_add_w64 (b := .s) hp56 hsh, Option.some.injEq]
      exact (Int.ModEq.add Int.ModEq.rfl (mod64_mul
        (mod64_add (mod64_add (mod64_mad (signedBits_w64_emod _).symm Int.ModEq.rfl
            (mod64_mul (signedBits_w64_emod _).symm Int.ModEq.rfl))
          (mod64_mul (signedBits_w64_emod _).symm Int.ModEq.rfl)) Int.ModEq.rfl)
        Int.ModEq.rfl)).trans (congrArg (· % 2 ^ 64) (by ring))
    dsimp only [MemSpec.of, memSpec, FlashAttentionForwardCombine_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), ((t / 8 : ℕ) : ℤ), (q' : ℤ), (rem' : ℤ)],
      by simp [ViewElem.indicesAtRV, hcz_e, ht65, ht71, hrem64], _, haddr, by decide, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨Or.inr ?_, ?_⟩
    · simp only [bumpLast, Nat.cast_zero, add_zero, Spec.TensorLayout.of, Spec.TensorLayout.withBuffer,
        Spec.TensorLayout.withTolerance, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape]
      exact ⟨⟨Int.natCast_nonneg _, by exact_mod_cast B.hcz_lt⟩,
             ⟨Int.natCast_nonneg _, by rw [F.hspl_eq]; exact_mod_cast hspl'⟩,
             ⟨Int.natCast_nonneg _, by rw [F.hH_eq]; exact_mod_cast hq'_lt⟩,
             ⟨Int.natCast_nonneg _, by rw [F.hseq_eq]; exact_mod_cast hrem'_lt⟩, trivial⟩
    · intro e he
      rcases e with ⟨eb, es, eh, er, ⟨⟩⟩
      simp only [bumpLast, Nat.cast_zero, add_zero, Spec.TensorLayout.of, Spec.TensorLayout.withBuffer,
        Spec.TensorLayout.withTolerance, Spec.HasShape.shape_dim,
        Spec.HasShape.shape_scalar, Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
      rcases he with ⟨heb, hes, heh, her⟩
      have heb' : eb.val = cid.z := by omega
      have hes' : es.val = t / 8 := by omega
      have heh' : eh.val = q' := by omega
      have her' : er.val = rem' := by omega
      refine ⟨paramInt L 56 .w64 + ((rem' : ℤ) + ((t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
        (q' : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 96 .w64)) * 4,
        .float .fp32, .w32, ?_, rfl, rfl, ?_, Or.inl rfl⟩
      · dsimp (config := { instances := true }) only [MemSpec.of, memSpec, Spec.TensorLayout.of,
          Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.Shape.getElem_eq_at,
          GetElem.getElem, Spec.Shape.at, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
        simp only [cast_eq, Option.map_some]
        rw [heb', hes', heh', her']
        exact eval_mLSE_partial_addr F.hint_56 F.hint_80 F.hint_88 F.hint_96 cid.z (t / 8) q' rem'
      · simp
  · -- Read 1 (site 104): mO_partial split 0
    intro cid t hg
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    set env := threadEnv L cid t
    have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
    refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    cases hit; dsimp only [LoopSummary.envAt] at hgd ⊢
    have hp68 : evalIntRV rv env M₀ (.var (.param 68 .w32)) = some (F.K : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_68, F.h68_eq]
    have hlt1 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) (.var (.param 68 .w32)) (.const 1)) =
        some (if F.K < 1 then 1 else 0) := by
      rw [evalIntRV_setp hp68 (evalIntRV_const _ _ _ 1), Option.some.injEq]
      have hK := F.hK_le
      simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ (F.K : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (1 : ℤ)) by decide, Cmp.eval,
        show ((F.K : ℤ) < 1) ↔ (F.K < 1) by omega, decide_eq_true_eq]
    have hgd1 := (holdsInRV_iff_evalIntRV (evalIntRV_pnot (evalIntRV_pbin_or hlt1 B.ht41))).mp hgd
    have ⟨hK1, hidx⟩ : 0 < F.K ∧ cid.x * 8 + t / 32 < F.S * 16 := by
      by_cases h1 : F.K < 1 <;> by_cases h2 : cid.x * 8 + t / 32 < F.S * 16 <;> simp [h1, h2] at hgd1 <;> omega
    have hS1 : 1 ≤ F.S := by omega
    have hSH := F.hSH_lt
    have hq_lt : (cid.x * 8 + t / 32) / F.S < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hrem_lt : (cid.x * 8 + t / 32) % F.S < F.S := Nat.mod_lt _ (by omega)
    have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
    have ht27 : evalIntRV rv env M₀ t27 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
      rw [t27]; exact evalIntRV_cvt_nn_w32_w64 (B.ht20_in hidx) (Int.natCast_nonneg _) (by omega)
    have ht28 : evalIntRV rv env M₀ t28 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
      rw [t28]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
    have hindices : ({ view := 3, indices := [.var (.sreg .ctaidZ), .const 0, t28, t27, t48] } : ViewElem).indicesAtRV rv env M₀ =
        some [(cid.z : ℤ), (0 : ℤ), (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ),
              (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ), (((t % 32) * 4 : ℕ) : ℤ)] := by
      simp [ViewElem.indicesAtRV, hcz_e, evalIntRV_const, ht28, ht27, B.ht48]
    have ht72_ev := eval_t72 B (by simp [env, threadEnv, F.hload_0]) (by simp [env, threadEnv, F.hload_24])
      (by simp [env, threadEnv, F.hload_40]) (by simp [env, threadEnv, F.hload_48]) hidx
    have hsh := evalIntRV_shl_w64 (b := .b) (c := 2) (k := 2) (by decide) rfl B.ht44
    have haddr : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t72 (.app2 (.shl ⟨.b, .w64⟩) t44 (.const 2))) =
        some ((paramInt L 0 .w64 +
          ((((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
           (((t % 32) * 4 : ℕ) : ℤ) +
           ((0 : ℕ) : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
           (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
           (cid.z : ℤ) * signedBits .w64 (paramInt L 48 .w64)) * 4) % 2 ^ 64) := by
      rw [evalIntRV_add_w64 (b := .s) ht72_ev hsh, Option.some.injEq]
      exact (Int.ModEq.add (Int.mod_modEq _ _) (mod64_mul Int.ModEq.rfl Int.ModEq.rfl)).trans
        (congrArg (· % 2 ^ 64) (by ring))
    exact mO_partial_read_lands F B hidx (sVal := 0) hK1 rfl hindices haddr layout hlay
  · -- Read 2 (site 113): mO_partial split 1
    intro cid t hg
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    set env := threadEnv L cid t
    have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
    refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    cases hit; dsimp only [LoopSummary.envAt] at hgd ⊢
    have hp68 : evalIntRV rv env M₀ (.var (.param 68 .w32)) = some (F.K : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_68, F.h68_eq]
    have hlt2 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) (.var (.param 68 .w32)) (.const 2)) =
        some (if F.K < 2 then 1 else 0) := by
      rw [evalIntRV_setp hp68 (evalIntRV_const _ _ _ 2), Option.some.injEq]
      have hK := F.hK_le
      simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ (F.K : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (2 : ℤ)) by decide, Cmp.eval,
        show ((F.K : ℤ) < 2) ↔ (F.K < 2) by omega, decide_eq_true_eq]
    have hgd1 := (holdsInRV_iff_evalIntRV (evalIntRV_pnot (evalIntRV_pbin_or hlt2 B.ht41))).mp hgd
    have ⟨hK2, hidx⟩ : 1 < F.K ∧ cid.x * 8 + t / 32 < F.S * 16 := by
      by_cases h1 : F.K < 2 <;> by_cases h2 : cid.x * 8 + t / 32 < F.S * 16 <;> simp [h1, h2] at hgd1 <;> omega
    have hS1 : 1 ≤ F.S := by omega
    have hSH := F.hSH_lt
    have hq_lt : (cid.x * 8 + t / 32) / F.S < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hrem_lt : (cid.x * 8 + t / 32) % F.S < F.S := Nat.mod_lt _ (by omega)
    have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
    have ht27 : evalIntRV rv env M₀ t27 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
      rw [t27]; exact evalIntRV_cvt_nn_w32_w64 (B.ht20_in hidx) (Int.natCast_nonneg _) (by omega)
    have ht28 : evalIntRV rv env M₀ t28 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
      rw [t28]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
    have hindices : ({ view := 3, indices := [.var (.sreg .ctaidZ), .const 1, t28, t27, t48] } : ViewElem).indicesAtRV rv env M₀ =
        some [(cid.z : ℤ), (1 : ℤ), (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ),
              (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ), (((t % 32) * 4 : ℕ) : ℤ)] := by
      simp [ViewElem.indicesAtRV, hcz_e, evalIntRV_const, ht28, ht27, B.ht48]
    have ht72_ev := eval_t72 B (by simp [env, threadEnv, F.hload_0]) (by simp [env, threadEnv, F.hload_24])
      (by simp [env, threadEnv, F.hload_40]) (by simp [env, threadEnv, F.hload_48]) hidx
    have hp32 : evalIntRV rv env M₀ (.var (.param 32 .w64)) = some (paramInt L 32 .w64) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_32]
    have hadd := evalIntRV_add_w64 (b := .s) hp32 B.ht44
    have hsh := evalIntRV_shl_w64 (b := .b) (c := 2) (k := 2) (by decide) rfl hadd
    have haddr : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t72
        (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 32 .w64)) t44) (.const 2))) =
        some ((paramInt L 0 .w64 +
          ((((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
           (((t % 32) * 4 : ℕ) : ℤ) +
           ((1 : ℕ) : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
           (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
           (cid.z : ℤ) * signedBits .w64 (paramInt L 48 .w64)) * 4) % 2 ^ 64) := by
      rw [evalIntRV_add_w64 (b := .s) ht72_ev hsh, Option.some.injEq]
      exact (Int.ModEq.add (Int.mod_modEq _ _)
        (mod64_mul (mod64_add (signedBits_w64_emod _).symm Int.ModEq.rfl) Int.ModEq.rfl)).trans
        (congrArg (· % 2 ^ 64) (by ring))
    exact mO_partial_read_lands F B hidx (sVal := 1) hK2 rfl hindices haddr layout hlay
  · -- Read 3 (site 123): mO_partial split 2
    intro cid t hg
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    set env := threadEnv L cid t
    have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
    refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    cases hit; dsimp only [LoopSummary.envAt] at hgd ⊢
    have hp68 : evalIntRV rv env M₀ (.var (.param 68 .w32)) = some (F.K : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_68, F.h68_eq]
    have hlt3 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) (.var (.param 68 .w32)) (.const 3)) =
        some (if F.K < 3 then 1 else 0) := by
      rw [evalIntRV_setp hp68 (evalIntRV_const _ _ _ 3), Option.some.injEq]
      have hK := F.hK_le
      simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((2147483648 : ℤ) ≤ (F.K : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (3 : ℤ)) by decide, Cmp.eval,
        show ((F.K : ℤ) < 3) ↔ (F.K < 3) by omega, decide_eq_true_eq]
    have hgd1 := (holdsInRV_iff_evalIntRV (evalIntRV_pnot (evalIntRV_pbin_or hlt3 B.ht41))).mp hgd
    have ⟨hK3, hidx⟩ : 2 < F.K ∧ cid.x * 8 + t / 32 < F.S * 16 := by
      by_cases h1 : F.K < 3 <;> by_cases h2 : cid.x * 8 + t / 32 < F.S * 16 <;> simp [h1, h2] at hgd1 <;> omega
    have hS1 : 1 ≤ F.S := by omega
    have hSH := F.hSH_lt
    have hq_lt : (cid.x * 8 + t / 32) / F.S < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hrem_lt : (cid.x * 8 + t / 32) % F.S < F.S := Nat.mod_lt _ (by omega)
    have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
    have ht27 : evalIntRV rv env M₀ t27 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
      rw [t27]; exact evalIntRV_cvt_nn_w32_w64 (B.ht20_in hidx) (Int.natCast_nonneg _) (by omega)
    have ht28 : evalIntRV rv env M₀ t28 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
      rw [t28]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
    have hindices : ({ view := 3, indices := [.var (.sreg .ctaidZ), .const 2, t28, t27, t48] } : ViewElem).indicesAtRV rv env M₀ =
        some [(cid.z : ℤ), (2 : ℤ), (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ),
              (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ), (((t % 32) * 4 : ℕ) : ℤ)] := by
      simp [ViewElem.indicesAtRV, hcz_e, evalIntRV_const, ht28, ht27, B.ht48]
    have ht72_ev := eval_t72 B (by simp [env, threadEnv, F.hload_0]) (by simp [env, threadEnv, F.hload_24])
      (by simp [env, threadEnv, F.hload_40]) (by simp [env, threadEnv, F.hload_48]) hidx
    have hp32 : evalIntRV rv env M₀ (.var (.param 32 .w64)) = some (paramInt L 32 .w64) := by
      simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_32]
    have hsh1 := evalIntRV_shl_w64 (b := .b) (c := 1) (k := 1) (by decide) rfl hp32
    have hadd := evalIntRV_add_w64 (b := .s) hsh1 B.ht44
    have hsh2 := evalIntRV_shl_w64 (b := .b) (c := 2) (k := 2) (by decide) rfl hadd
    have haddr : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t72
        (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.shl ⟨.b, .w64⟩) (.var (.param 32 .w64)) (.const 1)) t44) (.const 2))) =
        some ((paramInt L 0 .w64 +
          ((((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
           (((t % 32) * 4 : ℕ) : ℤ) +
           ((2 : ℕ) : ℤ) * signedBits .w64 (paramInt L 32 .w64) +
           (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
           (cid.z : ℤ) * signedBits .w64 (paramInt L 48 .w64)) * 4) % 2 ^ 64) := by
      rw [evalIntRV_add_w64 (b := .s) ht72_ev hsh2, Option.some.injEq]
      exact (Int.ModEq.add (Int.mod_modEq _ _)
        (mod64_mul (mod64_add (mod64_mul (signedBits_w64_emod _).symm Int.ModEq.rfl) Int.ModEq.rfl) Int.ModEq.rfl)).trans
        (congrArg (· % 2 ^ 64) (by ring))
    exact mO_partial_read_lands F B hidx (sVal := 2) hK3 rfl hindices haddr layout hlay
  · -- Read 4 (site 395, loop 374, entry t76): TripsCounted holds, guard is vacuous (iter + 3 > v73 when v73 < 3)
    intro cid t hg
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    have hv_rng := extract_t73_bounds hSafe F hcuts hg
    set v := rv.cuts 200 (ctaKeyOf cid) t
    set env0 := threadEnv L cid t
    have B0 := eval_base (rv := rv) (env := env0) hSafe F hg rfl rfl rfl rfl
    have C0 := eval_split_loop_ctrl B0 rfl hv_rng
    refine ⟨?_, ?_⟩
    · intro hent
      have h1 := (holdsInRV_iff_evalIntRV C0.2.2.2.1).mp hent
      have hv3 : v < 3 := by split_ifs at h1 <;> omega
      have hsm := C0.2.2.2.2.2.1 (by omega)
      exact hsm.2.2.2.1 (by omega)
    · intro iter hit env hgd layout hlay
      have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
      have C := eval_split_loop_ctrl B rfl hv_rng
      have ⟨hg1, hg2⟩ := holdsInRV_pbin_and_elim hgd
      have h1 := (holdsInRV_iff_evalIntRV C.2.2.2.1).mp hg1
      have hv3 : v < 3 := by split_ifs at h1 <;> omega
      have hsm0 := C0.2.2.2.2.2.1 (by omega)
      rcases hit with ⟨n, hn, hit_lt⟩
      rw [hsm0.2.2.1, Option.some.injEq] at hn; subst hn
      have hiter_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
        simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal]
      have ht77 : evalIntRV rv env M₀ t77 = some (iter : ℤ) := by
        rw [t77, evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w32⟩) hiter_e (evalIntRV_const _ _ _ 1) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ (iter : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (1 : ℤ)) by decide, mul_one]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hadd3 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t77 (.const 3)) = some ((iter : ℤ) + 3) := by
        rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) ht77 (evalIntRV_const _ _ _ 3) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ (iter : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (3 : ℤ)) by decide]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h73 : evalIntRV rv env M₀ t73 = some v := C.1
      have hgt : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.setp .gt ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t77 (.const 3)) t73)) = some 0 := by
        rw [evalIntRV_pnot (evalIntRV_setp hadd3 h73), Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ (iter : ℤ) + 3) by omega,
          show ¬((2147483648 : ℤ) ≤ v) by omega, Cmp.eval, show v < (iter : ℤ) + 3 by omega, decide_true]
        rfl
      have ⟨hg2a, _⟩ := holdsInRV_pbin_and_elim hg2
      have hcontra := (holdsInRV_iff_evalIntRV hgt).mp hg2a
      omega
  · -- Read 5 (site 238, loop 219, entry t86): mO_partial split (iter * 4 + 3)
    intro cid t hg
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    have hv_rng := extract_t73_bounds hSafe F hcuts hg
    set v := rv.cuts 200 (ctaKeyOf cid) t
    set env0 := threadEnv L cid t
    have B0 := eval_base (rv := rv) (env := env0) hSafe F hg rfl rfl rfl rfl
    have C0 := eval_split_loop_ctrl B0 rfl hv_rng
    refine ⟨?_, ?_⟩
    · intro hent
      have h1 := (holdsInRV_iff_evalIntRV C0.2.2.2.2.1).mp hent
      have hv_ge : 3 ≤ v ∧ v < 32 := by split_ifs at h1 <;> omega
      exact ((C0.2.2.2.2.2.1 hv_ge.2).2.2.2.2.2 hv_ge.1).2
    · intro iter hit env hgd layout hlay
      have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
      have C := eval_split_loop_ctrl B rfl hv_rng
      have ⟨hg1, hg2⟩ := holdsInRV_pbin_and_elim hgd
      have h1 := (holdsInRV_iff_evalIntRV C.2.2.2.2.1).mp hg1
      have hv_ge : 3 ≤ v ∧ v < 32 := by split_ifs at h1 <;> omega
      rcases hit with ⟨n, hn, hit_lt⟩
      rw [((C0.2.2.2.2.2.1 hv_ge.2).2.2.2.2.2 hv_ge.1).1, Option.some.injEq] at hn; subst hn
      have hiter_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
        simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal]
      have ht87 : evalIntRV rv env M₀ t87 = some ((iter * 4 : ℕ) : ℤ) := by
        rw [t87, evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w32⟩) hiter_e (evalIntRV_const _ _ _ 4) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ (iter : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (4 : ℤ)) by decide]
        rw [show (iter : ℤ) * 4 = ((iter * 4 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have ht88 : evalIntRV rv env M₀ t88 = some ((iter * 4 + 3 : ℕ) : ℤ) := by
        rw [t88, evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) ht87 (evalIntRV_const _ _ _ 3) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((iter * 4 : ℕ) : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (3 : ℤ)) by decide]
        rw [show ((iter * 4 : ℕ) : ℤ) + 3 = ((iter * 4 + 3 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h73 : evalIntRV rv env M₀ t73 = some v := C.1
      have hgt : evalIntRV rv env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) t88 t73) =
          some (if v < ((iter * 4 + 3 : ℕ) : ℤ) then 1 else 0) := by
        rw [evalIntRV_setp ht88 h73, Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((iter * 4 + 3 : ℕ) : ℤ)) by omega,
          show ¬((2147483648 : ℤ) ≤ v) by omega, Cmp.eval, decide_eq_true_eq]
      have hgd2 := (holdsInRV_iff_evalIntRV (evalIntRV_pnot (evalIntRV_pbin_or hgt B.ht41))).mp hg2
      have ⟨hle_v, hidx⟩ : ((iter * 4 + 3 : ℕ) : ℤ) ≤ v ∧ cid.x * 8 + t / 32 < F.S * 16 := by
        by_cases h1 : v < ((iter * 4 + 3 : ℕ) : ℤ) <;> by_cases h2 : cid.x * 8 + t / 32 < F.S * 16 <;> simp [h1, h2] at hgd2 <;> omega
      have hv_ltK : v < (F.K : ℤ) := by
        rcases hv_rng.2.2 with h | h
        · omega
        · exact h.2.2.2 hidx
      have hsVal : iter * 4 + 3 < F.K := by omega
      have ht89 : evalIntRV rv env M₀ t89 = some ((iter * 4 + 3 : ℕ) : ℤ) := by
        rw [t89]; exact evalIntRV_cvt_nn_w32_w64 ht88 (Int.natCast_nonneg _) (by omega)
      have hS1 : 1 ≤ F.S := by omega
      have hSH := F.hSH_lt
      have hq_lt : (cid.x * 8 + t / 32) / F.S < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hrem_lt : (cid.x * 8 + t / 32) % F.S < F.S := Nat.mod_lt _ (by omega)
      have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
        simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal, env0, threadEnv]
      have ht27 : evalIntRV rv env M₀ t27 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
        rw [t27]; exact evalIntRV_cvt_nn_w32_w64 (B.ht20_in hidx) (Int.natCast_nonneg _) (by omega)
      have ht28 : evalIntRV rv env M₀ t28 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
        rw [t28]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
      have hindices : ({ view := 3, indices := [.var (.sreg .ctaidZ), t89, t28, t27, t48] } : ViewElem).indicesAtRV rv env M₀ =
          some [(cid.z : ℤ), ((iter * 4 + 3 : ℕ) : ℤ), (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ),
                (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ), (((t % 32) * 4 : ℕ) : ℤ)] := by
        simp [ViewElem.indicesAtRV, hcz_e, ht89, ht28, ht27, B.ht48]
      have haddr := eval_mO_partial_split_addr B
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_0])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_24])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_32])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_40])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_48]) hidx ht89
      exact mO_partial_read_lands F B hidx hsVal rfl hindices haddr layout hlay
  · -- Read 6 (site 274, loop 219, entry t86): mO_partial split (iter * 4 + 4)
    intro cid t hg
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    have hv_rng := extract_t73_bounds hSafe F hcuts hg
    set v := rv.cuts 200 (ctaKeyOf cid) t
    set env0 := threadEnv L cid t
    have B0 := eval_base (rv := rv) (env := env0) hSafe F hg rfl rfl rfl rfl
    have C0 := eval_split_loop_ctrl B0 rfl hv_rng
    refine ⟨?_, ?_⟩
    · intro hent
      have h1 := (holdsInRV_iff_evalIntRV C0.2.2.2.2.1).mp hent
      have hv_ge : 3 ≤ v ∧ v < 32 := by split_ifs at h1 <;> omega
      exact ((C0.2.2.2.2.2.1 hv_ge.2).2.2.2.2.2 hv_ge.1).2
    · intro iter hit env hgd layout hlay
      have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
      have C := eval_split_loop_ctrl B rfl hv_rng
      have ⟨hg1, hg2⟩ := holdsInRV_pbin_and_elim hgd
      have h1 := (holdsInRV_iff_evalIntRV C.2.2.2.2.1).mp hg1
      have hv_ge : 3 ≤ v ∧ v < 32 := by split_ifs at h1 <;> omega
      rcases hit with ⟨n, hn, hit_lt⟩
      rw [((C0.2.2.2.2.2.1 hv_ge.2).2.2.2.2.2 hv_ge.1).1, Option.some.injEq] at hn; subst hn
      have hiter_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
        simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal]
      have ht87 : evalIntRV rv env M₀ t87 = some ((iter * 4 : ℕ) : ℤ) := by
        rw [t87, evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w32⟩) hiter_e (evalIntRV_const _ _ _ 4) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ (iter : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (4 : ℤ)) by decide]
        rw [show (iter : ℤ) * 4 = ((iter * 4 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have ht96 : evalIntRV rv env M₀ t96 = some ((iter * 4 + 4 : ℕ) : ℤ) := by
        rw [t96, evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) ht87 (evalIntRV_const _ _ _ 4) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((iter * 4 : ℕ) : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (4 : ℤ)) by decide]
        rw [show ((iter * 4 : ℕ) : ℤ) + 4 = ((iter * 4 + 4 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h73 : evalIntRV rv env M₀ t73 = some v := C.1
      have hgt : evalIntRV rv env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) t96 t73) =
          some (if v < ((iter * 4 + 4 : ℕ) : ℤ) then 1 else 0) := by
        rw [evalIntRV_setp ht96 h73, Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((iter * 4 + 4 : ℕ) : ℤ)) by omega,
          show ¬((2147483648 : ℤ) ≤ v) by omega, Cmp.eval, decide_eq_true_eq]
      have hgd2 := (holdsInRV_iff_evalIntRV (evalIntRV_pnot (evalIntRV_pbin_or hgt B.ht41))).mp hg2
      have ⟨hle_v, hidx⟩ : ((iter * 4 + 4 : ℕ) : ℤ) ≤ v ∧ cid.x * 8 + t / 32 < F.S * 16 := by
        by_cases h1 : v < ((iter * 4 + 4 : ℕ) : ℤ) <;> by_cases h2 : cid.x * 8 + t / 32 < F.S * 16 <;> simp [h1, h2] at hgd2 <;> omega
      have hv_ltK : v < (F.K : ℤ) := by
        rcases hv_rng.2.2 with h | h
        · omega
        · exact h.2.2.2 hidx
      have hsVal : iter * 4 + 4 < F.K := by omega
      have hcvt := evalIntRV_cvt_nn_w32_w64 (ds := true) (ss := true) ht96 (Int.natCast_nonneg _) (by omega)
      have ht84 : evalIntRV rv env M₀ t84 = some (iter : ℤ) := by
        rw [t84]; exact evalIntRV_cvt_nn_w32_w64 hiter_e (Int.natCast_nonneg _) (by omega)
      have ht97 : evalIntRV rv env M₀ t97 = some ((iter * 4 : ℕ) : ℤ) := by
        rw [t97, evalIntRV_mulLo_w64 (b := .s) ht84 (evalIntRV_const _ _ _ 4), Option.some.injEq]
        rw [show (iter : ℤ) * 4 = ((iter * 4 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      have hs_idx : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 4) t97) = some ((iter * 4 + 4 : ℕ) : ℤ) := by
        rw [evalIntRV_add_w64 (b := .s) (evalIntRV_const _ _ _ 4) ht97, Option.some.injEq]
        rw [show (4 : ℤ) + ((iter * 4 : ℕ) : ℤ) = ((iter * 4 + 4 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      have hS1 : 1 ≤ F.S := by omega
      have hSH := F.hSH_lt
      have hq_lt : (cid.x * 8 + t / 32) / F.S < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hrem_lt : (cid.x * 8 + t / 32) % F.S < F.S := Nat.mod_lt _ (by omega)
      have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
        simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal, env0, threadEnv]
      have ht27 : evalIntRV rv env M₀ t27 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
        rw [t27]; exact evalIntRV_cvt_nn_w32_w64 (B.ht20_in hidx) (Int.natCast_nonneg _) (by omega)
      have ht28 : evalIntRV rv env M₀ t28 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
        rw [t28]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
      have hindices : ({ view := 3, indices := [.var (.sreg .ctaidZ),
          .app2 (.ibin .add ⟨.s, .w64⟩) (.const 4) t97, t28, t27, t48] } : ViewElem).indicesAtRV rv env M₀ =
          some [(cid.z : ℤ), ((iter * 4 + 4 : ℕ) : ℤ), (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ),
                (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ), (((t % 32) * 4 : ℕ) : ℤ)] := by
        simp [ViewElem.indicesAtRV, hcz_e, hs_idx, ht28, ht27, B.ht48]
      have haddr := eval_mO_partial_split_addr B
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_0])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_24])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_32])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_40])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_48]) hidx hcvt
      exact mO_partial_read_lands F B hidx hsVal rfl hindices haddr layout hlay
  · -- Read 7 (site 310, loop 219, entry t86): mO_partial split (iter * 4 + 5)
    intro cid t hg
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    have hv_rng := extract_t73_bounds hSafe F hcuts hg
    set v := rv.cuts 200 (ctaKeyOf cid) t
    set env0 := threadEnv L cid t
    have B0 := eval_base (rv := rv) (env := env0) hSafe F hg rfl rfl rfl rfl
    have C0 := eval_split_loop_ctrl B0 rfl hv_rng
    refine ⟨?_, ?_⟩
    · intro hent
      have h1 := (holdsInRV_iff_evalIntRV C0.2.2.2.2.1).mp hent
      have hv_ge : 3 ≤ v ∧ v < 32 := by split_ifs at h1 <;> omega
      exact ((C0.2.2.2.2.2.1 hv_ge.2).2.2.2.2.2 hv_ge.1).2
    · intro iter hit env hgd layout hlay
      have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
      have C := eval_split_loop_ctrl B rfl hv_rng
      have ⟨hg1, hg2⟩ := holdsInRV_pbin_and_elim hgd
      have h1 := (holdsInRV_iff_evalIntRV C.2.2.2.2.1).mp hg1
      have hv_ge : 3 ≤ v ∧ v < 32 := by split_ifs at h1 <;> omega
      rcases hit with ⟨n, hn, hit_lt⟩
      rw [((C0.2.2.2.2.2.1 hv_ge.2).2.2.2.2.2 hv_ge.1).1, Option.some.injEq] at hn; subst hn
      have hiter_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
        simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal]
      have ht87 : evalIntRV rv env M₀ t87 = some ((iter * 4 : ℕ) : ℤ) := by
        rw [t87, evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w32⟩) hiter_e (evalIntRV_const _ _ _ 4) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ (iter : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (4 : ℤ)) by decide]
        rw [show (iter : ℤ) * 4 = ((iter * 4 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have ht98 : evalIntRV rv env M₀ t98 = some ((iter * 4 + 5 : ℕ) : ℤ) := by
        rw [t98, evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) ht87 (evalIntRV_const _ _ _ 5) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((iter * 4 : ℕ) : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (5 : ℤ)) by decide]
        rw [show ((iter * 4 : ℕ) : ℤ) + 5 = ((iter * 4 + 5 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h73 : evalIntRV rv env M₀ t73 = some v := C.1
      have hgt : evalIntRV rv env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) t98 t73) =
          some (if v < ((iter * 4 + 5 : ℕ) : ℤ) then 1 else 0) := by
        rw [evalIntRV_setp ht98 h73, Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((iter * 4 + 5 : ℕ) : ℤ)) by omega,
          show ¬((2147483648 : ℤ) ≤ v) by omega, Cmp.eval, decide_eq_true_eq]
      have hgd2 := (holdsInRV_iff_evalIntRV (evalIntRV_pnot (evalIntRV_pbin_or hgt B.ht41))).mp hg2
      have ⟨hle_v, hidx⟩ : ((iter * 4 + 5 : ℕ) : ℤ) ≤ v ∧ cid.x * 8 + t / 32 < F.S * 16 := by
        by_cases h1 : v < ((iter * 4 + 5 : ℕ) : ℤ) <;> by_cases h2 : cid.x * 8 + t / 32 < F.S * 16 <;> simp [h1, h2] at hgd2 <;> omega
      have hv_ltK : v < (F.K : ℤ) := by
        rcases hv_rng.2.2 with h | h
        · omega
        · exact h.2.2.2 hidx
      have hsVal : iter * 4 + 5 < F.K := by omega
      have hcvt := evalIntRV_cvt_nn_w32_w64 (ds := true) (ss := true) ht98 (Int.natCast_nonneg _) (by omega)
      have ht84 : evalIntRV rv env M₀ t84 = some (iter : ℤ) := by
        rw [t84]; exact evalIntRV_cvt_nn_w32_w64 hiter_e (Int.natCast_nonneg _) (by omega)
      have ht97 : evalIntRV rv env M₀ t97 = some ((iter * 4 : ℕ) : ℤ) := by
        rw [t97, evalIntRV_mulLo_w64 (b := .s) ht84 (evalIntRV_const _ _ _ 4), Option.some.injEq]
        rw [show (iter : ℤ) * 4 = ((iter * 4 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      have hs_idx : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 5) t97) = some ((iter * 4 + 5 : ℕ) : ℤ) := by
        rw [evalIntRV_add_w64 (b := .s) (evalIntRV_const _ _ _ 5) ht97, Option.some.injEq]
        rw [show (5 : ℤ) + ((iter * 4 : ℕ) : ℤ) = ((iter * 4 + 5 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      have hS1 : 1 ≤ F.S := by omega
      have hSH := F.hSH_lt
      have hq_lt : (cid.x * 8 + t / 32) / F.S < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hrem_lt : (cid.x * 8 + t / 32) % F.S < F.S := Nat.mod_lt _ (by omega)
      have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
        simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal, env0, threadEnv]
      have ht27 : evalIntRV rv env M₀ t27 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
        rw [t27]; exact evalIntRV_cvt_nn_w32_w64 (B.ht20_in hidx) (Int.natCast_nonneg _) (by omega)
      have ht28 : evalIntRV rv env M₀ t28 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
        rw [t28]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
      have hindices : ({ view := 3, indices := [.var (.sreg .ctaidZ),
          .app2 (.ibin .add ⟨.s, .w64⟩) (.const 5) t97, t28, t27, t48] } : ViewElem).indicesAtRV rv env M₀ =
          some [(cid.z : ℤ), ((iter * 4 + 5 : ℕ) : ℤ), (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ),
                (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ), (((t % 32) * 4 : ℕ) : ℤ)] := by
        simp [ViewElem.indicesAtRV, hcz_e, hs_idx, ht28, ht27, B.ht48]
      have haddr := eval_mO_partial_split_addr B
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_0])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_24])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_32])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_40])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_48]) hidx hcvt
      exact mO_partial_read_lands F B hidx hsVal rfl hindices haddr layout hlay
  · -- Read 8 (site 346, loop 219, entry t86): mO_partial split (iter * 4 + 6)
    intro cid t hg
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    have hv_rng := extract_t73_bounds hSafe F hcuts hg
    set v := rv.cuts 200 (ctaKeyOf cid) t
    set env0 := threadEnv L cid t
    have B0 := eval_base (rv := rv) (env := env0) hSafe F hg rfl rfl rfl rfl
    have C0 := eval_split_loop_ctrl B0 rfl hv_rng
    refine ⟨?_, ?_⟩
    · intro hent
      have h1 := (holdsInRV_iff_evalIntRV C0.2.2.2.2.1).mp hent
      have hv_ge : 3 ≤ v ∧ v < 32 := by split_ifs at h1 <;> omega
      exact ((C0.2.2.2.2.2.1 hv_ge.2).2.2.2.2.2 hv_ge.1).2
    · intro iter hit env hgd layout hlay
      have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
      have C := eval_split_loop_ctrl B rfl hv_rng
      have ⟨hg1, hg2⟩ := holdsInRV_pbin_and_elim hgd
      have h1 := (holdsInRV_iff_evalIntRV C.2.2.2.2.1).mp hg1
      have hv_ge : 3 ≤ v ∧ v < 32 := by split_ifs at h1 <;> omega
      rcases hit with ⟨n, hn, hit_lt⟩
      rw [((C0.2.2.2.2.2.1 hv_ge.2).2.2.2.2.2 hv_ge.1).1, Option.some.injEq] at hn; subst hn
      have hiter_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
        simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal]
      have ht87 : evalIntRV rv env M₀ t87 = some ((iter * 4 : ℕ) : ℤ) := by
        rw [t87, evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w32⟩) hiter_e (evalIntRV_const _ _ _ 4) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ (iter : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (4 : ℤ)) by decide]
        rw [show (iter : ℤ) * 4 = ((iter * 4 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have ht99 : evalIntRV rv env M₀ t99 = some ((iter * 4 + 6 : ℕ) : ℤ) := by
        rw [t99, evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) ht87 (evalIntRV_const _ _ _ 6) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((iter * 4 : ℕ) : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (6 : ℤ)) by decide]
        rw [show ((iter * 4 : ℕ) : ℤ) + 6 = ((iter * 4 + 6 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h73 : evalIntRV rv env M₀ t73 = some v := C.1
      have hgt : evalIntRV rv env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) t99 t73) =
          some (if v < ((iter * 4 + 6 : ℕ) : ℤ) then 1 else 0) := by
        rw [evalIntRV_setp ht99 h73, Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((iter * 4 + 6 : ℕ) : ℤ)) by omega,
          show ¬((2147483648 : ℤ) ≤ v) by omega, Cmp.eval, decide_eq_true_eq]
      have hgd2 := (holdsInRV_iff_evalIntRV (evalIntRV_pnot (evalIntRV_pbin_or hgt B.ht41))).mp hg2
      have ⟨hle_v, hidx⟩ : ((iter * 4 + 6 : ℕ) : ℤ) ≤ v ∧ cid.x * 8 + t / 32 < F.S * 16 := by
        by_cases h1 : v < ((iter * 4 + 6 : ℕ) : ℤ) <;> by_cases h2 : cid.x * 8 + t / 32 < F.S * 16 <;> simp [h1, h2] at hgd2 <;> omega
      have hv_ltK : v < (F.K : ℤ) := by
        rcases hv_rng.2.2 with h | h
        · omega
        · exact h.2.2.2 hidx
      have hsVal : iter * 4 + 6 < F.K := by omega
      have hcvt := evalIntRV_cvt_nn_w32_w64 (ds := true) (ss := true) ht99 (Int.natCast_nonneg _) (by omega)
      have ht84 : evalIntRV rv env M₀ t84 = some (iter : ℤ) := by
        rw [t84]; exact evalIntRV_cvt_nn_w32_w64 hiter_e (Int.natCast_nonneg _) (by omega)
      have ht97 : evalIntRV rv env M₀ t97 = some ((iter * 4 : ℕ) : ℤ) := by
        rw [t97, evalIntRV_mulLo_w64 (b := .s) ht84 (evalIntRV_const _ _ _ 4), Option.some.injEq]
        rw [show (iter : ℤ) * 4 = ((iter * 4 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      have hs_idx : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 6) t97) = some ((iter * 4 + 6 : ℕ) : ℤ) := by
        rw [evalIntRV_add_w64 (b := .s) (evalIntRV_const _ _ _ 6) ht97, Option.some.injEq]
        rw [show (6 : ℤ) + ((iter * 4 : ℕ) : ℤ) = ((iter * 4 + 6 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      have hS1 : 1 ≤ F.S := by omega
      have hSH := F.hSH_lt
      have hq_lt : (cid.x * 8 + t / 32) / F.S < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hrem_lt : (cid.x * 8 + t / 32) % F.S < F.S := Nat.mod_lt _ (by omega)
      have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
        simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal, env0, threadEnv]
      have ht27 : evalIntRV rv env M₀ t27 = some (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ) := by
        rw [t27]; exact evalIntRV_cvt_nn_w32_w64 (B.ht20_in hidx) (Int.natCast_nonneg _) (by omega)
      have ht28 : evalIntRV rv env M₀ t28 = some (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ) := by
        rw [t28]; exact evalIntRV_cvt_nn_w32_w64 (B.ht25_in hidx) (Int.natCast_nonneg _) (by omega)
      have hindices : ({ view := 3, indices := [.var (.sreg .ctaidZ),
          .app2 (.ibin .add ⟨.s, .w64⟩) (.const 6) t97, t28, t27, t48] } : ViewElem).indicesAtRV rv env M₀ =
          some [(cid.z : ℤ), ((iter * 4 + 6 : ℕ) : ℤ), (((cid.x * 8 + t / 32) % F.S : ℕ) : ℤ),
                (((cid.x * 8 + t / 32) / F.S : ℕ) : ℤ), (((t % 32) * 4 : ℕ) : ℤ)] := by
        simp [ViewElem.indicesAtRV, hcz_e, hs_idx, ht28, ht27, B.ht48]
      have haddr := eval_mO_partial_split_addr B
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_0])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_24])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_32])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_40])
        (by simp [env, LoopSummary.envAt, env0, threadEnv, F.hload_48]) hidx hcvt
      exact mO_partial_read_lands F B hidx hsVal rfl hindices haddr layout hlay
  · -- Read 9 (site 395, loop 374, entry t100): TripsCounted holds, guard is vacuous (t90 + iter + 3 > v73)
    intro cid t hg
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    have hv_rng := extract_t73_bounds hSafe F hcuts hg
    set v := rv.cuts 200 (ctaKeyOf cid) t
    set env0 := threadEnv L cid t
    have B0 := eval_base (rv := rv) (env := env0) hSafe F hg rfl rfl rfl rfl
    have C0 := eval_split_loop_ctrl B0 rfl hv_rng
    refine ⟨?_, ?_⟩
    · intro hent
      have h100 : evalIntRV rv env0 M₀ t100 =
          some (if 3 ≤ v ∧ v < 32 ∧ (v + 1) % 4 ≠ 0 then 1 else 0) := C0.2.2.2.2.2.2
      have h1 := (holdsInRV_iff_evalIntRV h100).mp hent
      have hv_ok : 3 ≤ v ∧ v < 32 ∧ (v + 1) % 4 ≠ 0 := by
        by_cases h : 3 ≤ v ∧ v < 32 ∧ (v + 1) % 4 ≠ 0
        · exact h
        · simp [h] at h1; omega
      exact (C0.2.2.2.2.2.1 hv_ok.2.1).2.2.2.1 hv_ok.2.2
    · intro iter hit env hgd layout hlay
      have B := eval_base (rv := rv) (env := env) hSafe F hg rfl rfl rfl rfl
      have C := eval_split_loop_ctrl B rfl hv_rng
      have ⟨hg1, hg2⟩ := holdsInRV_pbin_and_elim hgd
      have h100 : evalIntRV rv env M₀ t100 =
          some (if 3 ≤ v ∧ v < 32 ∧ (v + 1) % 4 ≠ 0 then 1 else 0) := C.2.2.2.2.2.2
      have h1 := (holdsInRV_iff_evalIntRV h100).mp hg1
      have hv_ok : 3 ≤ v ∧ v < 32 ∧ (v + 1) % 4 ≠ 0 := by
        by_cases h : 3 ≤ v ∧ v < 32 ∧ (v + 1) % 4 ≠ 0
        · exact h
        · simp [h] at h1; omega
      have hsm0 := C0.2.2.2.2.2.1 hv_ok.2.1
      have hsm := C.2.2.2.2.2.1 hv_ok.2.1
      rcases hit with ⟨n, hn, hit_lt⟩
      rw [hsm0.2.2.1, Option.some.injEq] at hn; subst hn
      have hiter_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
        simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal]
      have ht77 : evalIntRV rv env M₀ t77 = some (iter : ℤ) := by
        rw [t77, evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w32⟩) hiter_e (evalIntRV_const _ _ _ 1) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ (iter : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (1 : ℤ)) by decide, mul_one]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have ht90 : evalIntRV rv env M₀ t90 = some (((v + 1) / 4) * 4) := hsm.2.2.2.2.1
      have hadd1 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t90 t77) = some (((v + 1) / 4) * 4 + (iter : ℤ)) := by
        rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) ht90 ht77 rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((v + 1) / 4) * 4) by omega, show ¬((2147483648 : ℤ) ≤ (iter : ℤ)) by omega]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hadd2 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t90 t77) (.const 3)) =
          some (((v + 1) / 4) * 4 + (iter : ℤ) + 3) := by
        rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) hadd1 (evalIntRV_const _ _ _ 3) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((v + 1) / 4) * 4 + (iter : ℤ)) by omega,
          show ¬((2147483648 : ℤ) ≤ (3 : ℤ)) by decide]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h73 : evalIntRV rv env M₀ t73 = some v := C.1
      have hgt : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.setp .gt ⟨.s, .w32⟩)
          (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t90 t77) (.const 3)) t73)) = some 0 := by
        rw [evalIntRV_pnot (evalIntRV_setp hadd2 h73), Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((v + 1) / 4) * 4 + (iter : ℤ) + 3) by omega,
          show ¬((2147483648 : ℤ) ≤ v) by omega, Cmp.eval,
          show v < ((v + 1) / 4) * 4 + (iter : ℤ) + 3 by omega, decide_true]
        rfl
      have ⟨hg2a, _⟩ := holdsInRV_pbin_and_elim hg2
      have hcontra := (holdsInRV_iff_evalIntRV hgt).mp hg2a
      omega

/-! ## 7. No-Padding, Alignment, `elements_written_under`, & Top-Level `all_structural` -/

private theorem write_noPadding_under :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (rv : RunVal 𝕜),
      SafeRun L M₀ sz rv → summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter →
      HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s i rv hSafe hL _ _ hpre _ layout hlay o ho cid t iter hg hit hgd idx hidx
  have hland := (writes_land_inShape_under hSafe hL hpre w hw cid t hg).2 iter hit hgd layout hlay
  obtain ⟨o', ho', _, _, idx', hidx', _, _, hspan, _, hrun⟩ := hland
  rw [ho, Option.some.injEq] at ho'; subst ho'
  rw [hidx, Option.some.injEq] at hidx'; subst hidx'
  exact ⟨0, hspan, (hrun 0 hspan).1⟩

private theorem write_aligned_under :
    ∀ w₁ ∈ summary.writes, ∀ w₂ ∈ summary.writes, w₂.elem.view = w₁.elem.view →
      w₂.span = w₁.span ∧ w₂.bytes = w₁.bytes ∧
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
        (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (rv : RunVal 𝕜),
        SafeRun L M₀ sz rv → summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
        (memSpec (𝕜 := 𝕜)).Specialized L →
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
        summary.CutValSatisfiesRV L M₀ rv →
        ∀ (cid : Dim3) (t iter : Nat) (idx : List ℤ),
          InGrid L summary.ntid cid t →
          LoopSummary.InIterationRV rv w₁.loop (threadEnv L cid t) M₀ iter →
          HoldsInRV rv (LoopSummary.envAt w₁.loop (threadEnv L cid t) iter) M₀ w₁.guard →
          w₁.elem.indicesAtRV rv (LoopSummary.envAt w₁.loop (threadEnv L cid t) iter) M₀ = some idx →
          idx ≠ [] ∧ (w₁.span : ℤ) ∣ idx.getLastD 0 := by
  intro w₁ hw₁ w₂ hw₂ hvw
  dsimp only [summary] at hw₁ hw₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
  rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl
  all_goals try (exfalso; exact absurd hvw (by decide))
  · -- w₁ = Write 0 (view 1, span = 1)
    refine ⟨rfl, rfl, fun L M₀ sz s i rv hSafe hL _ _ hpre _ cid t iter idx hg hit hgd hidx => ?_⟩
    cases hit; dsimp only [LoopSummary.envAt] at hidx
    simp only [ViewElem.indicesAtRV, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at hidx
    cases h1 : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) <;> simp [h1] at hidx
    cases h2 : evalIntRV rv (threadEnv L cid t) M₀ t27 <;> simp [h2] at hidx
    cases h3 : evalIntRV rv (threadEnv L cid t) M₀ t28 <;> simp [h3] at hidx
    subst hidx; exact ⟨List.cons_ne_nil _ _, one_dvd _⟩
  · -- w₁ = Write 1, w₂ = Write 1 (view 0, span = 2)
    refine ⟨rfl, rfl, fun L M₀ sz s i rv hSafe hL _ _ hpre _ cid t iter idx hg hit hgd hidx => ?_⟩
    cases hit; dsimp only [LoopSummary.envAt] at hidx
    have hgz := extract_nctaid_z hpre
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    have B := eval_base (rv := rv) (env := threadEnv L cid t) hSafe F hg rfl rfl rfl rfl
    simp only [ViewElem.indicesAtRV, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, B.ht48] at hidx
    cases h1 : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) <;> simp [h1] at hidx
    cases h2 : evalIntRV rv (threadEnv L cid t) M₀ t28 <;> simp [h2] at hidx
    cases h3 : evalIntRV rv (threadEnv L cid t) M₀ t43 <;> simp [h3] at hidx
    subst hidx
    exact ⟨List.cons_ne_nil _ _, ⟨((t % 32) * 2 : ℕ), by simp only [List.getLastD, reduceCtorEq, ↓reduceDIte, List.getLast]; push_cast; ring⟩⟩
  · -- w₁ = Write 1, w₂ = Write 2 (view 0, span = 2)
    refine ⟨rfl, rfl, fun L M₀ sz s i rv hSafe hL _ _ hpre _ cid t iter idx hg hit hgd hidx => ?_⟩
    cases hit; dsimp only [LoopSummary.envAt] at hidx
    have hgz := extract_nctaid_z hpre
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    have B := eval_base (rv := rv) (env := threadEnv L cid t) hSafe F hg rfl rfl rfl rfl
    simp only [ViewElem.indicesAtRV, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, B.ht48] at hidx
    cases h1 : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) <;> simp [h1] at hidx
    cases h2 : evalIntRV rv (threadEnv L cid t) M₀ t28 <;> simp [h2] at hidx
    cases h3 : evalIntRV rv (threadEnv L cid t) M₀ t43 <;> simp [h3] at hidx
    subst hidx
    exact ⟨List.cons_ne_nil _ _, ⟨((t % 32) * 2 : ℕ), by simp only [List.getLastD, reduceCtorEq, ↓reduceDIte, List.getLast]; push_cast; ring⟩⟩
  · -- w₁ = Write 2, w₂ = Write 1 (view 0, span = 2)
    refine ⟨rfl, rfl, fun L M₀ sz s i rv hSafe hL _ _ hpre _ cid t iter idx hg hit hgd hidx => ?_⟩
    cases hit; dsimp only [LoopSummary.envAt] at hidx
    have hgz := extract_nctaid_z hpre
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    have B := eval_base (rv := rv) (env := threadEnv L cid t) hSafe F hg rfl rfl rfl rfl
    have hd2 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 2) t47) t44) =
        some (((t % 32) * 4 + 2 : ℕ) : ℤ) := by
      have h1 := evalIntRV_add_w64 (b := .s) (evalIntRV_const rv (threadEnv L cid t) M₀ 2) B.ht47
      rw [evalIntRV_add_w64 (b := .s) h1 B.ht44, Option.some.injEq]
      simp only [add_zero, show (2 : ℤ) % 2 ^ 64 = 2 by decide]
      rw [show (2 : ℤ) + (((t % 32) * 4 : ℕ) : ℤ) = (((t % 32) * 4 + 2 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    simp only [ViewElem.indicesAtRV, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, hd2] at hidx
    cases h1 : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) <;> simp [h1] at hidx
    cases h2 : evalIntRV rv (threadEnv L cid t) M₀ t28 <;> simp [h2] at hidx
    cases h3 : evalIntRV rv (threadEnv L cid t) M₀ t43 <;> simp [h3] at hidx
    subst hidx
    exact ⟨List.cons_ne_nil _ _, ⟨((t % 32) * 2 + 1 : ℕ), by simp only [List.getLastD, reduceCtorEq, ↓reduceDIte, List.getLast]; push_cast; ring⟩⟩
  · -- w₁ = Write 2, w₂ = Write 2 (view 0, span = 2)
    refine ⟨rfl, rfl, fun L M₀ sz s i rv hSafe hL _ _ hpre _ cid t iter idx hg hit hgd hidx => ?_⟩
    cases hit; dsimp only [LoopSummary.envAt] at hidx
    have hgz := extract_nctaid_z hpre
    have hBpos : 0 < sz.B := by have := hg.2.2.1; omega
    have F := extract_pre_facts hBpos hL hpre
    have B := eval_base (rv := rv) (env := threadEnv L cid t) hSafe F hg rfl rfl rfl rfl
    have hd2 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 2) t47) t44) =
        some (((t % 32) * 4 + 2 : ℕ) : ℤ) := by
      have h1 := evalIntRV_add_w64 (b := .s) (evalIntRV_const rv (threadEnv L cid t) M₀ 2) B.ht47
      rw [evalIntRV_add_w64 (b := .s) h1 B.ht44, Option.some.injEq]
      simp only [add_zero, show (2 : ℤ) % 2 ^ 64 = 2 by decide]
      rw [show (2 : ℤ) + (((t % 32) * 4 : ℕ) : ℤ) = (((t % 32) * 4 + 2 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    simp only [ViewElem.indicesAtRV, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, hd2] at hidx
    cases h1 : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) <;> simp [h1] at hidx
    cases h2 : evalIntRV rv (threadEnv L cid t) M₀ t28 <;> simp [h2] at hidx
    cases h3 : evalIntRV rv (threadEnv L cid t) M₀ t43 <;> simp [h3] at hidx
    subst hidx
    exact ⟨List.cons_ne_nil _ _, ⟨((t % 32) * 2 + 1 : ℕ), by simp only [List.getLastD, reduceCtorEq, ↓reduceDIte, List.getLast]; push_cast; ring⟩⟩

/-- Shared evaluation of the writer-thread bitfield formula (`t58` / `t61`) for `mO` writes 1 & 2. -/
private theorem eval_mO_writerThread {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {remD remR : SymTerm} {lane warp : ℕ} (hlane : lane < 32) (hwarp : warp < 8)
    (hremD : evalIntRV rv env M₀ remD = some ((lane * 8 : ℕ) : ℤ))
    (hremR : evalIntRV rv env M₀ remR = some ((warp * 2 : ℕ) : ℤ)) :
    let t57T : SymTerm := .app2 (.shl ⟨.u, .w64⟩)
      (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) remR (.const 1)) (.const 7)) (.const 5)
    let thrT : SymTerm := .app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩)
        (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
          (.app2 (.shl ⟨.u, .w64⟩)
            (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) remD (.const 3)) (.const 31))
            (.const 0)))
        t57T)
      (.const 0)
    evalIntRV rv env M₀ thrT = some ((warp * 32 + lane : ℕ) : ℤ) := by
  intro t57T thrT
  have hshR : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w64⟩) remR (.const 1)) = some (warp : ℤ) := by
    rw [evalIntRV_shr hremR (evalIntRV_const _ _ _ 1), Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, show min (1 : ℤ).toNat 64 = 1 from rfl, Int.reducePow]
    rw [show ((warp * 2 : ℕ) : ℤ) / 2 = (warp : ℤ) by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have handR : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) remR (.const 1)) (.const 7)) = some (warp : ℤ) := by
    rw [evalIntRV_ibin (op := .and) (t := ⟨.u, .w64⟩) hshR (evalIntRV_const _ _ _ 7) rfl, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
      Int.emod_eq_of_lt (Int.natCast_nonneg warp) (by omega : (warp : ℤ) < 18446744073709551616),
      show (7 : ℤ) % 18446744073709551616 = 7 by decide, Int.toNat_natCast, show (7 : ℤ).toNat = 7 from rfl,
      show warp &&& 7 = warp from by rw [show (7 : ℕ) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega]
  have ht57 : evalIntRV rv env M₀ t57T = some ((warp * 32 : ℕ) : ℤ) := by
    rw [evalIntRV_shl_w64 (b := .u) (c := 5) (k := 5) (by decide) rfl handR, Option.some.injEq]
    rw [show (warp : ℤ) * 2 ^ 5 = ((warp * 32 : ℕ) : ℤ) by push_cast; ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hshD : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w64⟩) remD (.const 3)) = some (lane : ℤ) := by
    rw [evalIntRV_shr hremD (evalIntRV_const _ _ _ 3), Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, show min (3 : ℤ).toNat 64 = 3 from rfl, Int.reducePow]
    rw [show ((lane * 8 : ℕ) : ℤ) / 8 = (lane : ℤ) by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have handD : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) remD (.const 3)) (.const 31)) = some (lane : ℤ) := by
    rw [evalIntRV_ibin (op := .and) (t := ⟨.u, .w64⟩) hshD (evalIntRV_const _ _ _ 31) rfl, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
      Int.emod_eq_of_lt (Int.natCast_nonneg lane) (by omega : (lane : ℤ) < 18446744073709551616),
      show (31 : ℤ) % 18446744073709551616 = 31 by decide, Int.toNat_natCast, show (31 : ℤ).toNat = 31 from rfl,
      show lane &&& 31 = lane from by rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega]
  have hshL : evalIntRV rv env M₀ (.app2 (.shl ⟨.u, .w64⟩)
      (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) remD (.const 3)) (.const 31)) (.const 0)) = some (lane : ℤ) := by
    rw [evalIntRV_shl_w64 (b := .u) (c := 0) (k := 0) (by decide) rfl handD, Option.some.injEq]
    simp only [pow_zero, mul_one]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hor1 : evalIntRV rv env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
      (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) remD (.const 3)) (.const 31)) (.const 0))) =
      some (lane : ℤ) := by
    rw [evalIntRV_ibin (op := .or) (t := ⟨.u, .w64⟩) (evalIntRV_const _ _ _ 0) hshL rfl, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
      show (0 : ℤ) % 18446744073709551616 = 0 by decide, Int.toNat_zero,
      Int.emod_eq_of_lt (Int.natCast_nonneg lane) (by omega : (lane : ℤ) < 18446744073709551616),
      Int.toNat_natCast, Nat.zero_or]
  have hor2 : evalIntRV rv env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) remD (.const 3)) (.const 31)) (.const 0)))
      t57T) = some ((warp * 32 + lane : ℕ) : ℤ) := by
    rw [evalIntRV_ibin (op := .or) (t := ⟨.u, .w64⟩) hor1 ht57 rfl, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
      Int.emod_eq_of_lt (Int.natCast_nonneg lane) (by omega : (lane : ℤ) < 18446744073709551616),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((warp * 32 : ℕ) : ℤ) < 18446744073709551616),
      Int.toNat_natCast, Nat.or_comm lane (warp * 32), or_mul32 hlane]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [evalIntRV_ibin (op := .or) (t := ⟨.u, .w64⟩) hor2 (evalIntRV_const _ _ _ 0) rfl, Option.some.injEq]
  simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((warp * 32 + lane : ℕ) : ℤ) < 18446744073709551616),
    show (0 : ℤ) % 18446744073709551616 = 0 by decide, Int.toNat_natCast, Int.toNat_zero, Nat.or_zero]

private theorem elements_written_under {k : Nat} (_hnat : summary.isAtomicAccumView k = false)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (hSafe : SafeRun L M₀ sz rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀)
    (layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    (view : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)))
    (hview : layout.outputs[k]? = some view)
    (idx : view.shape.Index) :
    ∃ w ∈ summary.writes, w.elem.view = k ∧ ∃ cid t iter,
      w.writerAtRV L M₀ rv idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
      LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
      HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
      runPos idx.toInts w.span < w.span ∧
      (w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀).map
        (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  dsimp only [MemSpec.of, memSpec, FlashAttentionForwardCombine_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have ⟨hB31, hspB, hspH, hspSeq, _, _, _⟩ := hSafe
  match k with
  | 0 =>
    -- Output 0: mO, shape [B, seqlen_q b, H, Dv]
    dsimp at hview; injection hview with hview_eq; subst hview_eq
    rcases idx with ⟨eb, er, eh, ed, ⟨⟩⟩
    have hBpos : 0 < sz.B := Nat.zero_lt_of_lt eb.isLt
    have F := extract_pre_facts hBpos hL hpre
    have hr_lt : er.val < F.S := by rw [← F.hseq_eq eb]; exact er.isLt
    have hS1 : 1 ≤ F.S := by omega
    have hh_lt : eh.val < 16 := by rw [← F.hH_eq]; exact eh.isLt
    have hd_lt : ed.val < 128 := by rw [← F.hDv_eq]; exact ed.isLt
    have hSH := F.hSH_lt
    set row : ℕ := eh.val * F.S + er.val
    have hrow_lt : row < F.S * 16 := by
      dsimp [row]; nlinarith
    set cx : ℕ := row / 8
    set warp : ℕ := row % 8
    set lane : ℕ := ed.val / 4
    set t : ℕ := warp * 32 + lane
    set cid : Dim3 := ⟨cx, 0, eb.val⟩
    have hwarp_lt : warp < 8 := Nat.mod_lt _ (by decide)
    have hlane_lt : lane < 32 := by dsimp [lane]; omega
    have ht_lt : t < 256 := by dsimp [t]; omega
    have hrow_eq : cx * 8 + t / 32 = row := by dsimp [cx, warp, t]; omega
    have hdiv_row : row / F.S = eh.val := by
      dsimp [row]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, zero_add]
    have hmod_row : row % F.S = er.val := by
      dsimp [row]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    have hg : InGrid L summary.ntid cid t := by
      refine ⟨?_, ?_, ?_, ht_lt⟩
      · dsimp [cid]; rw [F.hgx]; dsimp [cx]; omega
      · dsimp [cid]; rw [F.hgy]; decide
      · dsimp [cid]; rw [F.hgz]; exact eb.isLt
    have B := eval_base (rv := rv) (env := threadEnv L cid t) hSafe F hg rfl rfl rfl rfl
    -- Evaluate shared writer-inversion terms t49, t50, t51, t53, t54, t56 in wenv
    set idxs : List ℤ := [(eb.val : ℤ), (er.val : ℤ), (eh.val : ℤ), (ed.val : ℤ)]
    set wenv := atIndices (launchEnv L) idxs
    have ho0 : evalIntRV rv wenv M₀ (.var (.outIndex 0)) = some (eb.val : ℤ) := by
      simp [wenv, idxs, evalIntRV, evalRunVal, withRunVal, atIndices]
    have ho1 : evalIntRV rv wenv M₀ (.var (.outIndex 1)) = some (er.val : ℤ) := by
      simp [wenv, idxs, evalIntRV, evalRunVal, withRunVal, atIndices]
    have ho2 : evalIntRV rv wenv M₀ (.var (.outIndex 2)) = some (eh.val : ℤ) := by
      simp [wenv, idxs, evalIntRV, evalRunVal, withRunVal, atIndices]
    have ho3 : evalIntRV rv wenv M₀ (.var (.outIndex 3)) = some (ed.val : ℤ) := by
      simp [wenv, idxs, evalIntRV, evalRunVal, withRunVal, atIndices]
    have ht49 : evalIntRV rv wenv M₀ t49 = some (eb.val : ℤ) := by
      rw [t49]
      have hm : evalIntRV rv wenv M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 2)) = some ((eb.val * 2 : ℕ) : ℤ) := by
        rw [evalIntRV_mulLo_w64 (b := .s) ho0 (evalIntRV_const _ _ _ 2), Option.some.injEq]
        rw [show (eb.val : ℤ) * 2 = ((eb.val * 2 : ℕ) : ℤ) by push_cast; ring]
        have := eb.isLt; exact Int.emod_eq_of_lt (by omega) (by omega)
      have := eb.isLt
      simpa [show eb.val * 2 / 2 = eb.val by omega] using
        evalIntRV_udiv_w64 (c := 2) (d := 2) (by decide) rfl (by omega) hm
    have ht50 : evalIntRV rv wenv M₀ t50 =
        some (((((ed.val % 2 : ℕ) : ℤ) * (-2))) % 2 ^ 64) := by
      rw [t50]
      have hm : evalIntRV rv wenv M₀ (.app2 (.zbin .emod .int) (.var (.outIndex 3)) (.const 2)) = some ((ed.val % 2 : ℕ) : ℤ) := by
        rw [evalIntRV_zbin_emod ho3 (evalIntRV_const _ _ _ 2), Option.some.injEq]; omega
      exact evalIntRV_mulLo_w64 (b := .s) hm (evalIntRV_const _ _ _ (-2))
    have ht51 : evalIntRV rv wenv M₀ t51 = some ((ed.val * 2 : ℕ) : ℤ) := by
      rw [t51, evalIntRV_mulLo_w64 (b := .s) ho3 (evalIntRV_const _ _ _ 2), Option.some.injEq]
      rw [show (ed.val : ℤ) * 2 = ((ed.val * 2 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hseq_b : evalIntRV rv wenv M₀ (.app1 (.specElem "sz.seqlen_q" .nat) (.app2 .idxCons t49 (.const 0))) = some (F.S : ℤ) := by
      have hsp := hspSeq eb; rw [F.hseq_eq] at hsp
      have hidx_b : (SymTerm.app2 .idxCons t49 (.const 0)).indexInts (withRunVal rv wenv) = some [(eb.val : ℤ)] := by
        have := eb.isLt
        simp only [SymTerm.indexInts, t49, SymTerm.eval, wenv, idxs, withRunVal, atIndices,
          List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def,
          Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          reduceCtorEq, false_and, or_false, ↓reduceIte,
          show ¬((9223372036854775808 : ℤ) ≤ (eb.val : ℤ)) by omega,
          show ¬((9223372036854775808 : ℤ) ≤ (2 : ℤ)) by decide,
          show (2 : ℤ) ≠ 0 by decide,
          Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (eb.val : ℤ) * 2) (by omega : (eb.val : ℤ) * 2 < 18446744073709551616),
          show ((eb.val : ℤ) * 2).tdiv 2 = (eb.val : ℤ) by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega,
          Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (eb.val : ℤ)) (by omega : (eb.val : ℤ) < 18446744073709551616)]
      exact evalIntRV_specElem hidx_b hsp
    have ht53 : evalIntRV rv wenv M₀ t53 = some ((row * 2 : ℕ) : ℤ) := by
      rw [t53]
      have hm1 := evalIntRV_mulLo_w64 (b := .s) hseq_b ho2
      have hm2 := evalIntRV_mulLo_w64 (b := .s) hm1 (evalIntRV_const _ _ _ 2)
      have hm3 := evalIntRV_mulLo_w64 (b := .s) ho1 (evalIntRV_const _ _ _ 2)
      rw [evalIntRV_add_w64 (b := .s) hm2 hm3, Option.some.injEq]
      have hstep : Int.ModEq (2 ^ 64)
          ((F.S : ℤ) * (eh.val : ℤ) % 2 ^ 64 * 2 % 2 ^ 64 + (er.val : ℤ) * 2 % 2 ^ 64)
          ((F.S : ℤ) * (eh.val : ℤ) * 2 + (er.val : ℤ) * 2) :=
        Int.ModEq.add (mod64_mul (mod64_mul Int.ModEq.rfl Int.ModEq.rfl) Int.ModEq.rfl)
          (mod64_mul Int.ModEq.rfl Int.ModEq.rfl)
      rw [hstep.eq, show (F.S : ℤ) * (eh.val : ℤ) * 2 + (er.val : ℤ) * 2 = ((row * 2 : ℕ) : ℤ) by dsimp [row]; push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht54 : evalIntRV rv wenv M₀ t54 = some (cx : ℤ) := by
      rw [t54]
      simpa [show row * 2 / 16 = cx by dsimp [cx]; omega] using
        evalIntRV_udiv_w64 (c := 16) (d := 16) (by decide) rfl (by omega) ht53
    have ht56 : evalIntRV rv wenv M₀ t56 = some ((warp * 2 : ℕ) : ℤ) := by
      rw [t56]
      simpa [show row * 2 % 16 = warp * 2 by dsimp [warp]; omega] using
        evalIntRV_urem_w64 (c := 16) (d := 16) (by decide) rfl (by omega) ht53
    have hgd : HoldsInRV rv (threadEnv L cid t) M₀ t42 :=
      (holdsInRV_iff_evalIntRV B.ht42).mpr (by rw [hrow_eq]; simp [hrow_lt])
    have hcz_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) = some (eb.val : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, threadEnv, cid]
    have ht28 : evalIntRV rv (threadEnv L cid t) M₀ t28 = some (er.val : ℤ) := by
      have h25 := B.ht25_in (by rw [hrow_eq]; exact hrow_lt)
      rw [hrow_eq, hmod_row] at h25
      rw [t28]; exact evalIntRV_cvt_nn_w32_w64 h25 (Int.natCast_nonneg _) (by omega)
    have ht43 : evalIntRV rv (threadEnv L cid t) M₀ t43 = some (eh.val : ℤ) := by
      have h40 := B.ht40_in (by rw [hrow_eq]; exact hrow_lt)
      rw [hrow_eq, hdiv_row] at h40
      rw [t43]; exact evalIntRV_cvt_nn_w32_w64 h40 (Int.natCast_nonneg _) (by omega)
    have ht_mod32 : t % 32 = lane := by dsimp [t]; omega
    by_cases hmod4 : ed.val % 4 < 2
    · -- Write 1 (`summary.writes[1]`): `ed = lane * 4 + ed % 2`
      refine ⟨summary.writes[1]'(by decide), List.getElem_mem _, rfl, cid, t, 0, ?_, hg, rfl, hgd, ?_, ?_⟩
      · have ht52 : evalIntRV rv wenv M₀ t52 = some ((lane * 8 : ℕ) : ℤ) := by
          rw [t52, evalIntRV_add_w64 (b := .s) ht50 ht51, Option.some.injEq]
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
          have hlin : ((ed.val % 2 : ℕ) : ℤ) * (-2) + ((ed.val * 2 : ℕ) : ℤ) = ((lane * 8 : ℕ) : ℤ) := by
            dsimp [lane]; omega
          rw [hlin]; exact Int.emod_eq_of_lt (by omega) (by omega)
        have hcy_w : evalIntRV rv wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t52 (.const 256)) = some 0 := by
          simpa [show lane * 8 / 256 = 0 by omega] using
            evalIntRV_udiv_w64 (c := 256) (d := 256) (by decide) rfl (by omega) ht52
        have ht55 : evalIntRV rv wenv M₀ t55 = some ((lane * 8 : ℕ) : ℤ) := by
          rw [t55]
          simpa [show lane * 8 % 256 = lane * 8 by omega] using
            evalIntRV_urem_w64 (c := 256) (d := 256) (by decide) rfl (by omega) ht52
        have ht58 : evalIntRV rv wenv M₀ t58 = some ((warp * 32 + lane : ℕ) : ℤ) := by
          rw [t58, t57]; exact eval_mO_writerThread hlane_lt hwarp_lt ht55 ht56
        change (do
          let c (v : Var) : Option ℕ := match [(Var.sreg .ctaidZ, t49),
              (Var.sreg .ctaidY, .app2 (.ibin .div ⟨.u, .w64⟩) t52 (.const 256)),
              (Var.sreg .ctaidX, t54)].lookup v with
            | some x => (evalIntRV rv wenv M₀ x).map Int.toNat
            | none => some 0
          pure (⟨← c (.sreg .ctaidX), ← c (.sreg .ctaidY), ← c (.sreg .ctaidZ)⟩,
            (← evalIntRV rv wenv M₀ t58).toNat, 0)) = some (cid, t, 0)
        simp only [List.lookup,
          show ((Var.sreg .ctaidX == Var.sreg .ctaidZ) = false) from rfl,
          show ((Var.sreg .ctaidX == Var.sreg .ctaidY) = false) from rfl,
          show ((Var.sreg .ctaidX == Var.sreg .ctaidX) = true) from rfl,
          show ((Var.sreg .ctaidY == Var.sreg .ctaidZ) = false) from rfl,
          show ((Var.sreg .ctaidY == Var.sreg .ctaidY) = true) from rfl,
          show ((Var.sreg .ctaidZ == Var.sreg .ctaidZ) = true) from rfl,
          ht49, hcy_w, ht54, ht58, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Int.toNat_natCast, Int.toNat_zero, cid, t]
      · change runPos idxs 2 < 2
        simp only [runPos, idxs, List.getLastD]; omega
      · change (({ view := 0, indices := [.var (.sreg .ctaidZ), t28, t43, t48] } : ViewElem).indicesAtRV
          rv (threadEnv L cid t) M₀).map (bumpLast · (runPos idxs 2)) = some idxs
        have hgp : runPos idxs 2 = ed.val % 2 := by simp [runPos, idxs]; omega
        rw [hgp]
        simp only [ViewElem.indicesAtRV, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, hcz_e, ht28, ht43, B.ht48, ht_mod32, Option.map_some, bumpLast, idxs,
          Option.some.injEq, List.cons.injEq, true_and, and_true]
        dsimp [lane]; omega
    · -- Write 2 (`summary.writes[2]`): `ed = lane * 4 + 2 + ed % 2`
      refine ⟨summary.writes[2]'(by decide), List.getElem_mem _, rfl, cid, t, 0, ?_, hg, rfl, hgd, ?_, ?_⟩
      · have ht59 : evalIntRV rv wenv M₀ t59 = some ((lane * 8 : ℕ) : ℤ) := by
          rw [t59]
          have ha1 := evalIntRV_add_w64 (b := .s) (evalIntRV_const rv wenv M₀ (-4)) ht50
          rw [evalIntRV_add_w64 (b := .s) ha1 ht51, Option.some.injEq]
          have hstep : Int.ModEq (2 ^ 64)
              (((-4 : ℤ) + ((ed.val % 2 : ℕ) : ℤ) * (-2) % 2 ^ 64) % 2 ^ 64 + ((ed.val * 2 : ℕ) : ℤ))
              ((-4 : ℤ) + ((ed.val % 2 : ℕ) : ℤ) * (-2) + ((ed.val * 2 : ℕ) : ℤ)) :=
            Int.ModEq.add (mod64_add Int.ModEq.rfl (mod64_mul Int.ModEq.rfl Int.ModEq.rfl)) Int.ModEq.rfl
          rw [hstep.eq, show (-4 : ℤ) + ((ed.val % 2 : ℕ) : ℤ) * (-2) + ((ed.val * 2 : ℕ) : ℤ) = ((lane * 8 : ℕ) : ℤ) by dsimp [lane]; omega]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        have hcy_w : evalIntRV rv wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t59 (.const 256)) = some 0 := by
          simpa [show lane * 8 / 256 = 0 by omega] using
            evalIntRV_udiv_w64 (c := 256) (d := 256) (by decide) rfl (by omega) ht59
        have ht60 : evalIntRV rv wenv M₀ t60 = some ((lane * 8 : ℕ) : ℤ) := by
          rw [t60]
          simpa [show lane * 8 % 256 = lane * 8 by omega] using
            evalIntRV_urem_w64 (c := 256) (d := 256) (by decide) rfl (by omega) ht59
        have ht61 : evalIntRV rv wenv M₀ t61 = some ((warp * 32 + lane : ℕ) : ℤ) := by
          rw [t61, t57]; exact eval_mO_writerThread hlane_lt hwarp_lt ht60 ht56
        change (do
          let c (v : Var) : Option ℕ := match [(Var.sreg .ctaidZ, t49),
              (Var.sreg .ctaidY, .app2 (.ibin .div ⟨.u, .w64⟩) t59 (.const 256)),
              (Var.sreg .ctaidX, t54)].lookup v with
            | some x => (evalIntRV rv wenv M₀ x).map Int.toNat
            | none => some 0
          pure (⟨← c (.sreg .ctaidX), ← c (.sreg .ctaidY), ← c (.sreg .ctaidZ)⟩,
            (← evalIntRV rv wenv M₀ t61).toNat, 0)) = some (cid, t, 0)
        simp only [List.lookup,
          show ((Var.sreg .ctaidX == Var.sreg .ctaidZ) = false) from rfl,
          show ((Var.sreg .ctaidX == Var.sreg .ctaidY) = false) from rfl,
          show ((Var.sreg .ctaidX == Var.sreg .ctaidX) = true) from rfl,
          show ((Var.sreg .ctaidY == Var.sreg .ctaidZ) = false) from rfl,
          show ((Var.sreg .ctaidY == Var.sreg .ctaidY) = true) from rfl,
          show ((Var.sreg .ctaidZ == Var.sreg .ctaidZ) = true) from rfl,
          ht49, hcy_w, ht54, ht61, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Int.toNat_natCast, Int.toNat_zero, cid, t]
      · change runPos idxs 2 < 2
        simp only [runPos, idxs, List.getLastD]; omega
      · have hd2 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 2) t47) t44) = some ((lane * 4 + 2 : ℕ) : ℤ) := by
          have h1 := evalIntRV_add_w64 (b := .s) (evalIntRV_const rv (threadEnv L cid t) M₀ 2) B.ht47
          rw [evalIntRV_add_w64 (b := .s) h1 B.ht44, Option.some.injEq, ht_mod32]
          simp only [add_zero, show (2 : ℤ) % 2 ^ 64 = 2 by decide]
          rw [show (2 : ℤ) + ((lane * 4 : ℕ) : ℤ) = ((lane * 4 + 2 : ℕ) : ℤ) by push_cast; ring]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        change (({ view := 0, indices := [.var (.sreg .ctaidZ), t28, t43,
            .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 2) t47) t44] } : ViewElem).indicesAtRV
          rv (threadEnv L cid t) M₀).map (bumpLast · (runPos idxs 2)) = some idxs
        have hgp : runPos idxs 2 = ed.val % 2 := by simp [runPos, idxs]; omega
        rw [hgp]
        simp only [ViewElem.indicesAtRV, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, hcz_e, ht28, ht43, hd2, Option.map_some, bumpLast, idxs,
          Option.some.injEq, List.cons.injEq, true_and, and_true]
        dsimp [lane]; omega
  | 1 =>
    -- Output 1: mLSE, shape [B, H, seqlen_q b], Write 0
    dsimp at hview; injection hview with hview_eq; subst hview_eq
    rcases idx with ⟨eb, eh, er, ⟨⟩⟩
    have hBpos : 0 < sz.B := Nat.zero_lt_of_lt eb.isLt
    have F := extract_pre_facts hBpos hL hpre
    have hr_lt : er.val < F.S := by rw [← F.hseq_eq eb]; exact er.isLt
    have hS1 : 1 ≤ F.S := by omega
    have hh_lt : eh.val < 16 := by rw [← F.hH_eq]; exact eh.isLt
    have hSH := F.hSH_lt
    set row : ℕ := eh.val * F.S + er.val
    have hrow_lt : row < F.S * 16 := by dsimp [row]; nlinarith
    set cx : ℕ := row / 8
    set warp : ℕ := row % 8
    set t : ℕ := warp * 32
    set cid : Dim3 := ⟨cx, 0, eb.val⟩
    have hwarp_lt : warp < 8 := Nat.mod_lt _ (by decide)
    have ht_lt : t < 256 := by dsimp [t]; omega
    have hrow_eq : cx * 8 + t / 32 = row := by dsimp [cx, warp, t]; omega
    have hdiv_row : row / F.S = eh.val := by
      dsimp [row]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, zero_add]
    have hmod_row : row % F.S = er.val := by
      dsimp [row]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    have hg : InGrid L summary.ntid cid t := by
      refine ⟨?_, ?_, ?_, ht_lt⟩
      · dsimp [cid]; rw [F.hgx]; dsimp [cx]; omega
      · dsimp [cid]; rw [F.hgy]; decide
      · dsimp [cid]; rw [F.hgz]; exact eb.isLt
    have B := eval_base (rv := rv) (env := threadEnv L cid t) hSafe F hg rfl rfl rfl rfl
    set idxs : List ℤ := [(eb.val : ℤ), (eh.val : ℤ), (er.val : ℤ)]
    set wenv := atIndices (launchEnv L) idxs
    have ho0 : evalIntRV rv wenv M₀ (.var (.outIndex 0)) = some (eb.val : ℤ) := by
      simp [wenv, idxs, evalIntRV, evalRunVal, withRunVal, atIndices]
    have ho1 : evalIntRV rv wenv M₀ (.var (.outIndex 1)) = some (eh.val : ℤ) := by
      simp [wenv, idxs, evalIntRV, evalRunVal, withRunVal, atIndices]
    have ho2 : evalIntRV rv wenv M₀ (.var (.outIndex 2)) = some (er.val : ℤ) := by
      simp [wenv, idxs, evalIntRV, evalRunVal, withRunVal, atIndices]
    have ht29 : evalIntRV rv wenv M₀ t29 = some (eb.val : ℤ) := by
      rw [t29]
      have hm : evalIntRV rv wenv M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 4)) = some ((eb.val * 4 : ℕ) : ℤ) := by
        rw [evalIntRV_mulLo_w64 (b := .s) ho0 (evalIntRV_const _ _ _ 4), Option.some.injEq]
        rw [show (eb.val : ℤ) * 4 = ((eb.val * 4 : ℕ) : ℤ) by push_cast; ring]
        have := eb.isLt; exact Int.emod_eq_of_lt (by omega) (by omega)
      have := eb.isLt
      simpa [show eb.val * 4 / 4 = eb.val by omega] using
        evalIntRV_udiv_w64 (c := 4) (d := 4) (by decide) rfl (by omega) hm
    have ht30 : evalIntRV rv wenv M₀ t30 = some (F.S : ℤ) := by
      rw [t30]
      have hsp := hspSeq eb; rw [F.hseq_eq] at hsp
      have hidx_b : (SymTerm.app2 .idxCons t29 (.const 0)).indexInts (withRunVal rv wenv) = some [(eb.val : ℤ)] := by
        have := eb.isLt
        simp only [SymTerm.indexInts, t29, SymTerm.eval, wenv, idxs, withRunVal, atIndices,
          List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def,
          Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          reduceCtorEq, false_and, or_false, ↓reduceIte,
          show ¬((9223372036854775808 : ℤ) ≤ (eb.val : ℤ)) by omega,
          show ¬((9223372036854775808 : ℤ) ≤ (4 : ℤ)) by decide,
          show (4 : ℤ) ≠ 0 by decide,
          Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (eb.val : ℤ) * 4) (by omega : (eb.val : ℤ) * 4 < 18446744073709551616),
          show ((eb.val : ℤ) * 4).tdiv 4 = (eb.val : ℤ) by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega,
          Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (eb.val : ℤ)) (by omega : (eb.val : ℤ) < 18446744073709551616)]
      exact evalIntRV_specElem hidx_b hsp
    have ht31 : evalIntRV rv wenv M₀ t31 = some ((row * 4 : ℕ) : ℤ) := by
      rw [t31]
      have hm1 := evalIntRV_mulLo_w64 (b := .s) ho2 (evalIntRV_const _ _ _ 4)
      have hm2 := evalIntRV_mulLo_w64 (b := .s) ht30 ho1
      have hm3 := evalIntRV_mulLo_w64 (b := .s) hm2 (evalIntRV_const _ _ _ 4)
      rw [evalIntRV_add_w64 (b := .s) hm1 hm3, Option.some.injEq]
      have hstep : Int.ModEq (2 ^ 64)
          ((er.val : ℤ) * 4 % 2 ^ 64 + (F.S : ℤ) * (eh.val : ℤ) % 2 ^ 64 * 4 % 2 ^ 64)
          ((er.val : ℤ) * 4 + (F.S : ℤ) * (eh.val : ℤ) * 4) :=
        Int.ModEq.add (mod64_mul Int.ModEq.rfl Int.ModEq.rfl)
          (mod64_mul (mod64_mul Int.ModEq.rfl Int.ModEq.rfl) Int.ModEq.rfl)
      rw [hstep.eq, show (er.val : ℤ) * 4 + (F.S : ℤ) * (eh.val : ℤ) * 4 = ((row * 4 : ℕ) : ℤ) by dsimp [row]; push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht32 : evalIntRV rv wenv M₀ t32 = some (cx : ℤ) := by
      rw [t32]
      simpa [show row * 4 / 32 = cx by dsimp [cx]; omega] using
        evalIntRV_udiv_w64 (c := 32) (d := 32) (by decide) rfl (by omega) ht31
    have ht33 : evalIntRV rv wenv M₀ t33 = some ((warp * 4 : ℕ) : ℤ) := by
      rw [t33]
      simpa [show row * 4 % 32 = warp * 4 by dsimp [warp]; omega] using
        evalIntRV_urem_w64 (c := 32) (d := 32) (by decide) rfl (by omega) ht31
    have ht34 : evalIntRV rv wenv M₀ t34 = some ((cx * 8 : ℕ) : ℤ) := by
      rw [t34, evalIntRV_shl ht32 (evalIntRV_const _ _ _ 3), Option.some.injEq]
      simp only [Width.bits, show min (3 : ℤ).toNat 32 = 3 from rfl, Int.reducePow]
      rw [show (cx : ℤ) * 8 = ((cx * 8 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have ht38 : evalIntRV rv wenv M₀ t38 = some ((F.S * 16 : ℕ) : ℤ) := by
      have ht4' : evalIntRV rv wenv M₀ t4 = some (sz.B : ℤ) := by rw [t4]; exact evalIntRV_specElem rfl hspB
      have ht8' : evalIntRV rv wenv M₀ t8 = some 16 := by rw [t8]; rw [F.hH_eq] at hspH; exact evalIntRV_specElem rfl hspH
      have h35 : evalIntRV rv wenv M₀ t35 = some 1 := by
        rw [t35, evalIntRV_pbin_and (evalIntRV_zcmp (evalIntRV_const _ _ _ 0) ht29) (evalIntRV_zcmp ht29 ht4'), Option.some.injEq]
        simp [Cmp.eval, eb.isLt]
      have h36 : evalIntRV rv wenv M₀ t36 = some ((F.S * 16 : ℕ) : ℤ) := by
        rw [t36, evalIntRV_zbin_mul ht30 ht8', Option.some.injEq]; push_cast; ring
      rw [t38, evalIntRV_selp (vb := 0) h35 (fun _ => h36) (fun h => absurd rfl h)]; simp
    -- Evaluate the 8-branch `t39` selp chain cleanly via a single branch helper
    have hbr_ne : ∀ (j : ℕ) (c4 : ℤ), c4 = ((j * 4 : ℕ) : ℤ) → ∀ (rhs : SymTerm), j ≠ warp →
        evalIntRV rv wenv M₀ (.app2 (.pbin .and)
          (.app2 (.setp .eq ⟨.u, .w64⟩) t33 (.const c4)) rhs) = some 0 := by
      intro j c4 hc4 rhs hj; subst hc4
      have heq0 : evalIntRV rv wenv M₀ (.app2 (.setp .eq ⟨.u, .w64⟩) t33 (.const ((j * 4 : ℕ) : ℤ))) = some 0 := by
        rw [evalIntRV_setp ht33 (evalIntRV_const _ _ _ _), Option.some.injEq]
        simp only [reduceCtorEq, ↓reduceIte, Cmp.eval, Nat.cast_inj, show warp * 4 ≠ j * 4 by omega, decide_false]
      exact evalIntRV_pbin_and_left0 heq0
    have hbr_eq0 : warp = 0 → evalIntRV rv wenv M₀ (.app2 (.pbin .and)
        (.app2 (.setp .eq ⟨.u, .w64⟩) t33 (.const 0)) (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) t34 t38))) = some 1 := by
      intro hw0
      have h1 : evalIntRV rv wenv M₀ (.app2 (.setp .eq ⟨.u, .w64⟩) t33 (.const 0)) = some 1 := by
        rw [evalIntRV_setp ht33 (evalIntRV_const _ _ _ 0), Option.some.injEq]; simp [Cmp.eval, hw0]
      have h2 : evalIntRV rv wenv M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) t34 t38)) = some 1 := by
        rw [evalIntRV_pnot (evalIntRV_setp ht34 ht38), Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((cx * 8 : ℕ) : ℤ)) by omega,
          show ¬((2147483648 : ℤ) ≤ ((F.S * 16 : ℕ) : ℤ)) by omega, Cmp.eval,
          show ¬(((F.S * 16 : ℕ) : ℤ) ≤ ((cx * 8 : ℕ) : ℤ)) by omega, decide_false]; rfl
      rw [evalIntRV_pbin_and h1 h2]; rfl
    have hbr_eqk : ∀ (j : ℕ) (c4 cj : ℤ), c4 = ((j * 4 : ℕ) : ℤ) → cj = (j : ℤ) → j = warp → evalIntRV rv wenv M₀ (.app2 (.pbin .and)
        (.app2 (.setp .eq ⟨.u, .w64⟩) t33 (.const c4))
        (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t34 (.const cj)) t38))) = some 1 := by
      intro j c4 cj hc4 hcj hj; subst hc4; subst hcj
      have h1 : evalIntRV rv wenv M₀ (.app2 (.setp .eq ⟨.u, .w64⟩) t33 (.const ((j * 4 : ℕ) : ℤ))) = some 1 := by
        rw [evalIntRV_setp ht33 (evalIntRV_const _ _ _ _), Option.some.injEq]; simp [Cmp.eval, hj]
      have hadd : evalIntRV rv wenv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t34 (.const (j : ℤ))) = some ((row : ℕ) : ℤ) := by
        rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) ht34 (evalIntRV_const _ _ _ _) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ ((cx * 8 : ℕ) : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (j : ℤ)) by omega]
        rw [show ((cx * 8 : ℕ) : ℤ) + (j : ℤ) = (row : ℤ) by subst hj; dsimp [cx, warp]; omega]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : evalIntRV rv wenv M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩)
          (.app2 (.ibin .add ⟨.s, .w32⟩) t34 (.const (j : ℤ))) t38)) = some 1 := by
        rw [evalIntRV_pnot (evalIntRV_setp hadd ht38), Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((2147483648 : ℤ) ≤ (row : ℤ)) by omega,
          show ¬((2147483648 : ℤ) ≤ ((F.S * 16 : ℕ) : ℤ)) by omega, Cmp.eval,
          show ¬(((F.S * 16 : ℕ) : ℤ) ≤ (row : ℤ)) by omega, decide_false]; rfl
      rw [evalIntRV_pbin_and h1 h2]; rfl
    have ht39 : evalIntRV rv wenv M₀ t39 = some (t : ℤ) := by
      rw [t39]
      have hcases : warp = 0 ∨ warp = 1 ∨ warp = 2 ∨ warp = 3 ∨ warp = 4 ∨ warp = 5 ∨ warp = 6 ∨ warp = 7 := by omega
      rcases hcases with hw | hw | hw | hw | hw | hw | hw | hw
      · rw [evalIntRV_selp (vb := 0) (hbr_eq0 hw) (fun _ => evalIntRV_const _ _ _ 0) (fun h => absurd rfl h)]
        simp [t, hw]
      · rw [evalIntRV_selp (va := 0) (hbr_ne 0 0 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (vb := 0) (hbr_eqk 1 4 1 rfl rfl hw.symm) (fun _ => evalIntRV_const _ _ _ 32) (fun h => absurd rfl h))]
        simp [t, hw]
      · rw [evalIntRV_selp (va := 0) (hbr_ne 0 0 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 1 4 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (vb := 0) (hbr_eqk 2 8 2 rfl rfl hw.symm) (fun _ => evalIntRV_const _ _ _ 64) (fun h => absurd rfl h)))]
        simp [t, hw]
      · rw [evalIntRV_selp (va := 0) (hbr_ne 0 0 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 1 4 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 2 8 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (vb := 0) (hbr_eqk 3 12 3 rfl rfl hw.symm) (fun _ => evalIntRV_const _ _ _ 96) (fun h => absurd rfl h))))]
        simp [t, hw]
      · rw [evalIntRV_selp (va := 0) (hbr_ne 0 0 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 1 4 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 2 8 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 3 12 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (vb := 0) (hbr_eqk 4 16 4 rfl rfl hw.symm) (fun _ => evalIntRV_const _ _ _ 128) (fun h => absurd rfl h)))))]
        simp [t, hw]
      · rw [evalIntRV_selp (va := 0) (hbr_ne 0 0 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 1 4 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 2 8 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 3 12 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 4 16 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (vb := 0) (hbr_eqk 5 20 5 rfl rfl hw.symm) (fun _ => evalIntRV_const _ _ _ 160) (fun h => absurd rfl h))))))]
        simp [t, hw]
      · rw [evalIntRV_selp (va := 0) (hbr_ne 0 0 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 1 4 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 2 8 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 3 12 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 4 16 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 5 20 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (vb := 0) (hbr_eqk 6 24 6 rfl rfl hw.symm) (fun _ => evalIntRV_const _ _ _ 192) (fun h => absurd rfl h)))))))]
        simp [t, hw]
      · rw [evalIntRV_selp (va := 0) (hbr_ne 0 0 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 1 4 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 2 8 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 3 12 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 4 16 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 5 20 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (va := 0) (hbr_ne 6 24 rfl _ (by omega)) (fun h => by omega) (fun _ =>
          evalIntRV_selp (vb := 0) (hbr_eqk 7 28 7 rfl rfl hw.symm) (fun _ => evalIntRV_const _ _ _ 224) (fun h => absurd rfl h))))))))]
        simp [t, hw]
    -- Guard of Write 0 holds at (cid, t)
    have hgd : HoldsInRV rv (threadEnv L cid t) M₀ (summary.writes[0]'(by decide)).guard := by
      dsimp only [summary, List.getElem_cons_zero]
      have hcy_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidY)) = some 0 := by
        simp [evalIntRV, evalRunVal, withRunVal, threadEnv, cid]
      have ht0_0 : evalIntRV rv (threadEnv L cid t) M₀ t0 = some 0 := by
        simpa [show t % 32 = 0 by dsimp [t]; omega] using B.ht0
      have hor0 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t0 (.var (.sreg .ctaidY))) = some 0 := by
        rw [evalIntRV_ibin (op := .or) (t := ⟨.b, .w32⟩) ht0_0 hcy_e rfl]; rfl
      have hne0 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) (.app2 (.ibin .or ⟨.b, .w32⟩) t0 (.var (.sreg .ctaidY))) (.const 0)) = some 0 := by
        rw [evalIntRV_setp hor0 (evalIntRV_const _ _ _ 0)]; simp [Cmp.eval]
      have hge0 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t3 t12) = some 0 := by
        rw [evalIntRV_setp B.ht3 B.ht12, Option.some.injEq]
        simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow, cid, hrow_eq,
          show ¬((2147483648 : ℤ) ≤ (row : ℤ)) by omega,
          show ¬((2147483648 : ℤ) ≤ ((F.S * 16 : ℕ) : ℤ)) by omega, Cmp.eval,
          show ¬(((F.S * 16 : ℕ) : ℤ) ≤ (row : ℤ)) by omega, decide_false]; rfl
      exact (holdsInRV_iff_evalIntRV (evalIntRV_pnot (evalIntRV_pbin_or hne0 hge0))).mpr rfl
    have hcz_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) = some (eb.val : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, threadEnv, cid]
    have ht27 : evalIntRV rv (threadEnv L cid t) M₀ t27 = some (eh.val : ℤ) := by
      have h20 := B.ht20_in (by rw [hrow_eq]; exact hrow_lt)
      rw [hrow_eq, hdiv_row] at h20
      rw [t27]; exact evalIntRV_cvt_nn_w32_w64 h20 (Int.natCast_nonneg _) (by omega)
    have ht28 : evalIntRV rv (threadEnv L cid t) M₀ t28 = some (er.val : ℤ) := by
      have h25 := B.ht25_in (by rw [hrow_eq]; exact hrow_lt)
      rw [hrow_eq, hmod_row] at h25
      rw [t28]; exact evalIntRV_cvt_nn_w32_w64 h25 (Int.natCast_nonneg _) (by omega)
    refine ⟨summary.writes[0]'(by decide), List.getElem_mem _, rfl, cid, t, 0, ?_, hg, rfl, hgd, ?_, ?_⟩
    · change (do
        let c (v : Var) : Option ℕ := match [(Var.sreg .ctaidZ, t29), (Var.sreg .ctaidX, t32)].lookup v with
          | some x => (evalIntRV rv wenv M₀ x).map Int.toNat
          | none => some 0
        pure (⟨← c (.sreg .ctaidX), ← c (.sreg .ctaidY), ← c (.sreg .ctaidZ)⟩,
          (← evalIntRV rv wenv M₀ t39).toNat, 0)) = some (cid, t, 0)
      simp only [List.lookup,
        show ((Var.sreg .ctaidX == Var.sreg .ctaidZ) = false) from rfl,
        show ((Var.sreg .ctaidX == Var.sreg .ctaidX) = true) from rfl,
        show ((Var.sreg .ctaidY == Var.sreg .ctaidZ) = false) from rfl,
        show ((Var.sreg .ctaidY == Var.sreg .ctaidX) = false) from rfl,
        show ((Var.sreg .ctaidZ == Var.sreg .ctaidZ) = true) from rfl,
        ht29, ht32, ht39, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.toNat_natCast, cid]
    · change runPos idxs 1 < 1
      simp only [runPos, idxs, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
      omega
    · change (({ view := 1, indices := [.var (.sreg .ctaidZ), t27, t28] } : ViewElem).indicesAtRV
        rv (threadEnv L cid t) M₀).map (bumpLast · (runPos idxs 1)) = some idxs
      simp only [ViewElem.indicesAtRV, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, hcz_e, ht27, ht28, Option.map_some, bumpLast, runPos, idxs,
        List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some,
        Option.some.injEq, List.cons.injEq, true_and, and_true]
      omega
  | k + 2 =>
    dsimp at hview
    cases hview

theorem all_structural :
    summary.RunValAllStructuralUnder (memSpec (𝕜 := 𝕜)) (SafeRun (𝕜 := 𝕜)) where
  view_forms := view_forms
  output_places := summary.outputPlacesRV_of_noPadding (memSpec (𝕜 := 𝕜)) write_noPadding_under
  cuts_hold := fun _ _ _ _ _ _ hSafe hL _ _ hpre _ => cuts_hold_under hSafe hL hpre
  writes_land := fun _ _ _ _ _ _ hSafe hL _ _ hpre _ => writes_land_under hSafe hL hpre
  read_events_land := fun _ _ _ _ _ _ hSafe hL _ _ hpre hcuts => read_events_land_under hSafe hL hpre hcuts
  one_writer := summary.oneWriterRV_of_aligned_noPadding (memSpec (𝕜 := 𝕜))
    (fun _ => ⟨_, rfl⟩) write_noPadding_under write_aligned_under
  elements_written := fun _ hnat _ _ _ _ _ _ hSafe hL _ _ hpre _ layout hlay view hview idx =>
    elements_written_under hnat hSafe hL hpre layout hlay view hview idx

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms all_structural

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_co.sm100_7d5b8641a8.Structural
