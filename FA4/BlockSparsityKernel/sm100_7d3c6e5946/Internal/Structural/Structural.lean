import FA4.BlockSparsityKernel.sm100_7d3c6e5946.Internal.Structural.Summary
import Reconstruct.SummaryTactic
import Reconstruct.TermEquiv

/-!
# Release-Clean `ProofCore` Structural Certificate & Partial-State Analysis: FA-4 `BlockSparsityKernel` (sm100)

Proves (strictly inside `ProofCore`, zero `Check`, zero `ErrorBound`, zero SMT, zero `sorryAx`,
zero `native_decide`):
1. Unconditional `launch_fits_of_cuda`, `view_forms`, `read_events_land`, `elements_written_0`
   (`mask_block_cnt`), `elements_written_1` (`full_block_cnt`), and `elements_written_nonstate`.
2. Under the runtime oracle contract `SafeRun` for the carried loop counters (`%r160`, `%r161` at
   `$L__BB0_2`, site 63), across **all** `sz.Lk < 2^31` (both normal `sz.Lk + 127 < 2^31` and
   signed-32-bit-overflow `2^31 - 127 ≤ sz.Lk < 2^31`):
   - `cuts_hold` (`CutLineHoldsAtRV` for all 3 cut lines: `:249`, `:329`, `:331`),
   - `writes_land` (`WriteEventLandsRV` for all 4 writes, zero padding),
   - `output_places` (`OutputPlaces` via `outputPlacesRV_of_noPadding`),
   - `one_writer` (`OneWriterWithRV` via `oneWriterRV_of_aligned_noPadding`).
3. Under `SafeRunExact` (exact `blockKinds` rank/count tracking under the race-free domain
   `SafeFromIssue3195 : sz.Lk ≤ 128` — or any race-free `sz.Lk + 127 < 2^31`):
   - `elements_written_state_views_partial`: every active entry `r < kindCount` of partial-write
     state views `stateViews.outputs = [2, 3]` (`mask_block_idx`, `full_block_idx`) has an in-grid
     writer witness landing on it.
4. **Formal Partial-State Witness Theorems** (`mini_causal_view2_empty_at_Lk1`,
   `mini_causal_view3_empty_at_Lk2`): proves formally that `BlockSparsityKernel_spec`'s
   `stateViews.outputs = [2, 3]` are genuinely partial-write state views (`kindCount blocks.1 = 0`
   at `Lk = 1`; `kindCount blocks.2 = 0` at `Lk = 2`), so unwritten entries `r ≥ kindCount` are
   intentionally preserved (`old[b, h, qb, r]`).
5. Bundled structural certificate `all_structural` (`RunValPartialStructuralUnder`).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0
open CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity
open CuTe.flash_attention_4.tests.cute.mask_mod_definitions

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Launch Contract, View Forms & Runtime Contracts -/

/-- Exact tight safe domain avoiding FlashAttention Issue #3195 (`BlockSparsityKernel` missing
second `bar.sync` at the end of `$L__BB0_2`): when `sz.Lk ≤ 128`, at most one key-block iteration
executes, eliminating cross-iteration shared-memory races and guaranteeing `sz.Lk + 127 < 2^31`. -/
def SafeFromIssue3195 (_L : Launch 𝕜) (_M₀ : Mem 𝕜) (sz : Sizes) : Prop :=
  sz.Lk ≤ 128

/-- Runtime oracle contract for the carried loop counters (`%r160 = num_mask_blocks`,
`%r161 = num_full_blocks` at `$L__BB0_2`, site 63): at every iteration `iter ≤ cdiv(sz.Lk, 128)`,
each counter is nonnegative and their sum does not exceed `iter` (`:249` loop invariant). -/
def SafeRun (L : Launch 𝕜) (_M₀ : Mem 𝕜) (sz : Sizes) (rv : RunVal 𝕜) : Prop :=
  ∀ (cid : Dim3) (t iter : ℕ), InGrid L summary.ntid cid t →
    iter ≤ Tensor.cdiv sz.Lk 128 →
    ∃ c0 c1 : ℕ, c0 + c1 ≤ iter ∧
      rv.carried 63 3 160 t iter = some (.int (c0 : ℤ)) ∧
      rv.carried 63 3 161 t iter = some (.int (c1 : ℤ))

/-- Exact `blockKinds` counter tracking contract for partial-write state views `2` (`mask_block_idx`)
and `3` (`full_block_idx`) under `SafeFromIssue3195` (`sz.Lk ≤ 128`, where the shared-memory
reduction is DRF and `sz.Lk + 127 < 2^31`). -/
def SafeRunExact (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (rv : RunVal 𝕜) : Prop :=
  SafeFromIssue3195 L M₀ sz ∧
  SafeRun L M₀ sz rv ∧
  ∀ (b : Fin sz.B) (h : Fin sz.H) (qb : Fin (Tensor.cdiv sz.Lq 128))
    (kb : Fin (Tensor.cdiv sz.Lk 128)),
    let blocks := blockKinds sz.Lq sz.Lk 128 128 (mini_causal (B := sz.B) (H := sz.H))
    rv.carried 63 3 160 0 kb.val = some (.int (kindRank blocks.1 b h qb kb : ℤ)) ∧
    rv.carried 63 3 161 0 kb.val = some (.int (kindRank blocks.2 b h qb kb : ℤ))

theorem launch_fits_of_cuda {L : Launch 𝕜} (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  refine summary.launchFits_of_cuda (S := memSpec (𝕜 := 𝕜)) rfl ?_ hL
  intro p hp
  have hp' : p ∈ [(180, Width.w32), (176, Width.w32), (128, Width.w64), (168, Width.w64),
      (152, Width.w64), (160, Width.w64), (40, Width.w64), (80, Width.w64),
      (64, Width.w64), (72, Width.w64), (0, Width.w64), (24, Width.w64),
      (32, Width.w64), (88, Width.w64), (112, Width.w64), (120, Width.w64)] := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"seqlen_k", _, 0, .int .w32 true, params[5], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"seqlen_q", _, 0, .int .w32 true, params[4], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.full_block_idx", _, 0, .pointer (.int .w32 true), params[3], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.full_block_idx.stride[2]", _, 40, .int .w64 true, params[3], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.full_block_idx.stride[0]", _, 24, .int .w64 true, params[3], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.full_block_idx.stride[1]", _, 32, .int .w64 true, params[3], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.mask_block_idx", _, 0, .pointer (.int .w32 true), params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.mask_block_idx.stride[2]", _, 40, .int .w64 true, params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.mask_block_idx.stride[0]", _, 24, .int .w64 true, params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.mask_block_idx.stride[1]", _, 32, .int .w64 true, params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.mask_block_cnt", _, 0, .pointer (.int .w32 true), params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.mask_block_cnt.stride[0]", _, 24, .int .w64 true, params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.mask_block_cnt.stride[1]", _, 32, .int .w64 true, params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.full_block_cnt", _, 0, .pointer (.int .w32 true), params[2], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.full_block_cnt.stride[0]", _, 24, .int .w64 true, params[2], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"blocksparse_tensors.full_block_cnt.stride[1]", _, 32, .int .w64 true, params[2], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, BlockSparsityKernel_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

/-! ## 2. Precondition Extraction & Layout Address Evaluators -/

private structure PreFacts (L : Launch 𝕜) (sz : Sizes) where
  hntid     : L.ntid = some ⟨128, 1, 1⟩
  htileM    : sz.tileM = 128
  htileN    : sz.tileN = 128
  hload0    : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hint0     : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  h0_b      : 0 ≤ paramInt L 0 .w64 ∧ paramInt L 0 .w64 < 2 ^ 64
  hload24   : MemRead.load L.param 24 .w64 = some (.int (paramInt L 24 .w64))
  hint24    : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64)
  h24_b     : 0 ≤ paramInt L 24 .w64 ∧ paramInt L 24 .w64 < 2 ^ 64
  hload32   : MemRead.load L.param 32 .w64 = some (.int (paramInt L 32 .w64))
  hint32    : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64)
  h32_b     : 0 ≤ paramInt L 32 .w64 ∧ paramInt L 32 .w64 < 2 ^ 64
  hload40   : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hint40    : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  h40_b     : 0 ≤ paramInt L 40 .w64 ∧ paramInt L 40 .w64 < 2 ^ 64
  hload64   : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hint64    : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  h64_b     : 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ 64
  hload72   : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hint72    : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  h72_b     : 0 ≤ paramInt L 72 .w64 ∧ paramInt L 72 .w64 < 2 ^ 64
  hload80   : MemRead.load L.param 80 .w64 = some (.int (paramInt L 80 .w64))
  hint80    : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64)
  h80_b     : 0 ≤ paramInt L 80 .w64 ∧ paramInt L 80 .w64 < 2 ^ 64
  hload88   : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hint88    : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  h88_b     : 0 ≤ paramInt L 88 .w64 ∧ paramInt L 88 .w64 < 2 ^ 64
  hload112  : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hint112   : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  h112_b    : 0 ≤ paramInt L 112 .w64 ∧ paramInt L 112 .w64 < 2 ^ 64
  hload120  : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hint120   : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  h120_b    : 0 ≤ paramInt L 120 .w64 ∧ paramInt L 120 .w64 < 2 ^ 64
  hload128  : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint128   : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  h128_b    : 0 ≤ paramInt L 128 .w64 ∧ paramInt L 128 .w64 < 2 ^ 64
  hload152  : MemRead.load L.param 152 .w64 = some (.int (paramInt L 152 .w64))
  hint152   : MemRead.intAt? L.param 152 .w64 = some (paramInt L 152 .w64)
  h152_b    : 0 ≤ paramInt L 152 .w64 ∧ paramInt L 152 .w64 < 2 ^ 64
  hload160  : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hint160   : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  h160_b    : 0 ≤ paramInt L 160 .w64 ∧ paramInt L 160 .w64 < 2 ^ 64
  hload168  : MemRead.load L.param 168 .w64 = some (.int (paramInt L 168 .w64))
  hint168   : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64)
  h168_b    : 0 ≤ paramInt L 168 .w64 ∧ paramInt L 168 .w64 < 2 ^ 64
  hload180  : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  h180_eq   : paramInt L 180 .w32 = (sz.Lk : ℤ)
  hB_lt     : sz.B < 2 ^ 31
  hH_lt     : sz.H < 2 ^ 31
  hM_lt     : Tensor.cdiv sz.Lq 128 < 2 ^ 31
  hLk_lt    : sz.Lk < 2 ^ 31
  hgx       : L.nctaid.x = Tensor.cdiv sz.Lq 128
  hgy       : L.nctaid.y = sz.H
  hgz       : L.nctaid.z = sz.B

private theorem h_mcnt_s0_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_cnt.stride").get (Layout.Expr.lit 0)).toString = "blocksparse_tensors.mask_block_cnt.stride[0]" := rfl
private theorem h_mcnt_s1_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_cnt.stride").get (Layout.Expr.lit 1)).toString = "blocksparse_tensors.mask_block_cnt.stride[1]" := rfl
private theorem h_mcnt_s2_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_cnt.stride").get (Layout.Expr.lit 2)).toString = "blocksparse_tensors.mask_block_cnt.stride[2]" := rfl
private theorem h_fcnt_s0_str : ((Layout.Expr.var "blocksparse_tensors.full_block_cnt.stride").get (Layout.Expr.lit 0)).toString = "blocksparse_tensors.full_block_cnt.stride[0]" := rfl
private theorem h_fcnt_s1_str : ((Layout.Expr.var "blocksparse_tensors.full_block_cnt.stride").get (Layout.Expr.lit 1)).toString = "blocksparse_tensors.full_block_cnt.stride[1]" := rfl
private theorem h_fcnt_s2_str : ((Layout.Expr.var "blocksparse_tensors.full_block_cnt.stride").get (Layout.Expr.lit 2)).toString = "blocksparse_tensors.full_block_cnt.stride[2]" := rfl
private theorem h_midx_s0_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 0)).toString = "blocksparse_tensors.mask_block_idx.stride[0]" := rfl
private theorem h_midx_s1_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 1)).toString = "blocksparse_tensors.mask_block_idx.stride[1]" := rfl
private theorem h_midx_s2_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 2)).toString = "blocksparse_tensors.mask_block_idx.stride[2]" := rfl
private theorem h_midx_s3_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 3)).toString = "blocksparse_tensors.mask_block_idx.stride[3]" := rfl
private theorem h_fidx_s0_str : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 0)).toString = "blocksparse_tensors.full_block_idx.stride[0]" := rfl
private theorem h_fidx_s1_str : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 1)).toString = "blocksparse_tensors.full_block_idx.stride[1]" := rfl
private theorem h_fidx_s2_str : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 2)).toString = "blocksparse_tensors.full_block_idx.stride[2]" := rfl
private theorem h_fidx_s3_str : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 3)).toString = "blocksparse_tensors.full_block_idx.stride[3]" := rfl
private theorem h_midx_sh0_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 0)).toString = "blocksparse_tensors.mask_block_idx.shape[0]" := rfl
private theorem h_midx_sh1_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 1)).toString = "blocksparse_tensors.mask_block_idx.shape[1]" := rfl
private theorem h_midx_sh2_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 2)).toString = "blocksparse_tensors.mask_block_idx.shape[2]" := rfl
private theorem h_midx_sh3_str : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 3)).toString = "blocksparse_tensors.mask_block_idx.shape[3]" := rfl
private theorem h_tmn_0_str : ((Layout.Expr.var "tile_mn").get (Layout.Expr.lit 0)).toString = "tile_mn[0]" := rfl
private theorem h_tmn_1_str : ((Layout.Expr.var "tile_mn").get (Layout.Expr.lit 1)).toString = "tile_mn[1]" := rfl

private theorem h_bind_mcnt    : binding "blocksparse_tensors.mask_block_cnt" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_0" 0 (.pointer (.int .w32 true))) := rfl
private theorem h_bind_mcnt_s0 : binding "blocksparse_tensors.mask_block_cnt.stride[0]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_0" 24 (.int .w64 true)) := rfl
private theorem h_bind_mcnt_s1 : binding "blocksparse_tensors.mask_block_cnt.stride[1]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_0" 32 (.int .w64 true)) := rfl
private theorem h_bind_mcnt_s2 : binding "blocksparse_tensors.mask_block_cnt.stride[2]" = some (.compileTime 1) := rfl
private theorem h_bind_midx    : binding "blocksparse_tensors.mask_block_idx" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 0 (.pointer (.int .w32 true))) := rfl
private theorem h_bind_midx_sh0 : binding "blocksparse_tensors.mask_block_idx.shape[0]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 8 (.int .w32 true)) := rfl
private theorem h_bind_midx_sh1 : binding "blocksparse_tensors.mask_block_idx.shape[1]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 12 (.int .w32 true)) := rfl
private theorem h_bind_midx_sh2 : binding "blocksparse_tensors.mask_block_idx.shape[2]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 16 (.int .w32 true)) := rfl
private theorem h_bind_midx_sh3 : binding "blocksparse_tensors.mask_block_idx.shape[3]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 20 (.int .w32 true)) := rfl
private theorem h_bind_midx_s0 : binding "blocksparse_tensors.mask_block_idx.stride[0]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 24 (.int .w64 true)) := rfl
private theorem h_bind_midx_s1 : binding "blocksparse_tensors.mask_block_idx.stride[1]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 32 (.int .w64 true)) := rfl
private theorem h_bind_midx_s2 : binding "blocksparse_tensors.mask_block_idx.stride[2]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_1" 40 (.int .w64 true)) := rfl
private theorem h_bind_midx_s3 : binding "blocksparse_tensors.mask_block_idx.stride[3]" = some (.compileTime 1) := rfl
private theorem h_bind_fcnt    : binding "blocksparse_tensors.full_block_cnt" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_2" 0 (.pointer (.int .w32 true))) := rfl
private theorem h_bind_fcnt_s0 : binding "blocksparse_tensors.full_block_cnt.stride[0]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_2" 24 (.int .w64 true)) := rfl
private theorem h_bind_fcnt_s1 : binding "blocksparse_tensors.full_block_cnt.stride[1]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_2" 32 (.int .w64 true)) := rfl
private theorem h_bind_fcnt_s2 : binding "blocksparse_tensors.full_block_cnt.stride[2]" = some (.compileTime 1) := rfl
private theorem h_bind_fidx    : binding "blocksparse_tensors.full_block_idx" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_3" 0 (.pointer (.int .w32 true))) := rfl
private theorem h_bind_fidx_s0 : binding "blocksparse_tensors.full_block_idx.stride[0]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_3" 24 (.int .w64 true)) := rfl
private theorem h_bind_fidx_s1 : binding "blocksparse_tensors.full_block_idx.stride[1]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_3" 32 (.int .w64 true)) := rfl
private theorem h_bind_fidx_s2 : binding "blocksparse_tensors.full_block_idx.stride[2]" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_3" 40 (.int .w64 true)) := rfl
private theorem h_bind_fidx_s3 : binding "blocksparse_tensors.full_block_idx.stride[3]" = some (.compileTime 1) := rfl
private theorem h_bind_seqlen_q : binding "seqlen_q" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_4" 0 (.int .w32 true)) := rfl
private theorem h_bind_seqlen_k : binding "seqlen_k" = some (.param "kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0_param_5" 0 (.int .w32 true)) := rfl
private theorem h_bind_tmn_0 : binding "tile_mn[0]" = some (.compileTime 128) := rfl
private theorem h_bind_tmn_1 : binding "tile_mn[1]" = some (.compileTime 128) := rfl

private theorem param_facts_of_launchFits {L : Launch 𝕜}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) {off : Nat} {w : Width}
    (hmem : (off, w) ∈ summary.params)
    (hint : summary.isIntParam off w = true := by decide) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
    MemRead.intAt? L.param off w = some (paramInt L off w) ∧
    0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  rcases hL.2.2.2.2.2 (off, w) hmem with ⟨hfit, h0, hlt⟩ | ⟨hfalse, _⟩
  · cases hld : MemRead.load L.param off w with
    | none => simp [ParamFits, MemRead.intAt?, hld] at hfit
    | some v =>
      cases v with
      | int z =>
        have hpi : paramInt L off w = z := by simp [paramInt, MemRead.intAt?, hld]
        rw [hpi] at h0 hlt ⊢
        exact ⟨rfl, by simp [MemRead.intAt?, hld], h0, hlt⟩
      | num _ _ | pair _ _ => simp [ParamFits, MemRead.intAt?, hld] at hfit
  · rw [hint] at hfalse; cases hfalse

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    PreFacts L sz := by
  obtain ⟨h0_l, h0_i, h0_0, h0_lt⟩       := param_facts_of_launchFits hL (off := 0) (w := .w64) (by decide)
  obtain ⟨h24_l, h24_i, h24_0, h24_lt⟩    := param_facts_of_launchFits hL (off := 24) (w := .w64) (by decide)
  obtain ⟨h32_l, h32_i, h32_0, h32_lt⟩    := param_facts_of_launchFits hL (off := 32) (w := .w64) (by decide)
  obtain ⟨h40_l, h40_i, h40_0, h40_lt⟩    := param_facts_of_launchFits hL (off := 40) (w := .w64) (by decide)
  obtain ⟨h64_l, h64_i, h64_0, h64_lt⟩    := param_facts_of_launchFits hL (off := 64) (w := .w64) (by decide)
  obtain ⟨h72_l, h72_i, h72_0, h72_lt⟩    := param_facts_of_launchFits hL (off := 72) (w := .w64) (by decide)
  obtain ⟨h80_l, h80_i, h80_0, h80_lt⟩    := param_facts_of_launchFits hL (off := 80) (w := .w64) (by decide)
  obtain ⟨h88_l, h88_i, h88_0, h88_lt⟩    := param_facts_of_launchFits hL (off := 88) (w := .w64) (by decide)
  obtain ⟨h112_l, h112_i, h112_0, h112_lt⟩ := param_facts_of_launchFits hL (off := 112) (w := .w64) (by decide)
  obtain ⟨h120_l, h120_i, h120_0, h120_lt⟩ := param_facts_of_launchFits hL (off := 120) (w := .w64) (by decide)
  obtain ⟨h128_l, h128_i, h128_0, h128_lt⟩ := param_facts_of_launchFits hL (off := 128) (w := .w64) (by decide)
  obtain ⟨h152_l, h152_i, h152_0, h152_lt⟩ := param_facts_of_launchFits hL (off := 152) (w := .w64) (by decide)
  obtain ⟨h160_l, h160_i, h160_0, h160_lt⟩ := param_facts_of_launchFits hL (off := 160) (w := .w64) (by decide)
  obtain ⟨h168_l, h168_i, h168_0, h168_lt⟩ := param_facts_of_launchFits hL (off := 168) (w := .w64) (by decide)
  obtain ⟨h180_l, h180_i, h180_0, h180_lt⟩ := param_facts_of_launchFits hL (off := 180) (w := .w32) (by decide)
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, BlockSparsityKernel_spec] at hpre
  obtain ⟨_, hinputs⟩ := hpre
  simp only [lower, List.mem_cons, List.not_mem_nil, or_false] at hinputs
  have hB_in   := hinputs _ (Or.inl rfl)
  have hH_in   := hinputs _ (Or.inr (Or.inl rfl))
  have hLq_in  := hinputs _ (Or.inr (Or.inr (Or.inl rfl)))
  have hLk_in  := hinputs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have htM_in  := hinputs _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have htN_in  := hinputs _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hM2_in  := hinputs _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  have hGrid_in := hinputs _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  have htM_eq : sz.tileM = 128 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte, h_tmn_0_str, h_bind_tmn_0] at htM_in
    omega
  have htN_eq : sz.tileN = 128 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte, h_tmn_1_str, h_bind_tmn_1] at htN_in
    omega
  have hLq_int : ∃ z : ℤ, MemRead.intAt? L.param 176 .w32 = some z ∧ signedBits .w32 z = (sz.Lq : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte, h_bind_seqlen_q] at hLq_in
    cases hz : MemRead.intAt? L.param 176 .w32 with
    | none => simp [hz] at hLq_in
    | some z =>
      rw [hz] at hLq_in
      simp only [Option.map_some, Option.bind_some] at hLq_in
      rcases hLq_in with h | ⟨_, h, _⟩
      · injection h with h; injection h with h; exact ⟨z, rfl, h⟩
      · cases h
  obtain ⟨z176, hz176, hz176_eq⟩ := hLq_int
  have hLk_signed : signedBits .w32 (paramInt L 180 .w32) = (sz.Lk : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte, h_bind_seqlen_k, h180_i] at hLk_in
    exact hLk_in
  have hLk_eq : paramInt L 180 .w32 = (sz.Lk : ℤ) ∧ sz.Lk < 2 ^ 31 := by
    have hnn : 0 ≤ signedBits .w32 (paramInt L 180 .w32) := by omega
    have ⟨hlt, hs⟩ := (signedBits_nonneg_iff_of_fits h180_0 h180_lt).mp hnn
    exact ⟨by omega, by simp [Width.bits] at hlt; omega⟩
  have hB_int : ∃ z : ℤ, MemRead.intAt? L.param 48 .w32 = some z ∧ signedBits .w32 z = (sz.B : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte, h_midx_sh0_str, h_bind_midx_sh0] at hB_in
    cases hz : MemRead.intAt? L.param 48 .w32 with
    | none => simp [hz] at hB_in
    | some z =>
      rw [hz] at hB_in
      simp only [Option.map_some, Option.bind_some] at hB_in
      rcases hB_in with h | ⟨_, h, _⟩
      · injection h with h; injection h with h; exact ⟨z, rfl, h⟩
      · cases h
  obtain ⟨z48, hz48, hz48_eq⟩ := hB_int
  have hH_int : ∃ z : ℤ, MemRead.intAt? L.param 52 .w32 = some z ∧ signedBits .w32 z = (sz.H : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte, h_midx_sh1_str, h_bind_midx_sh1] at hH_in
    cases hz : MemRead.intAt? L.param 52 .w32 with
    | none => simp [hz] at hH_in
    | some z =>
      rw [hz] at hH_in
      simp only [Option.map_some, Option.bind_some] at hH_in
      rcases hH_in with h | ⟨_, h, _⟩
      · injection h with h; injection h with h; exact ⟨z, rfl, h⟩
      · cases h
  obtain ⟨z52, hz52, hz52_eq⟩ := hH_int
  have hM2_int : ∃ z : ℤ, MemRead.intAt? L.param 56 .w32 = some z ∧ signedBits .w32 z = (Tensor.cdiv sz.Lq 128 : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte, h_midx_sh2_str, h_bind_midx_sh2, h_bind_seqlen_q,
      h_tmn_0_str, h_bind_tmn_0, hz176] at hM2_in
    cases hz : MemRead.intAt? L.param 56 .w32 with
    | none => simp [hz] at hM2_in
    | some z =>
      rw [hz] at hM2_in
      simp only [Option.map_some, Option.bind_some, hz176_eq] at hM2_in
      have hdiv : ((sz.Lq : ℤ) + 128 - 1).tdiv 128 = (Tensor.cdiv sz.Lq 128 : ℤ) := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; unfold Tensor.cdiv; omega
      exact ⟨z, rfl, by simpa [hdiv] using hM2_in⟩
  obtain ⟨z56, hz56, hz56_eq⟩ := hM2_int
  have hgrid : L.nctaid.x = Tensor.cdiv sz.Lq 128 ∧ L.nctaid.y = sz.H ∧ L.nctaid.z = sz.B := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Option.isSome_some, ↓reduceIte, h_midx_sh0_str, h_midx_sh1_str, h_midx_sh2_str,
      h_bind_midx_sh0, h_bind_midx_sh1, h_bind_midx_sh2, hz48, hz52, hz56] at hGrid_in
    exact ⟨by have := hGrid_in.1; omega, by have := hGrid_in.2.1; omega, by have := hGrid_in.2.2; omega⟩
  have hB_lt : sz.B < 2 ^ 31 := by have := hL.2.2.2.2.1; omega
  have hH_lt : sz.H < 2 ^ 31 := by have := hL.2.2.2.1; omega
  have hM_lt : Tensor.cdiv sz.Lq 128 < 2 ^ 31 := by have := hL.2.2.1; omega
  exact ⟨hL.1, htM_eq, htN_eq,
    h0_l, h0_i, ⟨h0_0, h0_lt⟩, h24_l, h24_i, ⟨h24_0, h24_lt⟩, h32_l, h32_i, ⟨h32_0, h32_lt⟩,
    h40_l, h40_i, ⟨h40_0, h40_lt⟩, h64_l, h64_i, ⟨h64_0, h64_lt⟩, h72_l, h72_i, ⟨h72_0, h72_lt⟩,
    h80_l, h80_i, ⟨h80_0, h80_lt⟩, h88_l, h88_i, ⟨h88_0, h88_lt⟩, h112_l, h112_i, ⟨h112_0, h112_lt⟩,
    h120_l, h120_i, ⟨h120_0, h120_lt⟩, h128_l, h128_i, ⟨h128_0, h128_lt⟩, h152_l, h152_i, ⟨h152_0, h152_lt⟩,
    h160_l, h160_i, ⟨h160_0, h160_lt⟩, h168_l, h168_i, ⟨h168_0, h168_lt⟩,
    h180_l, hLk_eq.1, hB_lt, hH_lt, hM_lt, hLk_eq.2, hgrid.1, hgrid.2.1, hgrid.2.2⟩

private def maskCntAddrZ (L : Launch 𝕜) (b h m : ℕ) : ℤ :=
  paramInt L 0 .w64 + ((b : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
    (h : ℤ) * signedBits .w64 (paramInt L 32 .w64) + (m : ℤ) * 1) * 4

private def fullCntAddrZ (L : Launch 𝕜) (b h m : ℕ) : ℤ :=
  paramInt L 88 .w64 + ((b : ℤ) * signedBits .w64 (paramInt L 112 .w64) +
    (h : ℤ) * signedBits .w64 (paramInt L 120 .w64) + (m : ℤ) * 1) * 4

private def maskIdxAddrZ (L : Launch 𝕜) (b h m r : ℕ) : ℤ :=
  paramInt L 40 .w64 + ((b : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
    (h : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
    (m : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (r : ℤ) * 1) * 4

private def fullIdxAddrZ (L : Launch 𝕜) (b h m r : ℕ) : ℤ :=
  paramInt L 128 .w64 + ((b : ℤ) * signedBits .w64 (paramInt L 152 .w64) +
    (h : ℤ) * signedBits .w64 (paramInt L 160 .w64) +
    (m : ℤ) * signedBits .w64 (paramInt L 168 .w64) + (r : ℤ) * 1) * 4

private theorem eval_maskCnt_addr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (b h m : ℕ) :
    eval binding params L M₀
      (Layout.Expr.add (Layout.Expr.var "blocksparse_tensors.mask_block_cnt")
        (Layout.Expr.add
          (Layout.Expr.add
            (Layout.Expr.mul (Layout.Expr.lit (b : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.mask_block_cnt.stride") (Layout.Expr.lit 0)))
            (Layout.Expr.mul (Layout.Expr.lit (h : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.mask_block_cnt.stride") (Layout.Expr.lit 1))))
          (Layout.Expr.mul (Layout.Expr.lit (m : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.mask_block_cnt.stride") (Layout.Expr.lit 2))))) =
      some (.pointer (maskCntAddrZ L b h m) (.int .w32 true)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Option.isSome_some, ↓reduceIte,
    h_mcnt_s0_str, h_mcnt_s1_str, h_mcnt_s2_str,
    h_bind_mcnt, h_bind_mcnt_s0, h_bind_mcnt_s1, h_bind_mcnt_s2,
    F.hint0, F.hint24, F.hint32]
  unfold maskCntAddrZ; simp [mul_one]

private theorem eval_fullCnt_addr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (b h m : ℕ) :
    eval binding params L M₀
      (Layout.Expr.add (Layout.Expr.var "blocksparse_tensors.full_block_cnt")
        (Layout.Expr.add
          (Layout.Expr.add
            (Layout.Expr.mul (Layout.Expr.lit (b : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.full_block_cnt.stride") (Layout.Expr.lit 0)))
            (Layout.Expr.mul (Layout.Expr.lit (h : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.full_block_cnt.stride") (Layout.Expr.lit 1))))
          (Layout.Expr.mul (Layout.Expr.lit (m : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.full_block_cnt.stride") (Layout.Expr.lit 2))))) =
      some (.pointer (fullCntAddrZ L b h m) (.int .w32 true)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Option.isSome_some, ↓reduceIte,
    h_fcnt_s0_str, h_fcnt_s1_str, h_fcnt_s2_str,
    h_bind_fcnt, h_bind_fcnt_s0, h_bind_fcnt_s1, h_bind_fcnt_s2,
    F.hint88, F.hint112, F.hint120]
  unfold fullCntAddrZ; simp [mul_one]

private theorem eval_maskIdx_addr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (b h m r : ℕ) :
    eval binding params L M₀
      (Layout.Expr.add (Layout.Expr.var "blocksparse_tensors.mask_block_idx")
        (Layout.Expr.add
          (Layout.Expr.add
            (Layout.Expr.add
              (Layout.Expr.mul (Layout.Expr.lit (b : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride") (Layout.Expr.lit 0)))
              (Layout.Expr.mul (Layout.Expr.lit (h : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride") (Layout.Expr.lit 1))))
            (Layout.Expr.mul (Layout.Expr.lit (m : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride") (Layout.Expr.lit 2))))
          (Layout.Expr.mul (Layout.Expr.lit (r : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride") (Layout.Expr.lit 3))))) =
      some (.pointer (maskIdxAddrZ L b h m r) (.int .w32 true)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Option.isSome_some, ↓reduceIte,
    h_midx_s0_str, h_midx_s1_str, h_midx_s2_str, h_midx_s3_str,
    h_bind_midx, h_bind_midx_s0, h_bind_midx_s1, h_bind_midx_s2, h_bind_midx_s3,
    F.hint40, F.hint64, F.hint72, F.hint80]
  unfold maskIdxAddrZ; simp [mul_one]

private theorem eval_fullIdx_addr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (b h m r : ℕ) :
    eval binding params L M₀
      (Layout.Expr.add (Layout.Expr.var "blocksparse_tensors.full_block_idx")
        (Layout.Expr.add
          (Layout.Expr.add
            (Layout.Expr.add
              (Layout.Expr.mul (Layout.Expr.lit (b : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.full_block_idx.stride") (Layout.Expr.lit 0)))
              (Layout.Expr.mul (Layout.Expr.lit (h : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.full_block_idx.stride") (Layout.Expr.lit 1))))
            (Layout.Expr.mul (Layout.Expr.lit (m : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.full_block_idx.stride") (Layout.Expr.lit 2))))
          (Layout.Expr.mul (Layout.Expr.lit (r : ℤ)) (Layout.Expr.get (Layout.Expr.var "blocksparse_tensors.full_block_idx.stride") (Layout.Expr.lit 3))))) =
      some (.pointer (fullIdxAddrZ L b h m r) (.int .w32 true)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Option.isSome_some, ↓reduceIte,
    h_fidx_s0_str, h_fidx_s1_str, h_fidx_s2_str, h_fidx_s3_str,
    h_bind_fidx, h_bind_fidx_s0, h_bind_fidx_s1, h_bind_fidx_s2, h_bind_fidx_s3,
    F.hint128, F.hint152, F.hint160, F.hint168]
  unfold fullIdxAddrZ; simp [mul_one]

/-! ## 3. Modular 64-Bit Arithmetic & `evalIntRV` Term Evaluators -/

private theorem toSigned_w64_mod (x : ℤ) : toSigned .w64 x % (2 ^ 64 : ℤ) = x % (2 ^ 64 : ℤ) := by
  unfold toSigned
  by_cases h : 2 ^ (Width.w64.bits - 1) ≤ x
  · simp only [h, ↓reduceIte]
    change (x - (2 ^ 64 : ℤ)) % (2 ^ 64 : ℤ) = x % (2 ^ 64 : ℤ)
    rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]
  · simp only [h, ↓reduceIte]

private theorem signedBits_w64_mod (x : ℤ) (hx0 : 0 ≤ x) (hx : x < 2 ^ 64) :
    signedBits .w64 x % (2 ^ 64 : ℤ) = x % (2 ^ 64 : ℤ) := by
  unfold signedBits
  by_cases h : x < 2 ^ (Width.w64.bits - 1)
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    change (x - (2 ^ 64 : ℤ)) % (2 ^ 64 : ℤ) = x % (2 ^ 64 : ℤ)
    rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]

private theorem add_mod_eq_of_modEq {m a₁ a₂ b₁ b₂ : ℤ} (h1 : a₁ % m = a₂ % m) (h2 : b₁ % m = b₂ % m) :
    (a₁ + b₁) % m = (a₂ + b₂) % m := by
  rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem mul_mod_eq_of_modEq {m a₁ a₂ b₁ b₂ : ℤ} (h1 : a₁ % m = a₂ % m) (h2 : b₁ % m = b₂ % m) :
    (a₁ * b₁) % m = (a₂ * b₂) % m := by
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem evalIntRV_var_eq {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {v : Var} {z : ℤ} (h : withRunVal rv env v = some (.int z)) :
    evalIntRV rv env M₀ (.var v) = some z := by
  simp [evalIntRV, evalRunVal, h]

private theorem evalIntRV_cvt_u32_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℕ} (ha : evalIntRV rv env M₀ a = some (x : ℤ)) (hx : x < 2 ^ 32) :
    evalIntRV rv env M₀ (.app1 (.cvt false .w32 false .w64 .w64) a) = some (x : ℤ) := by
  rw [evalIntRV_cvt ha]
  simp only [Width.bits, Bool.false_eq_true, Bool.false_and, ↓reduceIte, Option.some.injEq]
  rw [Int.emod_eq_of_lt (by omega) (by omega : (x : ℤ) < 2 ^ 32),
      Int.emod_eq_of_lt (by omega) (by omega : (x : ℤ) < 2 ^ 64),
      Int.emod_eq_of_lt (by omega) (by omega : (x : ℤ) < 2 ^ 64)]

private theorem evalIntRV_cvt_s32_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℕ} (ha : evalIntRV rv env M₀ a = some (x : ℤ)) (hx : x < 2 ^ 31) :
    evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) a) = some (x : ℤ) := by
  rw [evalIntRV_cvt ha]
  have hts : toSigned .w32 (x : ℤ) = (x : ℤ) := by
    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  simp only [Width.bits, Bool.false_eq_true, Bool.false_and, ↓reduceIte, Option.some.injEq,
    Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ x) (by omega : (x : ℤ) < 2 ^ 32), hts]
  rw [Int.emod_eq_of_lt (by omega) (by omega : (x : ℤ) < 2 ^ 64),
      Int.emod_eq_of_lt (by omega) (by omega : (x : ℤ) < 2 ^ 64)]

private theorem evalIntRV_cvtData_s64_s32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℕ} (ha : evalIntRV rv env M₀ a = some (x : ℤ)) (hx : x < 2 ^ 31) :
    evalIntRV rv env M₀
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (.int true .w64) (.int true .w32) .w64 .w32) a) = some (x : ℤ) := by
  have hval : evalRunVal rv env M₀ a = some (.int (x : ℤ)) := evalRunVal_of_evalIntRV ha
  have hts : toSigned .w32 (x : ℤ) = (x : ℤ) := by
    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  have hchop : Val.chop Width.w32 Width.w32 (Val.int (x : ℤ) : Val 𝕜) = some (.int (x : ℤ)) := rfl
  have hbits : (Val.int (x : ℤ) : Val 𝕜).bits? Width.w32 = some (x : ℤ) := rfl
  have hwiden : ∀ z : ℤ, ITy.widen ⟨.s, .w64⟩ .w64 (Val.int z : Val 𝕜) = some (.int z) := fun _ => by
    simp [ITy.widen]
  have hmod : (x : ℤ) % (2 ^ 64 : ℤ) = (x : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [evalIntRV, evalRunVal, Option.bind_eq_bind, hval, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Fn1.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
    Scratch.regs, Scratch.r, RegFile.get, withSome, Nat.reduceSub, List.getElem?_cons_zero,
    Option.getD_some, Nat.one_ne_zero, ↓reduceIte, CTy.width, CTy.ity, hchop, hbits, hwiden,
    Bool.false_eq_true, Thread.set, RegFile.set, Thread.next, upd,
    show (0 : ℕ) ≠ 9 from by decide]
  simp only [hts, Width.bits, hmod]

/-- Evaluates `t2, t3, t6, t7, tSkip` for ALL `Lk < 2^31`:
either `Lk + 127 < 2^31` (exact trip count `cdiv(Lk, 128)`, `t3 = 1 ↔ Lk ≥ 1`, `t7 = 1` when `Lk ≥ 1`),
or `2^31 - 127 ≤ Lk < 2^31` (signed-32-bit wrap produces `t2 <s 1`, so `t3 = 0` and `tSkip = 1`). -/
private theorem evalIntRV_t2_t3_t6_t7 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {Lk : ℕ} (hp180 : evalIntRV rv env M₀ (.var (.param 180 .w32)) = some (Lk : ℤ)) (hLk : Lk < 2 ^ 31) :
    ∃ v2 v3 v6 v7 vSkip : ℤ,
      evalIntRV rv env M₀ t2 = some v2 ∧
      evalIntRV rv env M₀ t3 = some v3 ∧
      evalIntRV rv env M₀ t6 = some v6 ∧
      evalIntRV rv env M₀ t7 = some v7 ∧
      evalIntRV rv env M₀ tSkip = some vSkip ∧
      (vSkip = 0 ∨ vSkip = 1) ∧
      (vSkip = 1 ↔ v3 = 0) ∧ (vSkip = 0 ↔ v3 = 1) ∧
      (v3 = 1 → Lk + 127 < 2 ^ 31 ∧ 1 ≤ Tensor.cdiv Lk 128 ∧
        v2 = (Tensor.cdiv Lk 128 : ℤ) ∧ v6 = (Tensor.cdiv Lk 128 : ℤ) ∧ v7 = 1) ∧
      (Lk + 127 < 2 ^ 31 → v2 = (Tensor.cdiv Lk 128 : ℤ) ∧
        v6 = (Tensor.cdiv Lk 128 : ℤ) ∧ v3 = (if 1 ≤ Tensor.cdiv Lk 128 then 1 else 0)) := by
  have ht0 : evalIntRV rv env M₀ t0 = some (((Lk : ℤ) + 127) % (2 ^ 32 : ℤ)) := by
    have htsL : toSigned .w32 (Lk : ℤ) = (Lk : ℤ) := by unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    have hts127 : toSigned .w32 (127 : ℤ) = 127 := by decide
    dsimp only [t0]
    rw [evalIntRV_ibin hp180 (evalIntRV_const _ _ _ 127) rfl]
    simp [ITy.read, htsL, hts127, Width.bits]
  by_cases hov : Lk + 127 < 2 ^ 31
  · have ht0_eq : ((Lk : ℤ) + 127) % (2 ^ 32 : ℤ) = (Lk : ℤ) + 127 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [ht0_eq] at ht0
    have hts0 : toSigned .w32 ((Lk : ℤ) + 127) = (Lk : ℤ) + 127 := by unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    have hshr31 : evalIntRV rv env M₀ (.app2 (.shr ⟨.s, .w32⟩) t0 (.const 31)) = some 0 := by
      rw [evalIntRV_shr ht0 (evalIntRV_const _ _ _ 31)]
      simp only [ITy.read, ↓reduceIte, hts0, Width.bits, show min (31 : ℤ).toNat 32 = 31 from rfl, Option.some.injEq]
      have : ((Lk : ℤ) + 127) / (2 ^ 31 : ℤ) = 0 := by omega
      rw [this]; decide
    have hshr25 : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t0 (.const 31)) (.const 25)) = some 0 := by
      rw [evalIntRV_shr hshr31 (evalIntRV_const _ _ _ 25)]; rfl
    have ht1 : evalIntRV rv env M₀ t1 = some ((Lk : ℤ) + 127) := by
      dsimp only [t1]
      rw [evalIntRV_ibin ht0 hshr25 rfl]
      have htsZero : toSigned .w32 (0 : ℤ) = 0 := by decide
      simp only [ITy.read, ↓reduceIte, hts0, htsZero, add_zero, Width.bits, Option.some.injEq]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hshr7 : evalIntRV rv env M₀ (.app2 (.shr ⟨.s, .w32⟩) t1 (.const 7)) = some (((Lk + 127) / 128 : ℕ) : ℤ) := by
      rw [evalIntRV_shr ht1 (evalIntRV_const _ _ _ 7)]
      simp only [ITy.read, ↓reduceIte, hts0, Width.bits, show min (7 : ℤ).toNat 32 = 7 from rfl, Option.some.injEq]
      have : ((Lk : ℤ) + 127) / (2 ^ 7 : ℤ) = (((Lk + 127) / 128 : ℕ) : ℤ) := by omega
      rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have hlt0 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) t0 (.const 0)) = some 0 := by
      rw [evalIntRV_setp ht0 (evalIntRV_const _ _ _ 0)]
      have htsZero : toSigned .w32 (0 : ℤ) = 0 := by decide
      simp [ITy.read, hts0, htsZero, Cmp.eval]; omega
    have hand_some : ∃ b : ℤ, evalIntRV rv env M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) t0 (.app2 (.ibin .and ⟨.b, .w32⟩) t1 (.const 4294967168))) = some b := by
      have ha : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t1 (.const 4294967168)) = some _ :=
        evalIntRV_ibin ht1 (evalIntRV_const _ _ _ 4294967168) rfl
      exact ⟨_, evalIntRV_setp ht0 ha⟩
    obtain ⟨b, hb⟩ := hand_some
    have hpand : evalIntRV rv env M₀ (.app2 (.pbin .and) (.app2 (.setp .lt ⟨.s, .w32⟩) t0 (.const 0))
        (.app2 (.setp .ne ⟨.b, .w32⟩) t0 (.app2 (.ibin .and ⟨.b, .w32⟩) t1 (.const 4294967168)))) = some 0 := by
      rw [evalIntRV_pbin_and hlt0 hb]; rfl
    have hsel0 : evalIntRV rv env M₀ (.app3 .selp (.app2 (.pbin .and) (.app2 (.setp .lt ⟨.s, .w32⟩) t0 (.const 0))
        (.app2 (.setp .ne ⟨.b, .w32⟩) t0 (.app2 (.ibin .and ⟨.b, .w32⟩) t1 (.const 4294967168)))) (.const 4294967295) (.const 0)) = some 0 := by
      rw [evalIntRV_selp hpand (fun _ => evalIntRV_const _ _ _ 4294967295) (fun _ => evalIntRV_const _ _ _ 0)]; rfl
    have hcdiv : (Lk + 127) / 128 = Tensor.cdiv Lk 128 := by unfold Tensor.cdiv; omega
    set N := Tensor.cdiv Lk 128
    have hN_lt : N < 2 ^ 24 := by dsimp [N, Tensor.cdiv]; omega
    have ht2 : evalIntRV rv env M₀ t2 = some (N : ℤ) := by
      dsimp only [t2]; rw [evalIntRV_ibin hshr7 hsel0 rfl, hcdiv]
      have htsN : toSigned .w32 (N : ℤ) = (N : ℤ) := by unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      have htsZero : toSigned .w32 (0 : ℤ) = 0 := by decide
      simp only [ITy.read, ↓reduceIte, htsN, htsZero, add_zero, Width.bits, Option.some.injEq]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have htSkip : evalIntRV rv env M₀ tSkip = some (if N < 1 then 1 else 0) := by
      dsimp only [tSkip]; rw [evalIntRV_setp ht2 (evalIntRV_const _ _ _ 1)]
      have htsN : toSigned .w32 (N : ℤ) = (N : ℤ) := by unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
      have hts1 : toSigned .w32 (1 : ℤ) = 1 := by decide
      simp only [↓reduceIte, htsN, hts1, Cmp.eval, Option.some.injEq]
      split_ifs <;> simp_all <;> omega
    have ht3 : evalIntRV rv env M₀ t3 = some (if 1 ≤ N then 1 else 0) := by
      change evalIntRV rv env M₀ (.app1 .pnot tSkip) = _
      rw [evalIntRV_pnot htSkip]; split_ifs <;> simp_all <;> omega
    have ht4 : evalIntRV rv env M₀ t4 = some (N : ℤ) := evalIntRV_cvt_u32_u64 ht2 (by omega)
    have htsN64 : toSigned .w64 (N : ℤ) = (N : ℤ) := by unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    have hts1_64 : toSigned .w64 (1 : ℤ) = 1 := by decide
    have ht5 : evalIntRV rv env M₀ t5 = some (((N : ℤ) - 1) % (2 ^ 64 : ℤ)) := by
      dsimp only [t5]; rw [evalIntRV_ibin ht4 (evalIntRV_const _ _ _ 1) rfl]
      simp [ITy.read, htsN64, hts1_64, Width.bits]
    have ht6 : evalIntRV rv env M₀ t6 = some (N : ℤ) := by
      dsimp only [t6]; rw [evalIntRV_ibin ht5 (evalIntRV_const _ _ _ 1) rfl]
      simp only [ITy.read, ↓reduceIte, hts1_64, Width.bits, Option.some.injEq]
      have hmod : (toSigned .w64 (((N : ℤ) - 1) % 2 ^ 64) + 1) % (2 ^ 64 : ℤ) = (N : ℤ) % (2 ^ 64 : ℤ) := by
        have h1 := add_mod_eq_of_modEq (a₂ := (N : ℤ) - 1)
          ((toSigned_w64_mod (((N : ℤ) - 1) % 2 ^ 64)).trans (Int.emod_emod _ _))
          (rfl : (1 : ℤ) % 2 ^ 64 = 1 % 2 ^ 64)
        simpa [sub_add_cancel] using h1
      rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]
    -- `t7`: evaluate cleanly
    have ht7_ex : ∃ v7, evalIntRV rv env M₀ t7 = some v7 ∧ (1 ≤ N → v7 = 1) := by
      by_cases hN1 : 1 ≤ N
      · have ht5_eq : ((N : ℤ) - 1) % (2 ^ 64 : ℤ) = (N : ℤ) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [ht5_eq] at ht5
        have htsNm1 : toSigned .w64 ((N : ℤ) - 1) = (N : ℤ) - 1 := by unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
        have hc1 : evalIntRV rv env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) t4) = some 1 := by
          rw [evalIntRV_setp (evalIntRV_const _ _ _ 1) ht4]; simp [ITy.read, hts1_64, htsN64, Cmp.eval]; omega
        have hrem : evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t5 (.const 1)) = some 0 := by
          rw [evalIntRV_ibin ht5 (evalIntRV_const _ _ _ 1) (r := ((N : ℤ) - 1).tmod 1) (by simp [IBin.eval, ITy.read, htsNm1, hts1_64])]
          simp [Width.bits]
        have hc2 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t5 (.const 1)) (.const 0)) = some 1 := by
          rw [evalIntRV_setp hrem (evalIntRV_const _ _ _ 0)]; rfl
        have hmul : evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t5) = some ((N : ℤ) - 1) := by
          rw [evalIntRV_ibin (evalIntRV_const _ _ _ 1) ht5 rfl]
          simp only [ITy.read, ↓reduceIte, hts1_64, htsNm1, one_mul, Width.bits, Option.some.injEq]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        have hadd : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t5)) = some (N : ℤ) := by
          rw [evalIntRV_ibin (evalIntRV_const _ _ _ 1) hmul rfl]
          simp only [ITy.read, ↓reduceIte, hts1_64, htsNm1, Width.bits, Option.some.injEq]
          have : 1 + ((N : ℤ) - 1) = (N : ℤ) := by ring
          rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
        have hc3 : evalIntRV rv env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t5)) (.const 4294967295)) = some 1 := by
          rw [evalIntRV_setp hadd (evalIntRV_const _ _ _ 4294967295)]
          have htsMax : toSigned .w64 (4294967295 : ℤ) = 4294967295 := by decide
          simp [ITy.read, htsN64, htsMax, Cmp.eval]; omega
        refine ⟨1, ?_, fun _ => rfl⟩
        dsimp only [t7]
        rw [evalIntRV_pbin_and (evalIntRV_pbin_and hc1 hc2) hc3]; rfl
      · have hN0 : N = 0 := by omega
        have hc1 : evalIntRV rv env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) t4) = some 0 := by
          rw [evalIntRV_setp (evalIntRV_const _ _ _ 1) ht4, hN0]; decide
        have hrem : evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t5 (.const 1)) = some 0 := by
          rw [evalIntRV_ibin ht5 (evalIntRV_const _ _ _ 1) (r := (toSigned .w64 (((N : ℤ) - 1) % 2 ^ 64)).tmod 1) (by simp [IBin.eval, ITy.read, hts1_64])]
          simp [Width.bits]
        have hc2 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t5 (.const 1)) (.const 0)) = some 1 := by
          rw [evalIntRV_setp hrem (evalIntRV_const _ _ _ 0)]; rfl
        have hmul : ∃ m, evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t5) = some m :=
          ⟨_, evalIntRV_ibin (evalIntRV_const _ _ _ 1) ht5 rfl⟩
        obtain ⟨m, hm⟩ := hmul
        have hadd : ∃ a, evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t5)) = some a :=
          ⟨_, evalIntRV_ibin (evalIntRV_const _ _ _ 1) hm rfl⟩
        obtain ⟨a, ha⟩ := hadd
        have hc3 : ∃ c, evalIntRV rv env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t5)) (.const 4294967295)) = some c :=
          ⟨_, evalIntRV_setp ha (evalIntRV_const _ _ _ 4294967295)⟩
        obtain ⟨c, hc⟩ := hc3
        exact ⟨_, evalIntRV_pbin_and (evalIntRV_pbin_and hc1 hc2) hc, fun h => absurd h hN1⟩
    obtain ⟨v7, ht7, hv7⟩ := ht7_ex
    refine ⟨(N : ℤ), if 1 ≤ N then 1 else 0, (N : ℤ), v7, if N < 1 then 1 else 0,
      ht2, ht3, ht6, ht7, htSkip, ?_, ?_, ?_, ?_, ?_⟩
    · split_ifs <;> simp
    · split_ifs <;> omega
    · split_ifs <;> omega
    · intro hv3
      have hN1 : 1 ≤ N := by split_ifs at hv3 <;> omega
      exact ⟨hov, hN1, rfl, rfl, hv7 hN1⟩
    · intro _; exact ⟨rfl, rfl, rfl⟩
  · -- Overflow case: `2^31 - 127 ≤ Lk < 2^31` → `t2 <s 0 < 1` → `t3 = 0`, `tSkip = 1`
    have ht0_eq : ((Lk : ℤ) + 127) % (2 ^ 32 : ℤ) = (Lk : ℤ) + 127 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [ht0_eq] at ht0
    have hts0 : toSigned .w32 ((Lk : ℤ) + 127) = (Lk : ℤ) + 127 - 2 ^ 32 := by
      unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    have hshr31 : evalIntRV rv env M₀ (.app2 (.shr ⟨.s, .w32⟩) t0 (.const 31)) = some (2 ^ 32 - 1) := by
      rw [evalIntRV_shr ht0 (evalIntRV_const _ _ _ 31)]
      simp only [ITy.read, ↓reduceIte, hts0, Width.bits, show min (31 : ℤ).toNat 32 = 31 from rfl, Option.some.injEq]
      have : ((Lk : ℤ) + 127 - 2 ^ 32) / (2 ^ 31 : ℤ) = -1 := by omega
      rw [this]; decide
    have hshr25 : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t0 (.const 31)) (.const 25)) = some 127 := by
      rw [evalIntRV_shr hshr31 (evalIntRV_const _ _ _ 25)]; rfl
    have ht1 : evalIntRV rv env M₀ t1 = some ((Lk : ℤ) + 254) := by
      dsimp only [t1]; rw [evalIntRV_ibin ht0 hshr25 rfl]
      have hts127 : toSigned .w32 (127 : ℤ) = 127 := by decide
      simp only [ITy.read, ↓reduceIte, hts0, hts127, Width.bits, Option.some.injEq]
      have heq : (Lk : ℤ) + 127 - 2 ^ 32 + 127 = ((Lk : ℤ) + 254) + (-1) * 2 ^ 32 := by ring
      rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hts1 : toSigned .w32 ((Lk : ℤ) + 254) = (Lk : ℤ) + 254 - 2 ^ 32 := by
      unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    have hshr7_ex : ∃ q : ℤ, (q = 2 ^ 32 - 2 ^ 24 ∨ q = 2 ^ 32 - 2 ^ 24 + 1) ∧
        evalIntRV rv env M₀ (.app2 (.shr ⟨.s, .w32⟩) t1 (.const 7)) = some q := by
      have hq : ((Lk : ℤ) + 254 - 2 ^ 32) / (2 ^ 7 : ℤ) = -(2 ^ 24 : ℤ) ∨
          ((Lk : ℤ) + 254 - 2 ^ 32) / (2 ^ 7 : ℤ) = -(2 ^ 24 : ℤ) + 1 := by omega
      have hsh := evalIntRV_shr (t := ⟨.s, .w32⟩) ht1 (evalIntRV_const _ _ _ 7)
      simp only [ITy.read, ↓reduceIte, hts1, Width.bits, show min (7 : ℤ).toNat 32 = 7 from rfl] at hsh
      rcases hq with hq | hq
      · rw [hq] at hsh; exact ⟨2 ^ 32 - 2 ^ 24, Or.inl rfl, hsh⟩
      · rw [hq] at hsh; exact ⟨2 ^ 32 - 2 ^ 24 + 1, Or.inr rfl, hsh⟩
    obtain ⟨q, hq_cases, hshr7⟩ := hshr7_ex
    have hsel_ex : ∃ s : ℤ, (s = 4294967295 ∨ s = 0) ∧
        evalIntRV rv env M₀ (.app3 .selp (.app2 (.pbin .and) (.app2 (.setp .lt ⟨.s, .w32⟩) t0 (.const 0))
          (.app2 (.setp .ne ⟨.b, .w32⟩) t0 (.app2 (.ibin .and ⟨.b, .w32⟩) t1 (.const 4294967168)))) (.const 4294967295) (.const 0)) = some s := by
      have ha : evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t1 (.const 4294967168)) = some _ :=
        evalIntRV_ibin ht1 (evalIntRV_const _ _ _ 4294967168) rfl
      have hne := evalIntRV_setp (c := .ne) (t := ⟨.b, .w32⟩) ht0 ha
      have hlt := evalIntRV_setp (c := .lt) (t := ⟨.s, .w32⟩) ht0 (evalIntRV_const _ _ _ 0)
      have hand := evalIntRV_pbin_and hlt hne
      refine ⟨_, ?_, evalIntRV_selp hand (fun _ => evalIntRV_const _ _ _ 4294967295) (fun _ => evalIntRV_const _ _ _ 0)⟩
      split_ifs <;> simp
    obtain ⟨s, hs, hsel⟩ := hsel_ex
    have ht2_ex : ∃ v2 : ℤ, evalIntRV rv env M₀ t2 = some v2 ∧ toSigned .w32 v2 < 1 ∧ 0 ≤ v2 ∧ v2 < 2 ^ 32 := by
      dsimp only [t2]
      have h := evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) hshr7 hsel rfl
      refine ⟨_, h, ?_, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
      rcases hq_cases with rfl | rfl <;> rcases hs with rfl | rfl <;> decide
    obtain ⟨v2, ht2, hv2_lt, hv2_0, hv2_32⟩ := ht2_ex
    have htSkip : evalIntRV rv env M₀ tSkip = some 1 := by
      dsimp only [tSkip]; rw [evalIntRV_setp ht2 (evalIntRV_const _ _ _ 1)]
      have hts1_32 : toSigned .w32 (1 : ℤ) = 1 := by decide
      simp [ITy.read, hts1_32, Cmp.eval, hv2_lt]
    have ht3 : evalIntRV rv env M₀ t3 = some 0 := by
      change evalIntRV rv env M₀ (.app1 .pnot tSkip) = _
      rw [evalIntRV_pnot htSkip]; rfl
    have ht4 : evalIntRV rv env M₀ t4 = some v2 := by
      dsimp only [t4]; rw [evalIntRV_cvt ht2]
      simp only [Width.bits, Bool.false_eq_true, Bool.false_and, ↓reduceIte, Option.some.injEq]
      rw [Int.emod_eq_of_lt hv2_0 hv2_32, Int.emod_eq_of_lt hv2_0 (by omega), Int.emod_eq_of_lt hv2_0 (by omega)]
    have ht5 : ∃ v5, evalIntRV rv env M₀ t5 = some v5 := ⟨_, evalIntRV_ibin ht4 (evalIntRV_const _ _ _ 1) rfl⟩
    obtain ⟨v5, ht5⟩ := ht5
    have ht6 : ∃ v6, evalIntRV rv env M₀ t6 = some v6 := ⟨_, evalIntRV_ibin ht5 (evalIntRV_const _ _ _ 1) rfl⟩
    obtain ⟨v6, ht6⟩ := ht6
    have ht7 : ∃ v7, evalIntRV rv env M₀ t7 = some v7 := by
      have hc1 := evalIntRV_setp (c := .le) (t := ⟨.s, .w64⟩) (evalIntRV_const _ _ _ 1) ht4
      have hts1_64 : toSigned .w64 (1 : ℤ) = 1 := by decide
      have hrem : evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t5 (.const 1)) = some _ :=
        evalIntRV_ibin ht5 (evalIntRV_const _ _ _ 1) (r := (toSigned .w64 v5).tmod 1) (by simp [IBin.eval, ITy.read, hts1_64])
      have hc2 := evalIntRV_setp (c := .eq) (t := ⟨.s, .w64⟩) hrem (evalIntRV_const _ _ _ 0)
      have hmul := evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w64⟩) (evalIntRV_const _ _ _ 1) ht5 rfl
      have hadd := evalIntRV_ibin (op := .add) (t := ⟨.s, .w64⟩) (evalIntRV_const _ _ _ 1) hmul rfl
      have hc3 := evalIntRV_setp (c := .le) (t := ⟨.s, .w64⟩) hadd (evalIntRV_const _ _ _ 4294967295)
      exact ⟨_, evalIntRV_pbin_and (evalIntRV_pbin_and hc1 hc2) hc3⟩
    obtain ⟨v7, ht7⟩ := ht7
    exact ⟨v2, 0, v6, v7, 1, ht2, ht3, ht6, ht7, htSkip, Or.inr rfl, by simp, by simp,
      fun h => absurd h (by decide), fun h => absurd h hov⟩

private theorem evalIntRV_t24 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : ℕ} (htid : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ)) (ht : t < 128) :
    evalIntRV rv env M₀ t24 = some (if t = 0 then 1 else 0) := by
  have ht10 : evalIntRV rv env M₀ t10 = some ((t / 32 : ℕ) : ℤ) := by
    dsimp only [t10]; rw [evalIntRV_shr htid (evalIntRV_const _ _ _ 5)]
    simp only [ITy.read, show (Basic.u = Basic.s) = False from by decide, ↓reduceIte,
      Width.bits, show min (5 : ℤ).toNat 32 = 5 from rfl, Option.some.injEq]
    have : (t : ℤ) / (2 ^ 5 : ℤ) = ((t / 32 : ℕ) : ℤ) := by omega
    rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht11 : evalIntRV rv env M₀ t11 = some (if t / 32 ≠ 0 then 1 else 0) := by
    dsimp only [t11]; rw [evalIntRV_setp ht10 (evalIntRV_const _ _ _ 0)]
    simp only [show (Basic.b = Basic.s) = False from by decide, ↓reduceIte, Cmp.eval, Option.some.injEq]
    by_cases h : t / 32 = 0 <;> simp [h] <;> omega
  have ht12 : evalIntRV rv env M₀ t12 = some (if t / 32 = 0 then 1 else 0) := by
    dsimp only [t12]; rw [evalIntRV_pnot ht11]; split_ifs <;> simp_all
  have hne0 : evalIntRV rv env M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) (.var .tid) (.const 0)) = some (if t ≠ 0 then 1 else 0) := by
    rw [evalIntRV_setp htid (evalIntRV_const _ _ _ 0)]
    simp only [show (Basic.b = Basic.s) = False from by decide, ↓reduceIte, Cmp.eval, Option.some.injEq]
    by_cases h : t = 0 <;> simp [h]
  have heq0 : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.setp .ne ⟨.b, .w32⟩) (.var .tid) (.const 0))) = some (if t = 0 then 1 else 0) := by
    rw [evalIntRV_pnot hne0]; split_ifs <;> simp_all
  dsimp only [t24]; rw [evalIntRV_pbin_and heq0 ht12]
  by_cases h0 : t = 0
  · subst h0; rfl
  · simp [h0]

private theorem evalIntRV_mad3_addr {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {base s0 s1 : ℤ} {b h m : ℕ}
    (hb_b : 0 ≤ base ∧ base < 2 ^ 64) (hs0 : 0 ≤ s0 ∧ s0 < 2 ^ 64) (hs1 : 0 ≤ s1 ∧ s1 < 2 ^ 64)
    (hb : b < 2 ^ 32) (hh : h < 2 ^ 32) (hm : m < 2 ^ 32)
    {offB off0 off1 : Nat}
    (heB : evalIntRV rv env M₀ (.var (.param offB .w64)) = some base)
    (he0 : evalIntRV rv env M₀ (.var (.param off0 .w64)) = some s0)
    (he1 : evalIntRV rv env M₀ (.var (.param off1 .w64)) = some s1)
    (hez : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (b : ℤ))
    (hey : evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some (h : ℤ))
    (hex : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (m : ℤ)) :
    let addrT : SymTerm :=
      .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param offB .w64))
        (.app2 (.shl ⟨.b, .w64⟩)
          (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off0 .w64)) t18
            (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off1 .w64)) t19 t17))
          (.const 2))
    evalIntRV rv env M₀ addrT =
      some ((base + ((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1 + (m : ℤ) * 1) * 4) % (2 ^ 64 : ℤ)) := by
  intro addrT
  have h17 := evalIntRV_cvt_u32_u64 hex hm
  have h18 := evalIntRV_cvt_u32_u64 hez hb
  have h19 := evalIntRV_cvt_u32_u64 hey hh
  set m1 : ℤ := (s1 * (h : ℤ) + (m : ℤ)) % (2 ^ 64 : ℤ)
  set m2 : ℤ := (s0 * (b : ℤ) + m1) % (2 ^ 64 : ℤ)
  set sh : ℤ := (m2 * (2 ^ 2 : ℤ)) % (2 ^ 64 : ℤ)
  have hm1_ev : evalIntRV rv env M₀ (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off1 .w64)) t19 t17) = some m1 :=
    evalIntRV_madLo he1 h19 h17
  have hm2_ev : evalIntRV rv env M₀ (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off0 .w64)) t18
      (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off1 .w64)) t19 t17)) = some m2 :=
    evalIntRV_madLo he0 h18 hm1_ev
  have hsh_ev : evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w64⟩)
      (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off0 .w64)) t18
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off1 .w64)) t19 t17)) (.const 2)) = some sh := by
    rw [evalIntRV_shl hm2_ev (evalIntRV_const _ _ _ 2)]; rfl
  have hadd_ev : evalIntRV rv env M₀ addrT = some ((toSigned .w64 base + toSigned .w64 sh) % (2 ^ 64 : ℤ)) := by
    dsimp only [addrT]; rw [evalIntRV_ibin heB hsh_ev rfl]; rfl
  rw [hadd_ev, Option.some.injEq]
  have hm1_mod : m1 % (2 ^ 64 : ℤ) = ((h : ℤ) * signedBits .w64 s1 + (m : ℤ) * 1) % (2 ^ 64 : ℤ) := by
    rw [show m1 % (2 ^ 64 : ℤ) = (s1 * (h : ℤ) + (m : ℤ)) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
    apply add_mod_eq_of_modEq
    · rw [mul_comm (h : ℤ)]; exact mul_mod_eq_of_modEq (signedBits_w64_mod s1 hs1.1 hs1.2).symm rfl
    · rw [mul_one]
  have hm2_mod : m2 % (2 ^ 64 : ℤ) = ((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1 + (m : ℤ) * 1) % (2 ^ 64 : ℤ) := by
    rw [show m2 % (2 ^ 64 : ℤ) = (s0 * (b : ℤ) + m1) % (2 ^ 64 : ℤ) from Int.emod_emod _ _, add_assoc]
    apply add_mod_eq_of_modEq
    · rw [mul_comm (b : ℤ)]; exact mul_mod_eq_of_modEq (signedBits_w64_mod s0 hs0.1 hs0.2).symm rfl
    · exact hm1_mod
  have hsh_mod : sh % (2 ^ 64 : ℤ) = (((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1 + (m : ℤ) * 1) * 4) % (2 ^ 64 : ℤ) := by
    rw [show sh % (2 ^ 64 : ℤ) = (m2 * 4) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
    exact mul_mod_eq_of_modEq hm2_mod rfl
  exact add_mod_eq_of_modEq (toSigned_w64_mod base) ((toSigned_w64_mod sh).trans hsh_mod)

private theorem evalIntRV_mad4_addr {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {base s0 s1 s2 : ℤ} {b h m r : ℕ}
    (hb_b : 0 ≤ base ∧ base < 2 ^ 64) (hs0 : 0 ≤ s0 ∧ s0 < 2 ^ 64)
    (hs1 : 0 ≤ s1 ∧ s1 < 2 ^ 64) (hs2 : 0 ≤ s2 ∧ s2 < 2 ^ 64)
    (hb : b < 2 ^ 32) (hh : h < 2 ^ 32) (hm : m < 2 ^ 32) (hr : r < 2 ^ 31)
    {offB off0 off1 off2 : Nat} {tCar : SymTerm}
    (heB : evalIntRV rv env M₀ (.var (.param offB .w64)) = some base)
    (he0 : evalIntRV rv env M₀ (.var (.param off0 .w64)) = some s0)
    (he1 : evalIntRV rv env M₀ (.var (.param off1 .w64)) = some s1)
    (he2 : evalIntRV rv env M₀ (.var (.param off2 .w64)) = some s2)
    (hez : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (b : ℤ))
    (hey : evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some (h : ℤ))
    (hex : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (m : ℤ))
    (hcar : evalIntRV rv env M₀ tCar = some (r : ℤ)) :
    let idxT : SymTerm :=
      .app2 (.ibin .add ⟨.s, .w64⟩)
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off2 .w64)) t17
          (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off0 .w64)) t18
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param off1 .w64)) t19)))
        (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
          (.int true .w64) (.int true .w32) .w64 .w32) tCar)
    let addrT : SymTerm :=
      .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param offB .w64))
        (.app2 (.shl ⟨.b, .w64⟩) idxT (.const 2))
    evalIntRV rv env M₀ addrT =
      some ((base + ((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1 +
        (m : ℤ) * signedBits .w64 s2 + (r : ℤ) * 1) * 4) % (2 ^ 64 : ℤ)) := by
  intro idxT addrT
  have h17 := evalIntRV_cvt_u32_u64 hex hm
  have h18 := evalIntRV_cvt_u32_u64 hez hb
  have h19 := evalIntRV_cvt_u32_u64 hey hh
  have hcr := evalIntRV_cvtData_s64_s32 hcar hr
  set v1 : ℤ := (toSigned .w64 s1 * toSigned .w64 (h : ℤ)) % (2 ^ 64 : ℤ)
  set v2 : ℤ := (s0 * (b : ℤ) + v1) % (2 ^ 64 : ℤ)
  set v3 : ℤ := (s2 * (m : ℤ) + v2) % (2 ^ 64 : ℤ)
  set v4 : ℤ := (toSigned .w64 v3 + toSigned .w64 (r : ℤ)) % (2 ^ 64 : ℤ)
  set sh : ℤ := (v4 * (2 ^ 2 : ℤ)) % (2 ^ 64 : ℤ)
  have hv1_ev : evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param off1 .w64)) t19) = some v1 :=
    evalIntRV_ibin he1 h19 rfl
  have hv2_ev : evalIntRV rv env M₀ (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off0 .w64)) t18
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param off1 .w64)) t19)) = some v2 :=
    evalIntRV_madLo he0 h18 hv1_ev
  have hv3_ev : evalIntRV rv env M₀ (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off2 .w64)) t17
      (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param off0 .w64)) t18
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param off1 .w64)) t19))) = some v3 :=
    evalIntRV_madLo he2 h17 hv2_ev
  have hv4_ev : evalIntRV rv env M₀ idxT = some v4 := evalIntRV_ibin hv3_ev hcr rfl
  have hsh_ev : evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w64⟩) idxT (.const 2)) = some sh := by
    rw [evalIntRV_shl hv4_ev (evalIntRV_const _ _ _ 2)]; rfl
  have hadd_ev : evalIntRV rv env M₀ addrT = some ((toSigned .w64 base + toSigned .w64 sh) % (2 ^ 64 : ℤ)) := by
    dsimp only [addrT]; rw [evalIntRV_ibin heB hsh_ev rfl]; rfl
  rw [hadd_ev, Option.some.injEq]
  have hv1_mod : v1 % (2 ^ 64 : ℤ) = ((h : ℤ) * signedBits .w64 s1) % (2 ^ 64 : ℤ) := by
    rw [show v1 % (2 ^ 64 : ℤ) = (toSigned .w64 s1 * toSigned .w64 (h : ℤ)) % (2 ^ 64 : ℤ) from Int.emod_emod _ _, mul_comm (h : ℤ)]
    exact mul_mod_eq_of_modEq ((toSigned_w64_mod s1).trans (signedBits_w64_mod s1 hs1.1 hs1.2).symm) (toSigned_w64_mod _)
  have hv2_mod : v2 % (2 ^ 64 : ℤ) = ((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1) % (2 ^ 64 : ℤ) := by
    rw [show v2 % (2 ^ 64 : ℤ) = (s0 * (b : ℤ) + v1) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
    apply add_mod_eq_of_modEq
    · rw [mul_comm (b : ℤ)]; exact mul_mod_eq_of_modEq (signedBits_w64_mod s0 hs0.1 hs0.2).symm rfl
    · exact hv1_mod
  have hv3_mod : v3 % (2 ^ 64 : ℤ) = ((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1 + (m : ℤ) * signedBits .w64 s2) % (2 ^ 64 : ℤ) := by
    rw [show v3 % (2 ^ 64 : ℤ) = (s2 * (m : ℤ) + v2) % (2 ^ 64 : ℤ) from Int.emod_emod _ _,
        add_comm ((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1)]
    apply add_mod_eq_of_modEq
    · rw [mul_comm (m : ℤ)]; exact mul_mod_eq_of_modEq (signedBits_w64_mod s2 hs2.1 hs2.2).symm rfl
    · exact hv2_mod
  have hv4_mod : v4 % (2 ^ 64 : ℤ) = ((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1 +
      (m : ℤ) * signedBits .w64 s2 + (r : ℤ) * 1) % (2 ^ 64 : ℤ) := by
    rw [show v4 % (2 ^ 64 : ℤ) = (toSigned .w64 v3 + toSigned .w64 (r : ℤ)) % (2 ^ 64 : ℤ) from Int.emod_emod _ _, mul_one]
    exact add_mod_eq_of_modEq ((toSigned_w64_mod v3).trans hv3_mod) (toSigned_w64_mod _)
  have hsh_mod : sh % (2 ^ 64 : ℤ) = (((b : ℤ) * signedBits .w64 s0 + (h : ℤ) * signedBits .w64 s1 +
      (m : ℤ) * signedBits .w64 s2 + (r : ℤ) * 1) * 4) % (2 ^ 64 : ℤ) := by
    rw [show sh % (2 ^ 64 : ℤ) = (v4 * 4) % (2 ^ 64 : ℤ) from Int.emod_emod _ _]
    exact mul_mod_eq_of_modEq hv4_mod rfl
  exact add_mod_eq_of_modEq (toSigned_w64_mod base) ((toSigned_w64_mod sh).trans hsh_mod)

/-! ## 4. Core Structural Theorems (`read_events_land`, `cuts_hold`, `writes_land`, `output_places`, `one_writer`) -/

/-- `read_events_land`: vacuously true (`summary.reads = []`, zero global reads). -/
theorem read_events_land :
    ∀ L M₀ sz s i rv, SafeRun (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ r ∈ summary.reads, summary.ReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv r := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ r hr; cases hr

/-- `cuts_hold`: all 3 assert cut lines (`:249` loop invariant at site 63, `:329` at site 1359,
`:331` at site 1364) hold under `SafeRun` across ALL `sz.Lk < 2^31`. -/
theorem cuts_hold :
    ∀ L M₀ sz s i rv, SafeRun (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro L M₀ sz s i rv hSafe hL _ _ hpre _ cl hcl _
  have F := extract_pre_facts hL hpre
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · -- Cut line 0: site 63 (`:249` loop invariant)
    intro cid t hgrid hruns iter hit
    have hloop63 : summary.loopAt 63 = some { depth := 0, trips := t6, tripsHold := t7, site := 63, entry := t3 } := rfl
    rw [hloop63] at hit ⊢
    have hp180_th : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload180, F.h180_eq]
    obtain ⟨v2, v3, v6, v7, vSkip, ht2, ht3, ht6, ht7, _, hSkip01, hSkip1, hSkip0, hv3_1, _⟩ :=
      evalIntRV_t2_t3_t6_t7 hp180_th F.hLk_lt
    -- `hruns` gives `HoldsInRV rv (threadEnv L cid t) M₀ t29`, whose first conjunct is `t3`
    have ht3_holds : HoldsInRV rv (threadEnv L cid t) M₀ t3 :=
      (holdsInRV_pbin_and_elim hruns).1
    have hv3_eq1 : v3 = 1 := (holdsInRV_iff_evalIntRV ht3).mp ht3_holds
    obtain ⟨hLk_nov, hN_pos, _, hv6_eq, _⟩ := hv3_1 hv3_eq1
    dsimp only [LoopSummary.InIterationRV] at hit
    obtain ⟨n, hn_ev, hiter_lt⟩ := hit
    rw [ht6, Option.some.injEq] at hn_ev; subst hn_ev
    have hiter_le : iter ≤ Tensor.cdiv sz.Lk 128 := by omega
    obtain ⟨c0, c1, hsum, hc0_ev, hc1_ev⟩ := hSafe cid t iter hgrid hiter_le
    have hN_lt : Tensor.cdiv sz.Lk 128 < 2 ^ 24 := by unfold Tensor.cdiv; omega
    dsimp only
    refine ⟨fun h => absurd h (by decide), ?_⟩
    intro h hh; simp only [List.mem_singleton] at hh; subst hh
    set env := LoopSummary.envAt (some { depth := 0, trips := t6, tripsHold := t7, site := 63, entry := t3 }) (threadEnv L cid t) iter
    have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
    have hit_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt]
    have ht22_ev : evalIntRV rv env M₀ t22 = some (c0 : ℤ) := by
      dsimp only [t22]
      exact evalIntRV_carried htid_e hit_e (by simp [hc0_ev])
    have ht20_ev : evalIntRV rv env M₀ t20 = some (c1 : ℤ) := by
      dsimp only [t20]
      exact evalIntRV_carried htid_e hit_e (by simp [hc1_ev])
    have ht30_ev : evalIntRV rv env M₀ t30 = some (c0 : ℤ) := by
      dsimp only [t30]
      have hcmp : evalIntRV rv env M₀ (.app2 (.zcmp .le) (.const 2147483648) t22) = some 0 := by
        rw [evalIntRV_zcmp (evalIntRV_const _ _ _ 2147483648) ht22_ev]
        simp [Cmp.eval]; omega
      rw [evalIntRV_selp hcmp (va := (c0 : ℤ)) (fun h => absurd h (by decide)) (fun _ => ht22_ev)]; rfl
    have ht31_ev : evalIntRV rv env M₀ t31 = some (c1 : ℤ) := by
      dsimp only [t31]
      have hcmp : evalIntRV rv env M₀ (.app2 (.zcmp .le) (.const 2147483648) t20) = some 0 := by
        rw [evalIntRV_zcmp (evalIntRV_const _ _ _ 2147483648) ht20_ev]
        simp [Cmp.eval]; omega
      rw [evalIntRV_selp hcmp (va := (c1 : ℤ)) (fun h => absurd h (by decide)) (fun _ => ht20_ev)]; rfl
    have hc0_nn : evalIntRV rv env M₀ (.app2 (.zcmp .le) (.const 0) t30) = some 1 := by
      rw [evalIntRV_zcmp (evalIntRV_const _ _ _ 0) ht30_ev]; simp [Cmp.eval]
    have hc1_nn : evalIntRV rv env M₀ (.app2 (.zcmp .le) (.const 0) t31) = some 1 := by
      rw [evalIntRV_zcmp (evalIntRV_const _ _ _ 0) ht31_ev]; simp [Cmp.eval]
    have hadd_ev : evalIntRV rv env M₀ (.app2 (.zbin .add .int) t30 t31) = some ((c0 : ℤ) + (c1 : ℤ)) :=
      evalIntRV_zbin_add ht30_ev ht31_ev
    have hle_ev : evalIntRV rv env M₀ (.app2 (.zcmp .le) (.app2 (.zbin .add .int) t30 t31) (.var (.iter 0))) = some 1 := by
      rw [evalIntRV_zcmp hadd_ev hit_e]; simp [Cmp.eval]; omega
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and hc0_nn hc1_nn) hle_ev)).mpr (by decide)
  · -- Cut line 1: site 1359 (`:329` `mask_block_cnt` operand)
    intro cid t hgrid _ iter hit
    have hloop1359 : summary.loopAt 1359 = none := rfl
    rw [hloop1359] at hit ⊢
    cases hit
    have hp180_th : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload180, F.h180_eq]
    obtain ⟨v2, v3, v6, v7, vSkip, _, _, ht6, _, htSkip, hSkip01, hSkip1, hSkip0, hv3_1, _⟩ :=
      evalIntRV_t2_t3_t6_t7 hp180_th F.hLk_lt
    refine ⟨fun _ raw hraw => ?_, fun h hh => by
      simp only [List.mem_singleton] at hh; subst hh
      exact (holdsInRV_iff_evalIntRV (evalIntRV_const _ _ _ 1)).mpr (by decide)⟩
    simp only [List.mem_singleton] at hraw; subst hraw
    rcases hSkip01 with rfl | rfl
    · have hv3_eq1 : v3 = 1 := hSkip0.mp rfl
      obtain ⟨_, _, _, hv6_eq, _⟩ := hv3_1 hv3_eq1
      have h0_grid : InGrid L summary.ntid cid 0 := ⟨hgrid.1, hgrid.2.1, hgrid.2.2.1, by decide⟩
      obtain ⟨c0, c1, hsum, hc0_ev, _⟩ := hSafe cid 0 (Tensor.cdiv sz.Lk 128) h0_grid le_rfl
      have hcar : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.carried 63 3 160) (.const 0) t6) = some (c0 : ℤ) := by
        rw [hv6_eq] at ht6
        exact evalIntRV_carried (evalIntRV_const _ _ _ 0) ht6 hc0_ev
      have hsel := evalIntRV_selp htSkip (a := .const 0) (va := 0) (fun h => absurd h (by decide)) (fun _ => hcar)
      have hN_lt : Tensor.cdiv sz.Lk 128 < 2 ^ 24 := by unfold Tensor.cdiv; omega
      exact ⟨(c0 : ℤ), by simpa [LoopSummary.envAt] using hsel, by omega, by simp [Width.bits]; omega⟩
    · have hsel := evalIntRV_selp htSkip (b := .app2 (.carried 63 3 160) (.const 0) t6) (vb := 0)
        (fun _ => evalIntRV_const _ _ _ 0) (fun h => absurd rfl h)
      exact ⟨0, by simpa [LoopSummary.envAt] using hsel, by decide, by decide⟩
  · -- Cut line 2: site 1364 (`:331` `full_block_cnt` operand)
    intro cid t hgrid _ iter hit
    have hloop1364 : summary.loopAt 1364 = none := rfl
    rw [hloop1364] at hit ⊢
    cases hit
    have hp180_th : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload180, F.h180_eq]
    obtain ⟨v2, v3, v6, v7, vSkip, _, _, ht6, _, htSkip, hSkip01, hSkip1, hSkip0, hv3_1, _⟩ :=
      evalIntRV_t2_t3_t6_t7 hp180_th F.hLk_lt
    refine ⟨fun _ raw hraw => ?_, fun h hh => by
      simp only [List.mem_singleton] at hh; subst hh
      exact (holdsInRV_iff_evalIntRV (evalIntRV_const _ _ _ 1)).mpr (by decide)⟩
    simp only [List.mem_singleton] at hraw; subst hraw
    rcases hSkip01 with rfl | rfl
    · have hv3_eq1 : v3 = 1 := hSkip0.mp rfl
      obtain ⟨_, _, _, hv6_eq, _⟩ := hv3_1 hv3_eq1
      have h0_grid : InGrid L summary.ntid cid 0 := ⟨hgrid.1, hgrid.2.1, hgrid.2.2.1, by decide⟩
      obtain ⟨c0, c1, hsum, _, hc1_ev⟩ := hSafe cid 0 (Tensor.cdiv sz.Lk 128) h0_grid le_rfl
      have hcar : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.carried 63 3 161) (.const 0) t6) = some (c1 : ℤ) := by
        rw [hv6_eq] at ht6
        exact evalIntRV_carried (evalIntRV_const _ _ _ 0) ht6 hc1_ev
      have hsel := evalIntRV_selp htSkip (a := .const 0) (va := 0) (fun h => absurd h (by decide)) (fun _ => hcar)
      have hN_lt : Tensor.cdiv sz.Lk 128 < 2 ^ 24 := by unfold Tensor.cdiv; omega
      exact ⟨(c1 : ℤ), by simpa [LoopSummary.envAt] using hsel, by omega, by simp [Width.bits]; omega⟩
    · have hsel := evalIntRV_selp htSkip (b := .app2 (.carried 63 3 161) (.const 0) t6) (vb := 0)
        (fun _ => evalIntRV_const _ _ _ 0) (fun h => absurd rfl h)
      exact ⟨0, by simpa [LoopSummary.envAt] using hsel, by decide, by decide⟩

/-! ## 5. `writes_land`, `output_places`, and `one_writer` -/

private theorem write_noPadding :
    ∀ w ∈ summary.writes,
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
        (i : (memSpec (𝕜 := 𝕜)).In sz) (rv : RunVal 𝕜),
        SafeRun (𝕜 := 𝕜) L M₀ sz rv →
        summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
        (memSpec (𝕜 := 𝕜)).Specialized L →
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        summary.CutValSatisfiesRV L M₀ rv →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
        ∀ o, layout.outputs[w.elem.view]? = some o →
        ∀ (cid : Dim3) (t iter : Nat), InGrid L summary.ntid cid t →
        LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter →
        HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard →
        ∀ idx, w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx →
        ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s i rv hSafe hL _ _ hpre _ layout hlay o ho cid t iter hgrid hit hguard idx hidx
  have F := extract_pre_facts hL hpre
  dsimp only [MemSpec.of, memSpec, BlockSparsityKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have hcx_lt : cid.x < Tensor.cdiv sz.Lq 128 := by have := hgrid.1; rwa [F.hgx] at this
  have hcy_lt : cid.y < sz.H := by have := hgrid.2.1; rwa [F.hgy] at this
  have hcz_lt : cid.z < sz.B := by have := hgrid.2.2.1; rwa [F.hgz] at this
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · -- Write 0: site 1346 (`full_block_idx`, view 3)
    dsimp only at ho; injection ho with ho_eq; subst ho_eq
    set env := LoopSummary.envAt (some { depth := 0, trips := t6, tripsHold := t7, site := 63, entry := t3 }) (threadEnv L cid t) iter
    have hp180_th : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload180, F.h180_eq]
    have hp180_e : evalIntRV rv env M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload180, F.h180_eq]
    obtain ⟨_, v3_e, _, _, _, _, ht3_e, _, _, _, _, _, _, hv3_1_e, _⟩ := evalIntRV_t2_t3_t6_t7 hp180_e F.hLk_lt
    obtain ⟨_, _, v6_th, _, _, _, _, ht6_th, _, _, _, _, _, _, hv_nov_th⟩ := evalIntRV_t2_t3_t6_t7 hp180_th F.hLk_lt
    have hv3_eq1 : v3_e = 1 := (holdsInRV_iff_evalIntRV ht3_e).mp (holdsInRV_pbin_and_elim hguard).1
    obtain ⟨hLk_nov, _, _, _, _⟩ := hv3_1_e hv3_eq1
    obtain ⟨_, hv6_th_eq, _⟩ := hv_nov_th hLk_nov
    obtain ⟨n, hn_ev, hiter_lt⟩ := hit
    rw [ht6_th, Option.some.injEq] at hn_ev; subst hn_ev
    have hiter_lt_N : iter < Tensor.cdiv sz.Lk 128 := by omega
    obtain ⟨c0, c1, hsum, _, hc1_ev⟩ := hSafe cid t iter hgrid (by omega)
    have hN_lt : Tensor.cdiv sz.Lk 128 < 2 ^ 24 := by unfold Tensor.cdiv; omega
    have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
    have hit_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt]
    have ht20_e : evalIntRV rv env M₀ t20 = some (c1 : ℤ) := by
      dsimp only [t20]; exact evalIntRV_carried htid_e hit_e (by simp [hc1_ev])
    have hcvt : evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t20) = some (c1 : ℤ) :=
      evalIntRV_cvt_s32_u64 ht20_e (by omega)
    have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
    have hcy_e : evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
    have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
    have hidx_eq : idx = [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ), (c1 : ℤ)] := by
      unfold ViewElem.indicesAtRV at hidx
      simp only [List.mapM_cons, List.mapM_nil, bind, hcz_e, hcy_e, hcx_e, hcvt,
        Option.bind_some, pure, Option.some.injEq] at hidx
      exact hidx.symm
    subst hidx_eq
    refine ⟨0, by decide, ?_⟩
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim,
      Spec.HasShape.shape_scalar, Spec.Shape.InShape, bumpLast, add_zero, F.htileM, F.htileN]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · -- Write 1: site 1337 (`mask_block_idx`, view 2)
    dsimp only at ho; injection ho with ho_eq; subst ho_eq
    set env := LoopSummary.envAt (some { depth := 0, trips := t6, tripsHold := t7, site := 63, entry := t3 }) (threadEnv L cid t) iter
    have hp180_th : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload180, F.h180_eq]
    have hp180_e : evalIntRV rv env M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload180, F.h180_eq]
    obtain ⟨_, v3_e, _, _, _, _, ht3_e, _, _, _, _, _, _, hv3_1_e, _⟩ := evalIntRV_t2_t3_t6_t7 hp180_e F.hLk_lt
    obtain ⟨_, _, v6_th, _, _, _, _, ht6_th, _, _, _, _, _, _, hv_nov_th⟩ := evalIntRV_t2_t3_t6_t7 hp180_th F.hLk_lt
    have hv3_eq1 : v3_e = 1 := (holdsInRV_iff_evalIntRV ht3_e).mp (holdsInRV_pbin_and_elim hguard).1
    obtain ⟨hLk_nov, _, _, _, _⟩ := hv3_1_e hv3_eq1
    obtain ⟨_, hv6_th_eq, _⟩ := hv_nov_th hLk_nov
    obtain ⟨n, hn_ev, hiter_lt⟩ := hit
    rw [ht6_th, Option.some.injEq] at hn_ev; subst hn_ev
    have hiter_lt_N : iter < Tensor.cdiv sz.Lk 128 := by omega
    obtain ⟨c0, c1, hsum, hc0_ev, _⟩ := hSafe cid t iter hgrid (by omega)
    have hN_lt : Tensor.cdiv sz.Lk 128 < 2 ^ 24 := by unfold Tensor.cdiv; omega
    have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
    have hit_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt]
    have ht22_e : evalIntRV rv env M₀ t22 = some (c0 : ℤ) := by
      dsimp only [t22]; exact evalIntRV_carried htid_e hit_e (by simp [hc0_ev])
    have hcvt : evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t22) = some (c0 : ℤ) :=
      evalIntRV_cvt_s32_u64 ht22_e (by omega)
    have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
    have hcy_e : evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
    have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
    have hidx_eq : idx = [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ), (c0 : ℤ)] := by
      unfold ViewElem.indicesAtRV at hidx
      simp only [List.mapM_cons, List.mapM_nil, bind, hcz_e, hcy_e, hcx_e, hcvt,
        Option.bind_some, pure, Option.some.injEq] at hidx
      exact hidx.symm
    subst hidx_eq
    refine ⟨0, by decide, ?_⟩
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim,
      Spec.HasShape.shape_scalar, Spec.Shape.InShape, bumpLast, add_zero, F.htileM, F.htileN]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · -- Write 2: site 1359 (`mask_block_cnt`, view 0)
    dsimp only at ho; injection ho with ho_eq; subst ho_eq
    cases hit
    have hcz_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hcy_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hcx_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hidx_eq : idx = [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ)] := by
      unfold ViewElem.indicesAtRV at hidx
      simp only [LoopSummary.envAt, List.mapM_cons, List.mapM_nil, bind, hcz_e, hcy_e, hcx_e,
        Option.bind_some, pure, Option.some.injEq] at hidx
      exact hidx.symm
    subst hidx_eq
    refine ⟨0, by decide, ?_⟩
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim,
      Spec.HasShape.shape_scalar, Spec.Shape.InShape, bumpLast, add_zero, F.htileM]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · -- Write 3: site 1364 (`full_block_cnt`, view 1)
    dsimp only at ho; injection ho with ho_eq; subst ho_eq
    cases hit
    have hcz_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hcy_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hcx_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hidx_eq : idx = [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ)] := by
      unfold ViewElem.indicesAtRV at hidx
      simp only [LoopSummary.envAt, List.mapM_cons, List.mapM_nil, bind, hcz_e, hcy_e, hcx_e,
        Option.bind_some, pure, Option.some.injEq] at hidx
      exact hidx.symm
    subst hidx_eq
    refine ⟨0, by decide, ?_⟩
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim,
      Spec.HasShape.shape_scalar, Spec.Shape.InShape, bumpLast, add_zero, F.htileM]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩

/-- `writes_land`: every guarded write event in `summary.writes` lands on an in-shape output view
element (zero padding) with exact modular 64-bit address match across ALL `sz.Lk < 2^31`. -/
theorem writes_land :
    ∀ L M₀ sz s i rv, SafeRun (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ w ∈ summary.writes, summary.WriteEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv w := by
  intro L M₀ sz s i rv hSafe hL _ _ hpre _ w hw cid t hgrid
  have F := extract_pre_facts hL hpre
  have hcx_lt : cid.x < Tensor.cdiv sz.Lq 128 := by have := hgrid.1; rwa [F.hgx] at this
  have hcy_lt : cid.y < sz.H := by have := hgrid.2.1; rwa [F.hgy] at this
  have hcz_lt : cid.z < sz.B := by have := hgrid.2.2.1; rwa [F.hgz] at this
  have hcx_lt32 : cid.x < 2 ^ 32 := by have := F.hM_lt; omega
  have hcy_lt32 : cid.y < 2 ^ 32 := by have := F.hH_lt; omega
  have hcz_lt32 : cid.z < 2 ^ 32 := by have := F.hB_lt; omega
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · -- Write 0: site 1346 (`full_block_idx`, view 3)
    have hp180_th : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload180, F.h180_eq]
    obtain ⟨_, v3_th, v6_th, v7_th, _, _, ht3_th, ht6_th, ht7_th, _, _, _, _, hv3_1_th, hv_nov_th⟩ :=
      evalIntRV_t2_t3_t6_t7 hp180_th F.hLk_lt
    refine ⟨?_, ?_⟩
    · intro hentry
      have hv3_eq1 : v3_th = 1 := (holdsInRV_iff_evalIntRV ht3_th).mp hentry
      obtain ⟨_, _, _, _, hv7_eq1⟩ := hv3_1_th hv3_eq1
      exact (holdsInRV_iff_evalIntRV ht7_th).mpr hv7_eq1
    · intro iter hit; dsimp only; intro hguard layout hlay
      dsimp only [MemSpec.of, memSpec, BlockSparsityKernel_spec] at hlay
      injection hlay with hlay_eq; subst hlay_eq
      set env := LoopSummary.envAt (some { depth := 0, trips := t6, tripsHold := t7, site := 63, entry := t3 }) (threadEnv L cid t) iter
      have hp180_e : evalIntRV rv env M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload180, F.h180_eq]
      obtain ⟨_, v3_e, _, _, _, _, ht3_e, _, _, _, _, _, _, hv3_1_e, _⟩ := evalIntRV_t2_t3_t6_t7 hp180_e F.hLk_lt
      have hv3_eq1 : v3_e = 1 := (holdsInRV_iff_evalIntRV ht3_e).mp (holdsInRV_pbin_and_elim hguard).1
      obtain ⟨hLk_nov, _, _, _, _⟩ := hv3_1_e hv3_eq1
      obtain ⟨_, hv6_th_eq, _⟩ := hv_nov_th hLk_nov
      obtain ⟨n, hn_ev, hiter_lt⟩ := hit
      rw [ht6_th, Option.some.injEq] at hn_ev; subst hn_ev
      have hiter_lt_N : iter < Tensor.cdiv sz.Lk 128 := by omega
      obtain ⟨c0, c1, hsum, _, hc1_ev⟩ := hSafe cid t iter hgrid (by omega)
      have hN_lt : Tensor.cdiv sz.Lk 128 < 2 ^ 24 := by unfold Tensor.cdiv; omega
      have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
      have hit_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt]
      have ht20_e : evalIntRV rv env M₀ t20 = some (c1 : ℤ) := by
        dsimp only [t20]; exact evalIntRV_carried htid_e hit_e (by simp [hc1_ev])
      have hcvt : evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t20) = some (c1 : ℤ) :=
        evalIntRV_cvt_s32_u64 ht20_e (by omega)
      have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
      have hcy_e : evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
      have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
      have hp128 : evalIntRV rv env M₀ (.var (.param 128 .w64)) = some (paramInt L 128 .w64) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload128]
      have hp152 : evalIntRV rv env M₀ (.var (.param 152 .w64)) = some (paramInt L 152 .w64) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload152]
      have hp160 : evalIntRV rv env M₀ (.var (.param 160 .w64)) = some (paramInt L 160 .w64) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload160]
      have hp168 : evalIntRV rv env M₀ (.var (.param 168 .w64)) = some (paramInt L 168 .w64) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload168]
      have haddr := evalIntRV_mad4_addr F.h128_b F.h152_b F.h160_b F.h168_b
        hcz_lt32 hcy_lt32 hcx_lt32 (by omega) hp128 hp152 hp160 hp168 hcz_e hcy_e hcx_e ht20_e
      refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ), (c1 : ℤ)], ?_,
        fullIdxAddrZ L cid.z cid.y cid.x c1 % 2 ^ 64, ?_, by decide, by decide, Or.inl ?_⟩
      · unfold ViewElem.indicesAtRV
        simp only [List.mapM_cons, List.mapM_nil, bind, hcz_e, hcy_e, hcx_e, hcvt, Option.bind_some, pure]
      · exact haddr
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        refine ⟨?_, ?_⟩
        · simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim,
            Spec.HasShape.shape_scalar, Spec.Shape.InShape, bumpLast, add_zero, F.htileM, F.htileN]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
        · intro e he
          obtain ⟨eb, eh, em, er, ⟨⟩⟩ := e
          change [(eb.val : ℤ), (eh.val : ℤ), (em.val : ℤ), (er.val : ℤ)] =
            [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ), (c1 : ℤ)] at he
          simp only [List.cons.injEq, and_true, Nat.cast_inj] at he
          obtain ⟨heb, heh, hem, her⟩ := he
          refine ⟨fullIdxAddrZ L eb.val eh.val em.val er.val, .int .w32 true, .w32,
            eval_fullIdx_addr F eb.val eh.val em.val er.val, rfl, rfl,
            by rw [heb, heh, hem, her]; simp, Or.inl rfl⟩
  · -- Write 1: site 1337 (`mask_block_idx`, view 2)
    have hp180_th : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload180, F.h180_eq]
    obtain ⟨_, v3_th, v6_th, v7_th, _, _, ht3_th, ht6_th, ht7_th, _, _, _, _, hv3_1_th, hv_nov_th⟩ :=
      evalIntRV_t2_t3_t6_t7 hp180_th F.hLk_lt
    refine ⟨?_, ?_⟩
    · intro hentry
      have hv3_eq1 : v3_th = 1 := (holdsInRV_iff_evalIntRV ht3_th).mp hentry
      obtain ⟨_, _, _, _, hv7_eq1⟩ := hv3_1_th hv3_eq1
      exact (holdsInRV_iff_evalIntRV ht7_th).mpr hv7_eq1
    · intro iter hit; dsimp only; intro hguard layout hlay
      dsimp only [MemSpec.of, memSpec, BlockSparsityKernel_spec] at hlay
      injection hlay with hlay_eq; subst hlay_eq
      set env := LoopSummary.envAt (some { depth := 0, trips := t6, tripsHold := t7, site := 63, entry := t3 }) (threadEnv L cid t) iter
      have hp180_e : evalIntRV rv env M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload180, F.h180_eq]
      obtain ⟨_, v3_e, _, _, _, _, ht3_e, _, _, _, _, _, _, hv3_1_e, _⟩ := evalIntRV_t2_t3_t6_t7 hp180_e F.hLk_lt
      have hv3_eq1 : v3_e = 1 := (holdsInRV_iff_evalIntRV ht3_e).mp (holdsInRV_pbin_and_elim hguard).1
      obtain ⟨hLk_nov, _, _, _, _⟩ := hv3_1_e hv3_eq1
      obtain ⟨_, hv6_th_eq, _⟩ := hv_nov_th hLk_nov
      obtain ⟨n, hn_ev, hiter_lt⟩ := hit
      rw [ht6_th, Option.some.injEq] at hn_ev; subst hn_ev
      have hiter_lt_N : iter < Tensor.cdiv sz.Lk 128 := by omega
      obtain ⟨c0, c1, hsum, hc0_ev, _⟩ := hSafe cid t iter hgrid (by omega)
      have hN_lt : Tensor.cdiv sz.Lk 128 < 2 ^ 24 := by unfold Tensor.cdiv; omega
      have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
      have hit_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt]
      have ht22_e : evalIntRV rv env M₀ t22 = some (c0 : ℤ) := by
        dsimp only [t22]; exact evalIntRV_carried htid_e hit_e (by simp [hc0_ev])
      have hcvt : evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t22) = some (c0 : ℤ) :=
        evalIntRV_cvt_s32_u64 ht22_e (by omega)
      have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
      have hcy_e : evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
      have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
      have hp40 : evalIntRV rv env M₀ (.var (.param 40 .w64)) = some (paramInt L 40 .w64) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload40]
      have hp64 : evalIntRV rv env M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload64]
      have hp72 : evalIntRV rv env M₀ (.var (.param 72 .w64)) = some (paramInt L 72 .w64) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload72]
      have hp80 : evalIntRV rv env M₀ (.var (.param 80 .w64)) = some (paramInt L 80 .w64) := by
        apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload80]
      have haddr := evalIntRV_mad4_addr F.h40_b F.h64_b F.h72_b F.h80_b
        hcz_lt32 hcy_lt32 hcx_lt32 (by omega) hp40 hp64 hp72 hp80 hcz_e hcy_e hcx_e ht22_e
      refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ), (c0 : ℤ)], ?_,
        maskIdxAddrZ L cid.z cid.y cid.x c0 % 2 ^ 64, ?_, by decide, by decide, Or.inl ?_⟩
      · unfold ViewElem.indicesAtRV
        simp only [List.mapM_cons, List.mapM_nil, bind, hcz_e, hcy_e, hcx_e, hcvt, Option.bind_some, pure]
      · exact haddr
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        refine ⟨?_, ?_⟩
        · simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim,
            Spec.HasShape.shape_scalar, Spec.Shape.InShape, bumpLast, add_zero, F.htileM, F.htileN]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
        · intro e he
          obtain ⟨eb, eh, em, er, ⟨⟩⟩ := e
          change [(eb.val : ℤ), (eh.val : ℤ), (em.val : ℤ), (er.val : ℤ)] =
            [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ), (c0 : ℤ)] at he
          simp only [List.cons.injEq, and_true, Nat.cast_inj] at he
          obtain ⟨heb, heh, hem, her⟩ := he
          refine ⟨maskIdxAddrZ L eb.val eh.val em.val er.val, .int .w32 true, .w32,
            eval_maskIdx_addr F eb.val eh.val em.val er.val, rfl, rfl,
            by rw [heb, heh, hem, her]; simp, Or.inl rfl⟩
  · -- Write 2: site 1359 (`mask_block_cnt`, view 0)
    refine ⟨trivial, ?_⟩
    intro iter hit; dsimp only; intro _ layout hlay
    cases hit
    dsimp only [MemSpec.of, memSpec, BlockSparsityKernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have hcz_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hcy_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hcx_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hp0 : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload0]
    have hp24 : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 24 .w64)) = some (paramInt L 24 .w64) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload24]
    have hp32 : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 32 .w64)) = some (paramInt L 32 .w64) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload32]
    have haddr := evalIntRV_mad3_addr F.h0_b F.h24_b F.h32_b
      hcz_lt32 hcy_lt32 hcx_lt32 hp0 hp24 hp32 hcz_e hcy_e hcx_e
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ)], ?_,
      maskCntAddrZ L cid.z cid.y cid.x % 2 ^ 64, ?_, by decide, by decide, Or.inl ?_⟩
    · unfold ViewElem.indicesAtRV
      simp only [LoopSummary.envAt, List.mapM_cons, List.mapM_nil, bind, hcz_e, hcy_e, hcx_e,
        Option.bind_some, pure]
    · exact haddr
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨?_, ?_⟩
      · simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim,
          Spec.HasShape.shape_scalar, Spec.Shape.InShape, bumpLast, add_zero, F.htileM]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
      · intro e he
        obtain ⟨eb, eh, em, ⟨⟩⟩ := e
        change [(eb.val : ℤ), (eh.val : ℤ), (em.val : ℤ)] = [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ)] at he
        simp only [List.cons.injEq, and_true, Nat.cast_inj] at he
        obtain ⟨heb, heh, hem⟩ := he
        refine ⟨maskCntAddrZ L eb.val eh.val em.val, .int .w32 true, .w32,
          eval_maskCnt_addr F eb.val eh.val em.val, rfl, rfl,
          by rw [heb, heh, hem]; simp, Or.inl rfl⟩
  · -- Write 3: site 1364 (`full_block_cnt`, view 1)
    refine ⟨trivial, ?_⟩
    intro iter hit; dsimp only; intro _ layout hlay
    cases hit
    dsimp only [MemSpec.of, memSpec, BlockSparsityKernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have hcz_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hcy_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hcx_e : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
    have hp88 : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 88 .w64)) = some (paramInt L 88 .w64) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload88]
    have hp112 : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 112 .w64)) = some (paramInt L 112 .w64) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload112]
    have hp120 : evalIntRV rv (threadEnv L cid t) M₀ (.var (.param 120 .w64)) = some (paramInt L 120 .w64) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload120]
    have haddr := evalIntRV_mad3_addr F.h88_b F.h112_b F.h120_b
      hcz_lt32 hcy_lt32 hcx_lt32 hp88 hp112 hp120 hcz_e hcy_e hcx_e
    refine ⟨_, rfl, _, rfl, [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ)], ?_,
      fullCntAddrZ L cid.z cid.y cid.x % 2 ^ 64, ?_, by decide, by decide, Or.inl ?_⟩
    · unfold ViewElem.indicesAtRV
      simp only [LoopSummary.envAt, List.mapM_cons, List.mapM_nil, bind, hcz_e, hcy_e, hcx_e,
        Option.bind_some, pure]
    · exact haddr
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨?_, ?_⟩
      · simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim,
          Spec.HasShape.shape_scalar, Spec.Shape.InShape, bumpLast, add_zero, F.htileM]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
      · intro e he
        obtain ⟨eb, eh, em, ⟨⟩⟩ := e
        change [(eb.val : ℤ), (eh.val : ℤ), (em.val : ℤ)] = [(cid.z : ℤ), (cid.y : ℤ), (cid.x : ℤ)] at he
        simp only [List.cons.injEq, and_true, Nat.cast_inj] at he
        obtain ⟨heb, heh, hem⟩ := he
        refine ⟨fullCntAddrZ L eb.val eh.val em.val, .int .w32 true, .w32,
          eval_fullCnt_addr F eb.val eh.val em.val, rfl, rfl,
          by rw [heb, heh, hem]; simp, Or.inl rfl⟩

/-- `output_places`: output layout addresses are invariant across the kernel execution. -/
theorem output_places :
    ∀ L M₀ M₁ sz s i rv, SafeRun (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      summary.WritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv →
      CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ →
      summary.PreservesUnwrittenRV L M₀ M₁ rv →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
        ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
          ∀ idx : view.shape.Index,
            eval binding params L M₁ (view.var[idx] + f_layout[idx]) =
              eval binding params L M₀ (view.var[idx] + f_layout[idx]) :=
  summary.outputPlacesRV_of_noPadding (S := memSpec (𝕜 := 𝕜)) write_noPadding

/-- `one_writer`: any two overlapping writes address the exact same 4-byte output element. -/
theorem one_writer :
    ∀ L M₀ sz s i rv, SafeRun (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      summary.WritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv →
      ∀ w₁ ∈ summary.writes, summary.OneWriterWithRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv w₁ := by
  refine summary.oneWriterRV_of_aligned_noPadding (S := memSpec (𝕜 := 𝕜))
    (fun _ => ⟨_, rfl⟩) write_noPadding ?_
  intro w₁ hw₁ w₂ hw₂ hview
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
  rcases hw₁ with rfl | rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl | rfl
  all_goals try cases hview
  all_goals refine ⟨rfl, rfl, fun L M₀ sz s i rv _ _ _ _ _ _ cid t iter idx _ _ _ hidx => ⟨?_, one_dvd _⟩⟩
  all_goals
    unfold ViewElem.indicesAtRV at hidx
    cases idx with
    | nil => simp [List.mapM_cons, bind, Option.bind_eq_some_iff] at hidx
    | cons _ _ => exact List.cons_ne_nil _ _

/-! ## 6. `elements_written` on Full Views (`0`, `1`) & Partial-State Analysis on State Views (`2`, `3`) -/

private theorem evalIntRV_mul4_div4 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {k : Nat} {x : ℕ} (hx : x < 2 ^ 31)
    (he : evalIntRV rv env M₀ (.var (.outIndex k)) = some (x : ℤ)) :
    evalIntRV rv env M₀
      (.app2 (.ibin .div ⟨.u, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex k)) (.const 4))
        (.const 4)) = some (x : ℤ) := by
  have hts_x : toSigned .w64 (x : ℤ) = (x : ℤ) := by unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  have hts_4 : toSigned .w64 (4 : ℤ) = 4 := by decide
  have hmul : evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex k)) (.const 4)) = some ((x : ℤ) * 4) := by
    rw [evalIntRV_ibin he (evalIntRV_const _ _ _ 4) rfl]
    simp only [ITy.read, ↓reduceIte, hts_x, hts_4, Width.bits, Option.some.injEq]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [evalIntRV_ibin hmul (evalIntRV_const _ _ _ 4) (r := ((x : ℤ) * 4) / 4) (by simp [IBin.eval, ITy.read])]
  simp only [Width.bits, Option.some.injEq]
  have hdiv : ((x : ℤ) * 4) / 4 = (x : ℤ) := by omega
  rw [hdiv]; exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Unconditional `elements_written` for non-state output views `0` (`mask_block_cnt`) and `1`
(`full_block_cnt`): every output element `(b, h, qb)` is written by CTA `(qb, h, b)`, thread `0`. -/
theorem elements_written_nonstate :
    ∀ k : Nat, k ∉ stateViews.outputs → summary.isAtomicAccumView k = false →
      ∀ L M₀ sz s i rv,
        summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
        (memSpec (𝕜 := 𝕜)).Specialized L →
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        summary.CutValSatisfiesRV L M₀ rv →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
        ∀ view, layout.outputs[k]? = some view →
          ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = k ∧ ∃ cid t iter,
            w.writerAtRV L M₀ rv idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
            LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
            HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
            runPos idx.toInts w.span < w.span ∧
            (w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀).map
              (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro k hk_ns _ L M₀ sz s i rv hL _ _ hpre _ layout hlay view hview idx
  have F := extract_pre_facts hL hpre
  dsimp only [MemSpec.of, memSpec, BlockSparsityKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rcases k with _ | _ | _ | _ | k'
  · -- k = 0: `mask_block_cnt` (write 2, site 1359)
    dsimp only at hview; injection hview with hv_eq; subst hv_eq
    obtain ⟨b, h, qb, ⟨⟩⟩ := idx
    have hb_lt : b.val < 2 ^ 31 := lt_trans b.isLt F.hB_lt
    have hh_lt : h.val < 2 ^ 31 := lt_trans h.isLt F.hH_lt
    have hqb_m : qb.val < Tensor.cdiv sz.Lq 128 := by simpa [F.htileM] using qb.isLt
    have hqb_lt : qb.val < 2 ^ 31 := lt_trans hqb_m F.hM_lt
    have h0_e : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ (.var (.outIndex 0)) = some (b.val : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, atIndices]
    have h1_e : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ (.var (.outIndex 1)) = some (h.val : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, atIndices]
    have h2_e : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ (.var (.outIndex 2)) = some (qb.val : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, atIndices]
    have htO0 : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ tOut0 = some (b.val : ℤ) :=
      evalIntRV_mul4_div4 hb_lt h0_e
    have htO1 : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ tOut1 = some (h.val : ℤ) :=
      evalIntRV_mul4_div4 hh_lt h1_e
    have htO2 : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ tOut2 = some (qb.val : ℤ) :=
      evalIntRV_mul4_div4 hqb_lt h2_e
    refine ⟨summary.writes[2], by simp [summary], rfl, ⟨qb.val, h.val, b.val⟩, 0, 0, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · change summary.writes[2].writerAtRV L M₀ rv [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)] = _
      unfold WriteEventSummary.writerAtRV
      simp only [summary, List.getElem_cons_succ, List.getElem_cons_zero,
        List.lookup, show (Var.sreg SReg.ctaidX == Var.sreg SReg.ctaidZ) = false by decide,
        show (Var.sreg SReg.ctaidX == Var.sreg SReg.ctaidX) = true by decide,
        show (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidZ) = false by decide,
        show (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidX) = false by decide,
        show (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidY) = true by decide,
        show (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidZ) = true by decide,
        htO0, htO1, htO2, evalIntRV_const, Option.map_some, Int.toNat_natCast,
        bind, Option.bind_some, pure]
      rfl
    · exact ⟨by dsimp; rw [F.hgx]; exact hqb_m,
             by dsimp; rw [F.hgy]; exact h.isLt,
             by dsimp; rw [F.hgz]; exact b.isLt, by decide⟩
    · have htid0 : evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var .tid) = some 0 := by
        apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
      have ht24 := evalIntRV_t24 htid0 (by decide)
      exact (holdsInRV_iff_evalIntRV ht24).mpr (by decide)
    · change runPos [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)] 1 < 1
      simp [runPos]
    · have hcz : evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidZ)) = some (b.val : ℤ) := by
        apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
      have hcy : evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidY)) = some (h.val : ℤ) := by
        apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
      have hcx : evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidX)) = some (qb.val : ℤ) := by
        apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
      have hinds : summary.writes[2].elem.indicesAtRV rv (LoopSummary.envAt summary.writes[2].loop (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) 0) M₀ =
          some [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)] := by
        dsimp only [summary, ViewElem.indicesAtRV, LoopSummary.envAt, List.getElem_cons_succ, List.getElem_cons_zero]
        change ((evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidZ))).bind fun x =>
          (evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidY))).bind fun y =>
            (evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidX))).bind fun z =>
              some [x, y, z]) = _
        rw [hcz, hcy, hcx]; rfl
      change Option.map (bumpLast · (runPos [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)] 1))
        (summary.writes[2].elem.indicesAtRV rv (LoopSummary.envAt summary.writes[2].loop (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) 0) M₀) =
        some [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]
      rw [hinds]; simp [runPos, bumpLast]
  · -- k = 1: `full_block_cnt` (write 3, site 1364)
    dsimp only at hview; injection hview with hv_eq; subst hv_eq
    obtain ⟨b, h, qb, ⟨⟩⟩ := idx
    have hb_lt : b.val < 2 ^ 31 := lt_trans b.isLt F.hB_lt
    have hh_lt : h.val < 2 ^ 31 := lt_trans h.isLt F.hH_lt
    have hqb_m : qb.val < Tensor.cdiv sz.Lq 128 := by simpa [F.htileM] using qb.isLt
    have hqb_lt : qb.val < 2 ^ 31 := lt_trans hqb_m F.hM_lt
    have h0_e : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ (.var (.outIndex 0)) = some (b.val : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, atIndices]
    have h1_e : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ (.var (.outIndex 1)) = some (h.val : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, atIndices]
    have h2_e : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ (.var (.outIndex 2)) = some (qb.val : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, atIndices]
    have htO0 : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ tOut0 = some (b.val : ℤ) :=
      evalIntRV_mul4_div4 hb_lt h0_e
    have htO1 : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ tOut1 = some (h.val : ℤ) :=
      evalIntRV_mul4_div4 hh_lt h1_e
    have htO2 : evalIntRV rv (atIndices (launchEnv L) [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]) M₀ tOut2 = some (qb.val : ℤ) :=
      evalIntRV_mul4_div4 hqb_lt h2_e
    refine ⟨summary.writes[3], by simp [summary], rfl, ⟨qb.val, h.val, b.val⟩, 0, 0, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · change summary.writes[3].writerAtRV L M₀ rv [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)] = _
      unfold WriteEventSummary.writerAtRV
      simp only [summary, List.getElem_cons_succ, List.getElem_cons_zero,
        List.lookup, show (Var.sreg SReg.ctaidX == Var.sreg SReg.ctaidX) = true by decide,
        show (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidX) = false by decide,
        show (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidY) = true by decide,
        show (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidX) = false by decide,
        show (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidY) = false by decide,
        show (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidZ) = true by decide,
        htO0, htO1, htO2, evalIntRV_const, Option.map_some, Int.toNat_natCast,
        bind, Option.bind_some, pure]
      rfl
    · exact ⟨by dsimp; rw [F.hgx]; exact hqb_m,
             by dsimp; rw [F.hgy]; exact h.isLt,
             by dsimp; rw [F.hgz]; exact b.isLt, by decide⟩
    · have htid0 : evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var .tid) = some 0 := by
        apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
      have ht24 := evalIntRV_t24 htid0 (by decide)
      exact (holdsInRV_iff_evalIntRV ht24).mpr (by decide)
    · change runPos [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)] 1 < 1
      simp [runPos]
    · have hcz : evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidZ)) = some (b.val : ℤ) := by
        apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
      have hcy : evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidY)) = some (h.val : ℤ) := by
        apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
      have hcx : evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidX)) = some (qb.val : ℤ) := by
        apply evalIntRV_var_eq; simp [withRunVal, threadEnv]
      have hinds : summary.writes[3].elem.indicesAtRV rv (LoopSummary.envAt summary.writes[3].loop (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) 0) M₀ =
          some [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)] := by
        dsimp only [summary, ViewElem.indicesAtRV, LoopSummary.envAt, List.getElem_cons_succ, List.getElem_cons_zero]
        change ((evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidZ))).bind fun x =>
          (evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidY))).bind fun y =>
            (evalIntRV rv (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) M₀ (.var (.sreg .ctaidX))).bind fun z =>
              some [x, y, z]) = _
        rw [hcz, hcy, hcx]; rfl
      change Option.map (bumpLast · (runPos [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)] 1))
        (summary.writes[3].elem.indicesAtRV rv (LoopSummary.envAt summary.writes[3].loop (threadEnv L ⟨qb.val, h.val, b.val⟩ 0) 0) M₀) =
        some [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ)]
      rw [hinds]; simp [runPos, bumpLast]
  · exfalso; exact hk_ns (by simp [stateViews])
  · exfalso; exact hk_ns (by simp [stateViews])
  · exact nomatch hview

/-! ### Pure Combinatorics of `blockKinds`, `kindCount`, `kindRank`, `kindAt` & Partial-State Witnesses -/

private def countLt (f : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if f i then 1 else 0

private theorem countLt_zero (f : ℕ → Bool) : countLt f 0 = 0 := rfl

private theorem countLt_succ (f : ℕ → Bool) (n : ℕ) :
    countLt f (n + 1) = countLt f n + if f n then 1 else 0 := by
  rw [countLt, countLt, Finset.sum_range_succ]

private theorem exists_of_lt_countLt (f : ℕ → Bool) :
    ∀ n r, r < countLt f n → ∃ k < n, f k = true ∧ countLt f k = r := by
  intro n
  induction n with
  | zero => intro r hr; simp [countLt_zero] at hr
  | succ n ih =>
    intro r hr
    rw [countLt_succ] at hr
    by_cases h : r < countLt f n
    · obtain ⟨k, hk, hfk, hck⟩ := ih r h
      exact ⟨k, by omega, hfk, hck⟩
    · have hfn : f n = true := by cases hf : f n <;> simp_all <;> omega
      have hreq : countLt f n = r := by simp [hfn] at hr; omega
      exact ⟨n, Nat.lt_succ_self n, hfn, hreq⟩

private theorem kindCount_eq_countLt {B H M N : ℕ} (isKind : Tensor Bool [B, H, M, N])
    (b : Fin B) (h : Fin H) (qb : Fin M) :
    kindCount isKind b h qb =
      countLt (fun k => if hk : k < N then isKind[b, h, qb, ⟨k, hk⟩] else false) N := by
  unfold kindCount countLt
  let g : ℕ → ℕ := fun k => if (if hk : k < N then isKind[b, h, qb, ⟨k, hk⟩] else false) = true then 1 else 0
  have h1 : (∑ kb : Fin N, if isKind[b, h, qb, kb] = true then 1 else 0) = ∑ kb : Fin N, g kb.val := by
    apply Finset.sum_congr rfl; intro kb _; simp [g, kb.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range g]

private theorem kindRank_eq_countLt {B H M N : ℕ} (isKind : Tensor Bool [B, H, M, N])
    (b : Fin B) (h : Fin H) (qb : Fin M) (kb : Fin N) :
    kindRank isKind b h qb kb =
      countLt (fun k => if hk : k < N then isKind[b, h, qb, ⟨k, hk⟩] else false) kb.val := by
  unfold kindRank countLt
  let g : ℕ → ℕ := fun k => if k < kb.val then (if (if hk : k < N then isKind[b, h, qb, ⟨k, hk⟩] else false) = true then 1 else 0) else 0
  have h1 : (∑ kb' : Fin N, if (kb' : ℕ) < kb ∧ isKind[b, h, qb, kb'] = true then 1 else 0) = ∑ kb' : Fin N, g kb'.val := by
    apply Finset.sum_congr rfl; intro kb' _
    by_cases hlt : (kb' : ℕ) < kb <;> simp [g, hlt, kb'.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range g]
  have hsub : Finset.range kb.val ⊆ Finset.range N := Finset.range_mono (Nat.le_of_lt kb.isLt)
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k hk
    have hlt : k < kb.val := Finset.mem_range.mp hk
    simp [g, hlt]
  · intro k _ hnot
    have hge : ¬ k < kb.val := by simpa [Finset.mem_range] using hnot
    simp [g, hge]

theorem exists_kb_of_lt_kindCount {B H M N : ℕ} (isKind : Tensor Bool [B, H, M, N])
    (b : Fin B) (h : Fin H) (qb : Fin M) {r : ℕ} (hr : r < kindCount isKind b h qb) :
    ∃ kb : Fin N, isKind[b, h, qb, kb] = true ∧ kindRank isKind b h qb kb = r := by
  rw [kindCount_eq_countLt] at hr
  obtain ⟨k, hk, hfk, hck⟩ := exists_of_lt_countLt _ N r hr
  simp only [hk, ↓reduceDIte] at hfk
  refine ⟨⟨k, hk⟩, hfk, ?_⟩
  rw [kindRank_eq_countLt]; exact hck

/-- Exact closed form of `blockKinds` for `mini_causal` (`n % 128 ≤ m % 128`):
a block `(qb, kb)` is a mask block iff `128 * kb + 1 < Lk` (it contains ≥ 2 key columns),
and a full block iff `Lk = 128 * kb + 1` (it contains exactly 1 key column, `j % 128 = 0`). -/
theorem blockKinds_mini_causal {B H Lq Lk : ℕ}
    (b : Fin B) (h : Fin H) (qb : Fin (Tensor.cdiv Lq 128)) (kb : Fin (Tensor.cdiv Lk 128)) :
    let blocks := blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))
    blocks.1[b, h, qb, kb] = decide (128 * kb.val + 1 < Lk) ∧
    blocks.2[b, h, qb, kb] = decide (Lk = 128 * kb.val + 1) := by
  have hqb_mul : 128 * qb.val < Lq := by
    have := qb.isLt; unfold Tensor.cdiv at this; omega
  have hkb_mul : 128 * kb.val < Lk := by
    have := kb.isLt; unfold Tensor.cdiv at this; omega
  have hanyT : ∃ (i : Fin Lq) (j : Fin Lk), i.val / 128 = qb.val ∧ j.val / 128 = kb.val ∧
      mini_causal (B := B) (H := H) b h i j = true :=
    ⟨⟨128 * qb.val, hqb_mul⟩, ⟨128 * kb.val, hkb_mul⟩, by dsimp; omega, by dsimp; omega, by simp [mini_causal]⟩
  have hanyF : (∃ (i : Fin Lq) (j : Fin Lk), i.val / 128 = qb.val ∧ j.val / 128 = kb.val ∧
      mini_causal (B := B) (H := H) b h i j = false) ↔ 128 * kb.val + 1 < Lk := by
    constructor
    · rintro ⟨i, j, _, hj, hmc⟩
      simp only [mini_causal, decide_eq_false_iff_not, not_le] at hmc
      omega
    · intro hlt
      refine ⟨⟨128 * qb.val, hqb_mul⟩, ⟨128 * kb.val + 1, hlt⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      simp [mini_causal]
  dsimp only [blockKinds]
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro ⟨_, hf⟩; exact hanyF.mp hf
    · intro hlt; exact ⟨hanyT, hanyF.mpr hlt⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro ⟨_, hnf⟩
      have hge : ¬ 128 * kb.val + 1 < Lk := fun hlt => hnf (hanyF.mpr hlt)
      omega
    · intro heq
      refine ⟨hanyT, fun hf => ?_⟩
      have := hanyF.mp hf; omega

/-- Formal witness: for `mini_causal` at `Lk = 1`, `mask_block_idx` (output view `2` in
`stateViews.outputs = [2, 3]`) has `kindCount = 0`, so its in-shape element `[0, 0, 0, 0]` is
intentionally preserved from `old` rather than written by the kernel. -/
theorem mini_causal_view2_empty_at_Lk1 :
    let blocks := blockKinds 1 1 128 128 (mini_causal (B := 1) (H := 1))
    kindCount blocks.1 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by
  dsimp only [kindCount]
  apply Finset.sum_eq_zero
  intro kb _
  have hbk := (blockKinds_mini_causal (B := 1) (H := 1) (Lq := 1) (Lk := 1)
    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ kb).1
  rw [hbk]
  have : ¬ 128 * kb.val + 1 < 1 := by omega
  simp [this]

/-- Formal witness: for `mini_causal` at `Lk = 2`, `full_block_idx` (output view `3` in
`stateViews.outputs = [2, 3]`) has `kindCount = 0`, so its in-shape element `[0, 0, 0, 0]` is
intentionally preserved from `old` rather than written by the kernel. -/
theorem mini_causal_view3_empty_at_Lk2 :
    let blocks := blockKinds 1 2 128 128 (mini_causal (B := 1) (H := 1))
    kindCount blocks.2 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by
  dsimp only [kindCount]
  apply Finset.sum_eq_zero
  intro kb _
  have hbk := (blockKinds_mini_causal (B := 1) (H := 1) (Lq := 1) (Lk := 2)
    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ kb).2
  rw [hbk]
  have : 2 ≠ 128 * kb.val + 1 := by omega
  simp [this]

/-- Active-prefix `elements_written` on partial-write state views `2` (`mask_block_idx`) and `3`
(`full_block_idx`) under `SafeRunExact`: every entry `[b, h, qb, r]` with `r < kindCount` has an
in-grid writer `(⟨qb, h, b⟩, 0, kb)` landing on it. -/
theorem elements_written_state_views_partial :
    ∀ L M₀ sz s i rv, SafeRunExact (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      let blocks := blockKinds sz.Lq sz.Lk 128 128 (mini_causal (B := sz.B) (H := sz.H))
      (∀ (b : Fin sz.B) (h : Fin sz.H) (qb : Fin (Tensor.cdiv sz.Lq 128))
         (r : Fin (Tensor.cdiv sz.Lk 128)),
        r.val < kindCount blocks.1 b h qb →
        ∃ w ∈ summary.writes, w.elem.view = 2 ∧ ∃ cid t iter,
          InGrid L summary.ntid cid t ∧
          LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
          HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
          w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ =
            some [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ), (r.val : ℤ)]) ∧
      (∀ (b : Fin sz.B) (h : Fin sz.H) (qb : Fin (Tensor.cdiv sz.Lq 128))
         (r : Fin (Tensor.cdiv sz.Lk 128)),
        r.val < kindCount blocks.2 b h qb →
        ∃ w ∈ summary.writes, w.elem.view = 3 ∧ ∃ cid t iter,
          InGrid L summary.ntid cid t ∧
          LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
          HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
          w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ =
            some [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ), (r.val : ℤ)]) := by
  intro L M₀ sz s i rv hExact hL _ _ hpre _ blocks
  obtain ⟨hIssue, _, hExactCar⟩ := hExact
  have F := extract_pre_facts hL hpre
  have hLk_nov : sz.Lk + 127 < 2 ^ 31 := by unfold SafeFromIssue3195 at hIssue; omega
  have hN_lt : Tensor.cdiv sz.Lk 128 < 2 ^ 24 := by unfold Tensor.cdiv; omega
  constructor
  · intro b h qb r hr
    obtain ⟨kb, _, hrank⟩ := exists_kb_of_lt_kindCount blocks.1 b h qb hr
    have hN_pos : 1 ≤ Tensor.cdiv sz.Lk 128 := Nat.pos_of_ne_zero (by intro hz; have := kb.isLt; omega)
    set cid : Dim3 := ⟨qb.val, h.val, b.val⟩
    set env := LoopSummary.envAt (some { depth := 0, trips := t6, tripsHold := t7, site := 63, entry := t3 }) (threadEnv L cid 0) kb.val
    have hp180_th : evalIntRV rv (threadEnv L cid 0) M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload180, F.h180_eq]
    have hp180_e : evalIntRV rv env M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload180, F.h180_eq]
    obtain ⟨_, _, v6_th, _, _, _, _, ht6_th, _, _, _, _, _, _, hv_nov_th⟩ := evalIntRV_t2_t3_t6_t7 hp180_th F.hLk_lt
    obtain ⟨_, hv6_th_eq, _⟩ := hv_nov_th hLk_nov
    obtain ⟨_, v3_e, _, _, _, _, ht3_e, _, _, _, _, _, _, _, hv_nov_e⟩ := evalIntRV_t2_t3_t6_t7 hp180_e F.hLk_lt
    obtain ⟨_, _, hv3_e_eq⟩ := hv_nov_e hLk_nov
    have hv3_1 : v3_e = 1 := by simp [hv3_e_eq, hN_pos]
    have htid_e : evalIntRV rv env M₀ (.var .tid) = some 0 := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
    have ht24_e := evalIntRV_t24 htid_e (by decide)
    have hguard : HoldsInRV rv env M₀ t24Loop := by
      dsimp only [t24Loop]
      rw [holdsInRV_pbin_and_iff ht3_e ht24_e]
      exact ⟨hv3_1, rfl⟩
    have hit_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (kb.val : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt]
    have hcar0 : rv.carried 63 3 160 0 kb.val = some (.int (r.val : ℤ)) := by
      have := (hExactCar b h qb kb).1
      rwa [hrank] at this
    have ht22_e : evalIntRV rv env M₀ t22 = some (r.val : ℤ) := by
      dsimp only [t22]; exact evalIntRV_carried htid_e hit_e hcar0
    have hcvt : evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t22) = some (r.val : ℤ) :=
      evalIntRV_cvt_s32_u64 ht22_e (by have := r.isLt; omega)
    have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (b.val : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, cid]
    have hcy_e : evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some (h.val : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, cid]
    have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (qb.val : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, cid]
    refine ⟨summary.writes[1], by simp [summary], rfl, cid, 0, kb.val, ?_, ?_, hguard, ?_⟩
    · exact ⟨by dsimp [cid]; rw [F.hgx]; exact qb.isLt,
             by dsimp [cid]; rw [F.hgy]; exact h.isLt,
             by dsimp [cid]; rw [F.hgz]; exact b.isLt, by decide⟩
    · exact ⟨v6_th, ht6_th, by rw [hv6_th_eq]; exact Int.ofNat_lt.mpr kb.isLt⟩
    · dsimp only [summary, ViewElem.indicesAtRV, List.getElem_cons_succ, List.getElem_cons_zero]
      change ((evalIntRV rv env M₀ (.var (.sreg .ctaidZ))).bind fun x =>
        (evalIntRV rv env M₀ (.var (.sreg .ctaidY))).bind fun y =>
          (evalIntRV rv env M₀ (.var (.sreg .ctaidX))).bind fun z =>
            (evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t22)).bind fun w =>
              some [x, y, z, w]) = _
      rw [hcz_e, hcy_e, hcx_e, hcvt]; rfl
  · intro b h qb r hr
    obtain ⟨kb, _, hrank⟩ := exists_kb_of_lt_kindCount blocks.2 b h qb hr
    have hN_pos : 1 ≤ Tensor.cdiv sz.Lk 128 := Nat.pos_of_ne_zero (by intro hz; have := kb.isLt; omega)
    set cid : Dim3 := ⟨qb.val, h.val, b.val⟩
    set env := LoopSummary.envAt (some { depth := 0, trips := t6, tripsHold := t7, site := 63, entry := t3 }) (threadEnv L cid 0) kb.val
    have hp180_th : evalIntRV rv (threadEnv L cid 0) M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [withRunVal, threadEnv, F.hload180, F.h180_eq]
    have hp180_e : evalIntRV rv env M₀ (.var (.param 180 .w32)) = some (sz.Lk : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, F.hload180, F.h180_eq]
    obtain ⟨_, _, v6_th, _, _, _, _, ht6_th, _, _, _, _, _, _, hv_nov_th⟩ := evalIntRV_t2_t3_t6_t7 hp180_th F.hLk_lt
    obtain ⟨_, hv6_th_eq, _⟩ := hv_nov_th hLk_nov
    obtain ⟨_, v3_e, _, _, _, _, ht3_e, _, _, _, _, _, _, _, hv_nov_e⟩ := evalIntRV_t2_t3_t6_t7 hp180_e F.hLk_lt
    obtain ⟨_, _, hv3_e_eq⟩ := hv_nov_e hLk_nov
    have hv3_1 : v3_e = 1 := by simp [hv3_e_eq, hN_pos]
    have htid_e : evalIntRV rv env M₀ (.var .tid) = some 0 := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv]
    have ht24_e := evalIntRV_t24 htid_e (by decide)
    have hguard : HoldsInRV rv env M₀ t24Loop := by
      dsimp only [t24Loop]
      rw [holdsInRV_pbin_and_iff ht3_e ht24_e]
      exact ⟨hv3_1, rfl⟩
    have hit_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (kb.val : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt]
    have hcar1 : rv.carried 63 3 161 0 kb.val = some (.int (r.val : ℤ)) := by
      have := (hExactCar b h qb kb).2
      rwa [hrank] at this
    have ht20_e : evalIntRV rv env M₀ t20 = some (r.val : ℤ) := by
      dsimp only [t20]; exact evalIntRV_carried htid_e hit_e hcar1
    have hcvt : evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t20) = some (r.val : ℤ) :=
      evalIntRV_cvt_s32_u64 ht20_e (by have := r.isLt; omega)
    have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (b.val : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, cid]
    have hcy_e : evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some (h.val : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, cid]
    have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (qb.val : ℤ) := by
      apply evalIntRV_var_eq; simp [env, withRunVal, LoopSummary.envAt, threadEnv, cid]
    refine ⟨summary.writes[0], by simp [summary], rfl, cid, 0, kb.val, ?_, ?_, hguard, ?_⟩
    · exact ⟨by dsimp [cid]; rw [F.hgx]; exact qb.isLt,
             by dsimp [cid]; rw [F.hgy]; exact h.isLt,
             by dsimp [cid]; rw [F.hgz]; exact b.isLt, by decide⟩
    · exact ⟨v6_th, ht6_th, by rw [hv6_th_eq]; exact Int.ofNat_lt.mpr kb.isLt⟩
    · dsimp only [summary, ViewElem.indicesAtRV, List.getElem_cons_succ, List.getElem_cons_zero]
      change ((evalIntRV rv env M₀ (.var (.sreg .ctaidZ))).bind fun x =>
        (evalIntRV rv env M₀ (.var (.sreg .ctaidY))).bind fun y =>
          (evalIntRV rv env M₀ (.var (.sreg .ctaidX))).bind fun z =>
            (evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t20)).bind fun w =>
              some [x, y, z, w]) = _
      rw [hcz_e, hcy_e, hcx_e, hcvt]; rfl

/-! ## 7. Bundled Structural Certificate (`all_structural`) & Axiom Audit -/

/-- Partial-state `RunVal` structural certificate bundle for `BlockSparsityKernel`:
covers all 6 structural obligations (`view_forms`, `output_places`, `cuts_hold`, `writes_land`,
`read_events_land`, `one_writer`), full `elements_written` on non-state output views (`0`, `1`),
and active-prefix `elements_written` on partial-write state views (`stateViews.outputs = [2, 3]`). -/
structure RunValPartialStructuralUnder : Prop where
  view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms
  output_places :
    ∀ L M₀ M₁ sz s i rv, SafeRun (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      summary.WritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv →
      CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ →
      summary.PreservesUnwrittenRV L M₀ M₁ rv →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
        ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
          ∀ idx : view.shape.Index,
            eval binding params L M₁ (view.var[idx] + f_layout[idx]) =
              eval binding params L M₀ (view.var[idx] + f_layout[idx])
  cuts_hold :
    ∀ L M₀ sz s i rv, SafeRun (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAtRV L M₀ rv cl
  writes_land :
    ∀ L M₀ sz s i rv, SafeRun (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ w ∈ summary.writes, summary.WriteEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv w
  read_events_land :
    ∀ L M₀ sz s i rv, SafeRun (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ r ∈ summary.reads, summary.ReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv r
  one_writer :
    ∀ L M₀ sz s i rv, SafeRun (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      summary.WritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv →
      ∀ w₁ ∈ summary.writes, summary.OneWriterWithRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv w₁
  elements_written_nonstate :
    ∀ k : Nat, k ∉ stateViews.outputs → summary.isAtomicAccumView k = false →
      ∀ L M₀ sz s i rv,
        summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
        (memSpec (𝕜 := 𝕜)).Specialized L →
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        summary.CutValSatisfiesRV L M₀ rv →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
        ∀ view, layout.outputs[k]? = some view →
          ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = k ∧ ∃ cid t iter,
            w.writerAtRV L M₀ rv idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
            LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
            HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
            runPos idx.toInts w.span < w.span ∧
            (w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀).map
              (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts
  elements_written_state_views_partial :
    ∀ L M₀ sz s i rv, SafeRunExact (𝕜 := 𝕜) L M₀ sz rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      let blocks := blockKinds sz.Lq sz.Lk 128 128 (mini_causal (B := sz.B) (H := sz.H))
      (∀ (b : Fin sz.B) (h : Fin sz.H) (qb : Fin (Tensor.cdiv sz.Lq 128))
         (r : Fin (Tensor.cdiv sz.Lk 128)),
        r.val < kindCount blocks.1 b h qb →
        ∃ w ∈ summary.writes, w.elem.view = 2 ∧ ∃ cid t iter,
          InGrid L summary.ntid cid t ∧
          LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
          HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
          w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ =
            some [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ), (r.val : ℤ)]) ∧
      (∀ (b : Fin sz.B) (h : Fin sz.H) (qb : Fin (Tensor.cdiv sz.Lq 128))
         (r : Fin (Tensor.cdiv sz.Lk 128)),
        r.val < kindCount blocks.2 b h qb →
        ∃ w ∈ summary.writes, w.elem.view = 3 ∧ ∃ cid t iter,
          InGrid L summary.ntid cid t ∧
          LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
          HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
          w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ =
            some [(b.val : ℤ), (h.val : ℤ), (qb.val : ℤ), (r.val : ℤ)])

theorem all_structural : RunValPartialStructuralUnder (𝕜 := 𝕜) :=
  { view_forms := view_forms
    output_places := output_places
    cuts_hold := cuts_hold
    writes_land := writes_land
    read_events_land := read_events_land
    one_writer := one_writer
    elements_written_nonstate := elements_written_nonstate
    elements_written_state_views_partial := elements_written_state_views_partial }

end FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural

#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.launch_fits_of_cuda
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.view_forms
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.read_events_land
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.cuts_hold
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.writes_land
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.output_places
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.one_writer
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.elements_written_nonstate
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.elements_written_state_views_partial
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.blockKinds_mini_causal
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.mini_causal_view2_empty_at_Lk1
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.mini_causal_view3_empty_at_Lk2
#print axioms FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural.all_structural
