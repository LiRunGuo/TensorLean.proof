import FA4.FlashAttentionBackwardPostprocess.sm100_458f0253a8.Internal.Structural.Summary

/-!
# Release-Clean `ProofCore` Structural Certificate & Counterexample Disproof: FA-4 `DSinkReduceKernel` (sm100)

Proves:
1. Unconditional `launch_fits_of_cuda`, `view_forms`, `cuts_hold`, `output_places`, `writes_land`,
   `one_writer`, and `elements_written`.
2. `read_events_land_safe` and `all_structural_safe` (`AllStructuralUnder` `SafeFromRowWrap`)
   under the exact tight safe domain `SafeFromRowWrap : sz.R ≤ 2 ^ 31 - 256`.
3. Concrete formal counterexample disproof `not_read_events_land_row_wrap : ¬ summary.ReadEventsLand (memSpec (𝕜 := ℝ))`
   at `H = 1, R = 2 ^ 31 - 255 = 2147483393`, showing that `row += 256` (`flash_bwd_postprocess.py:128`)
   overflows signed 32-bit `Int32` (`256 + 256 * 8388607 = 2^31 > 2^31 - 1`) in thread 0 of CTA `(0, 0, 0)`,
   violating loop termination (`LoopSummary.TripsCounted` / `tripsHold`).

Strictly `ProofCore`-only (0 `Check`, 0 `ErrorBound`, 0 SMT, 0 `sorryAx`, 0 `native_decide`).
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 200000
set_option linter.unusedSectionVars false

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.Structural

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0
open CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Safe Domain Predicate (`SafeFromRowWrap`) & Launch / View Forms -/

/-- Exact tight bug-free domain for `DSinkReduceKernel`: prevents `row += 256`
(`flash_bwd_postprocess.py:128`) from wrapping signed 32-bit `Int32` on the final loop iteration. -/
def SafeFromRowWrap (_L : Launch 𝕜) (_M₀ : Mem 𝕜) (sz : Sizes) : Prop :=
  sz.R ≤ 2 ^ 31 - 256

theorem launch_fits_of_cuda {L : Launch 𝕜} (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  refine summary.launchFits_of_cuda (S := memSpec (𝕜 := 𝕜)) rfl ?_ hL
  intro p hp
  have hp' : p ∈ [(48, Width.w64), (8, Width.w32), (24, Width.w64), (40, Width.w64),
                  (0, Width.w64), (16, Width.w64), (64, Width.w64)] := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"mLearnableSink", _, 0, .pointer (.float .bf16), params[2], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mDpsum.shape[0]", _, 8, .int .w32 true, params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mLSE", _, 0, .pointer (.float .fp32), params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mLSE.stride[0]", _, 16, .int .w64 true, params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mDpsum", _, 0, .pointer (.float .fp32), params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mDpsum.stride[0]", _, 16, .int .w64 true, params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mDSink", _, 0, .pointer (.float .bf16), params[3], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, DSinkReduceKernel_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl
    exact ⟨rfl, by
      simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
        Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual,
        Spec.Tolerance.elementMetByEqual, List.all]
      norm_num⟩

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts _ _ _ _ _ cl hcl
  exact nomatch hcl

/-! ## 2. Precondition Extraction & Layout Evaluators -/

private structure PreFacts (L : Launch 𝕜) (sz : Sizes) where
  hntid    : L.ntid = some ⟨256, 1, 1⟩
  hload_0  : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hint_0   : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  h0_0     : 0 ≤ paramInt L 0 .w64
  h0_lt    : paramInt L 0 .w64 < 2 ^ 64
  hload_8  : MemRead.load L.param 8 .w32 = some (.int (paramInt L 8 .w32))
  hint_8   : MemRead.intAt? L.param 8 .w32 = some (paramInt L 8 .w32)
  h8_eq    : paramInt L 8 .w32 = (sz.R : ℤ)
  hR_lt    : sz.R < 2 ^ 31
  hload_16 : MemRead.load L.param 16 .w64 = some (.int (paramInt L 16 .w64))
  hint_16  : MemRead.intAt? L.param 16 .w64 = some (paramInt L 16 .w64)
  h16_0    : 0 ≤ paramInt L 16 .w64
  h16_lt   : paramInt L 16 .w64 < 2 ^ 64
  hload_24 : MemRead.load L.param 24 .w64 = some (.int (paramInt L 24 .w64))
  hint_24  : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64)
  h24_0    : 0 ≤ paramInt L 24 .w64
  h24_lt   : paramInt L 24 .w64 < 2 ^ 64
  hload_40 : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hint_40  : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  h40_0    : 0 ≤ paramInt L 40 .w64
  h40_lt   : paramInt L 40 .w64 < 2 ^ 64
  hload_48 : MemRead.load L.param 48 .w64 = some (.int (paramInt L 48 .w64))
  hint_48  : MemRead.intAt? L.param 48 .w64 = some (paramInt L 48 .w64)
  h48_0    : 0 ≤ paramInt L 48 .w64
  h48_lt   : paramInt L 48 .w64 < 2 ^ 64
  hload_64 : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hint_64  : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  h64_0    : 0 ≤ paramInt L 64 .w64
  h64_lt   : paramInt L 64 .w64 < 2 ^ 64
  hH_lt    : sz.H < 2 ^ 31
  hgx      : L.nctaid.x = sz.H
  hgy      : L.nctaid.y = 1
  hgz      : L.nctaid.z = 1

private theorem h_dpsum_s0_str :
    ((Layout.Expr.var "mDpsum.shape").get (Layout.Expr.lit 0)).toString = "mDpsum.shape[0]" := rfl
private theorem h_dpsum_s0_val :
    binding "mDpsum.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0_param_0" 8 (.int .w32 true)) := rfl
private theorem h_dpsum_s1_str :
    ((Layout.Expr.var "mDpsum.shape").get (Layout.Expr.lit 1)).toString = "mDpsum.shape[1]" := rfl
private theorem h_dpsum_s1_val :
    binding "mDpsum.shape[1]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0_param_0" 12 (.int .w32 true)) := rfl
private theorem h_lse_s0_str :
    ((Layout.Expr.var "mLSE.shape").get (Layout.Expr.lit 0)).toString = "mLSE.shape[0]" := rfl
private theorem h_lse_s0_val :
    binding "mLSE.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0_param_1" 8 (.int .w32 true)) := rfl
private theorem h_lse_s1_str :
    ((Layout.Expr.var "mLSE.shape").get (Layout.Expr.lit 1)).toString = "mLSE.shape[1]" := rfl
private theorem h_lse_s1_val :
    binding "mLSE.shape[1]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0_param_1" 12 (.int .w32 true)) := rfl
private theorem h_sink_s0_str :
    ((Layout.Expr.var "mLearnableSink.shape").get (Layout.Expr.lit 0)).toString = "mLearnableSink.shape[0]" := rfl
private theorem h_sink_s0_val :
    binding "mLearnableSink.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0_param_2" 8 (.int .w32 true)) := rfl
private theorem h_dsink_s0_str :
    ((Layout.Expr.var "mDSink.shape").get (Layout.Expr.lit 0)).toString = "mDSink.shape[0]" := rfl
private theorem h_dsink_s0_val :
    binding "mDSink.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0_param_3" 8 (.int .w32 true)) := rfl
private theorem h_dpsum_st0_str :
    ((Layout.Expr.var "mDpsum.stride").get (Layout.Expr.lit 0)).toString = "mDpsum.stride[0]" := rfl
private theorem h_dpsum_st0_val :
    binding "mDpsum.stride[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0_param_0" 16 (.int .w64 true)) := rfl
private theorem h_dpsum_st1_str :
    ((Layout.Expr.var "mDpsum.stride").get (Layout.Expr.lit 1)).toString = "mDpsum.stride[1]" := rfl
private theorem h_dpsum_st1_val : binding "mDpsum.stride[1]" = some (.compileTime 1) := rfl
private theorem h_lse_st0_str :
    ((Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 0)).toString = "mLSE.stride[0]" := rfl
private theorem h_lse_st0_val :
    binding "mLSE.stride[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0_param_1" 16 (.int .w64 true)) := rfl
private theorem h_lse_st1_str :
    ((Layout.Expr.var "mLSE.stride").get (Layout.Expr.lit 1)).toString = "mLSE.stride[1]" := rfl
private theorem h_lse_st1_val : binding "mLSE.stride[1]" = some (.compileTime 1) := rfl
private theorem h_sink_st0_str :
    ((Layout.Expr.var "mLearnableSink.stride").get (Layout.Expr.lit 0)).toString = "mLearnableSink.stride[0]" := rfl
private theorem h_sink_st0_val : binding "mLearnableSink.stride[0]" = some (.compileTime 1) := rfl
private theorem h_dsink_st0_str :
    ((Layout.Expr.var "mDSink.stride").get (Layout.Expr.lit 0)).toString = "mDSink.stride[0]" := rfl
private theorem h_dsink_st0_val : binding "mDSink.stride[0]" = some (.compileTime 1) := rfl

private theorem signedBits_64_mod {z : ℤ} (h0 : 0 ≤ z) (hlt : z < 2 ^ 64) :
    signedBits .w64 z % 2 ^ 64 = z := by
  unfold signedBits
  change (if z < 2 ^ (64 - 1) then z else z - 2 ^ 64) % 2 ^ 64 = z
  split_ifs with h
  · exact Int.emod_eq_of_lt h0 hlt
  · rw [Int.sub_emod_right, Int.emod_eq_of_lt h0 hlt]

private theorem addr_mod_eq_signed (base stride row h : ℤ) (hs0 : 0 ≤ stride) (hslt : stride < 2 ^ 64) :
    (base + (stride * row + h) * 4) % 2 ^ 64 = (base + (row * signedBits .w64 stride + h) * 4) % 2 ^ 64 := by
  have hsmod := signedBits_64_mod hs0 hslt
  have h1 : (stride * row) % 2 ^ 64 = (row * signedBits .w64 stride) % 2 ^ 64 := by
    rw [mul_comm stride row, Int.mul_emod, Int.mul_emod row (signedBits .w64 stride), hsmod,
        Int.emod_eq_of_lt hs0 hslt]
  have h2 : (stride * row + h) % 2 ^ 64 = (row * signedBits .w64 stride + h) % 2 ^ 64 := by
    rw [Int.add_emod, h1, ← Int.add_emod]
  have h3 : ((stride * row + h) * 4) % 2 ^ 64 = ((row * signedBits .w64 stride + h) * 4) % 2 ^ 64 := by
    rw [Int.mul_emod, h2, ← Int.mul_emod]
  rw [Int.add_emod, h3, ← Int.add_emod]

private theorem extractPre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L sz := by
  have ⟨h0_l, h0_i, h0_0, h0_lt⟩ := hL.intParam_facts (off := 0) (w := .w64) (by decide) (by decide)
  have ⟨h8_l, h8_i, h8_0, h8_lt⟩ := hL.intParam_facts (off := 8) (w := .w32) (by decide) (by decide)
  have ⟨h16_l, h16_i, h16_0, h16_lt⟩ := hL.intParam_facts (off := 16) (w := .w64) (by decide) (by decide)
  have ⟨h24_l, h24_i, h24_0, h24_lt⟩ := hL.intParam_facts (off := 24) (w := .w64) (by decide) (by decide)
  have ⟨h40_l, h40_i, h40_0, h40_lt⟩ := hL.intParam_facts (off := 40) (w := .w64) (by decide) (by decide)
  have ⟨h48_l, h48_i, h48_0, h48_lt⟩ := hL.intParam_facts (off := 48) (w := .w64) (by decide) (by decide)
  have ⟨h64_l, h64_i, h64_0, h64_lt⟩ := hL.intParam_facts (off := 64) (w := .w64) (by decide) (by decide)
  have hntid : L.ntid = some ⟨256, 1, 1⟩ := hL.1
  have hx_lt : L.nctaid.x < 2 ^ 31 := hL.2.2.1
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, DSinkReduceKernel_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hH_in, hR_in, _, hG_in⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h_sink_s0_str, h_sink_s0_val, h_dpsum_s0_str, h_dpsum_s0_val, h8_i] at hH_in hR_in hG_in
  have hR_raw : signedBits .w32 (paramInt L 8 .w32) = (sz.R : ℤ) := by omega
  have h8_eq : paramInt L 8 .w32 = (sz.R : ℤ) ∧ sz.R < 2 ^ 31 := by
    have hnn : 0 ≤ signedBits .w32 (paramInt L 8 .w32) := by omega
    have ⟨hlt, hs⟩ := (signedBits_nonneg_iff_of_fits h8_0 h8_lt).mp hnn
    exact ⟨by omega, by simp [Width.bits] at hlt; omega⟩
  have hgrid : L.nctaid.x = sz.H ∧ L.nctaid.y = 1 ∧ L.nctaid.z = 1 := by
    cases h56 : MemRead.intAt? L.param 56 .w32 with
    | none => simp [h56] at hH_in
    | some z56 =>
      simp only [h56] at hH_in hG_in
      simp at hH_in hG_in
      exact ⟨by omega, by omega, by omega⟩
  exact {
    hntid := hntid
    hload_0 := h0_l, hint_0 := h0_i, h0_0 := h0_0, h0_lt := h0_lt
    hload_8 := h8_l, hint_8 := h8_i, h8_eq := h8_eq.1, hR_lt := h8_eq.2
    hload_16 := h16_l, hint_16 := h16_i, h16_0 := h16_0, h16_lt := h16_lt
    hload_24 := h24_l, hint_24 := h24_i, h24_0 := h24_0, h24_lt := h24_lt
    hload_40 := h40_l, hint_40 := h40_i, h40_0 := h40_0, h40_lt := h40_lt
    hload_48 := h48_l, hint_48 := h48_i, h48_0 := h48_0, h48_lt := h48_lt
    hload_64 := h64_l, hint_64 := h64_i, h64_0 := h64_0, h64_lt := h64_lt
    hH_lt := by omega, hgx := hgrid.1, hgy := hgrid.2.1, hgz := hgrid.2.2
  }

/-! ## 3. Term Evaluators -/

private theorem evalInt_t0 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ℕ}
    (htid : env .tid = some (.int t)) (ht : t < 256) :
    evalInt env M t0 = some (if t / 32 ≠ 0 then 1 else 0) := by
  unfold t0
  have h1 : evalInt env M (.var .tid) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, htid]
  have h2 : evalInt env M (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 5)) = some ((t / 32 : ℕ) : ℤ) := by
    change evalInt env M (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const ((5 : Nat) : ℤ))) = _
    rw [evalInt_shr32_u (k := 5) (by decide) h1]
    congr 1; omega
  rw [evalInt_setp_b h2 (evalInt_const env M 0)]
  simp only [Cmp.eval, ne_eq, decide_eq_true_eq, Int.natCast_eq_zero]

private theorem evalInt_t1 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ℕ}
    (htid : env .tid = some (.int t)) (ht : t < 256) :
    evalInt env M t1 = some (if t / 32 = 0 then 1 else 0) := by
  unfold t1
  rw [evalInt_pnot (evalInt_t0 htid ht)]
  congr 1; split_ifs <;> omega

private theorem evalInt_t2 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {cx : ℕ}
    (hcx : env (.sreg .ctaidX) = some (.int cx)) (hcx_lt : cx < 2 ^ 31) :
    evalInt env M t2 = some (cx : ℤ) := by
  unfold t2
  have h1 : evalInt env M (.var (.sreg .ctaidX)) = some (cx : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hcx]
  exact evalInt_cvt_u32_u64 h1 (by omega) (by omega)

private theorem evalInt_t3 {L : Launch 𝕜} {sz : Sizes} (_F : PreFacts L sz)
    {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {cx : ℕ}
    (hcx : env (.sreg .ctaidX) = some (.int cx))
    (hp48 : env (.param 48 .w64) = some (.int (paramInt L 48 .w64)))
    (hcx_lt : cx < 2 ^ 31) :
    evalInt env M t3 = some ((paramInt L 48 .w64 + (cx : ℤ) * 2) % 2 ^ 64) := by
  unfold t3
  have h1 : evalInt env M (.var (.sreg .ctaidX)) = some (cx : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hcx]
  have h48 : evalInt env M (.var (.param 48 .w64)) = some (paramInt L 48 .w64) := by
    simp [evalInt, SymTerm.evalVal, hp48]
  have hmul : evalInt env M (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) (.const 2)) =
      some ((cx : ℤ) * 2) :=
    evalInt_mulWide_u32 h1 (evalInt_const env M 2) (by omega) (by omega) (by decide) (by decide)
  rw [evalInt_add64 (bas := .s) h48 hmul]

private theorem evalInt_t4 {L : Launch 𝕜} {sz : Sizes} (F : PreFacts L sz)
    {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ℕ}
    (htid : env .tid = some (.int t))
    (hp8 : env (.param 8 .w32) = some (.int (paramInt L 8 .w32)))
    (ht : t < 256) :
    evalInt env M t4 = some (if (t : ℤ) < sz.R then 1 else 0) := by
  unfold t4
  have h1 : evalInt env M (.var .tid) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, htid]
  have h8 : evalInt env M (.var (.param 8 .w32)) = some (sz.R : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hp8, F.h8_eq]
  have hcmp : evalInt env M (.app2 (.setp .le ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.var .tid)) =
      some (if (sz.R : ℤ) ≤ t then 1 else 0) := by
    rw [evalInt_setp_s h8 h1]
    rw [toSigned_eq_self (by omega) (by simp [Width.bits]; have := F.hR_lt; omega),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega)]
    simp [Cmp.eval]
  rw [evalInt_pnot hcmp]
  congr 1; split_ifs <;> omega

private theorem evalInt_t8_t9_t10_t11 {L : Launch 𝕜} {sz : Sizes} (F : PreFacts L sz)
    {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ℕ}
    (htid : env .tid = some (.int t))
    (hp8 : env (.param 8 .w32) = some (.int (paramInt L 8 .w32)))
    (ht : t < 256) :
    let q : ℤ := max 0 (((sz.R : ℤ) - ((t : ℤ) + 256) + 255).tdiv 256)
    evalInt env M t8 = some ((t : ℤ) + 256) ∧
    evalInt env M t9 = some q ∧
    evalInt env M t10 = some (q + 1) ∧
    evalInt env M t11 = some (if ((t : ℤ) + 256) + 256 * q ≤ 2147483647 then 1 else 0) := by
  intro q
  have hR_lt := F.hR_lt
  have h1 : evalInt env M (.var .tid) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, htid]
  have h8p : evalInt env M (.var (.param 8 .w32)) = some (sz.R : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hp8, F.h8_eq]
  have hadd32 : evalInt env M (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.const 256)) =
      some ((t : ℤ) + 256) := by
    rw [evalInt_add32 (bas := .s) h1 (evalInt_const env M 256)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have ht8 : evalInt env M t8 = some ((t : ℤ) + 256) := by
    unfold t8; exact evalInt_cvt_s32_s64_of_lt hadd32 (by omega) (by omega)
  have hR64 : evalInt env M (.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 8 .w32))) =
      some (sz.R : ℤ) :=
    evalInt_cvt_s32_s64_of_lt h8p (by omega) (by omega)
  have hsub : evalInt env M (.app2 (.ibin .sub ⟨.s, .w64⟩)
      (.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 8 .w32))) t8) =
      some (((sz.R : ℤ) - ((t : ℤ) + 256)) % 2 ^ 64) := by
    rw [evalInt_sub64 (bas := .s) hR64 ht8]
  have hnum : evalInt env M (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .sub ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 8 .w32))) t8)
      (.const 255)) = some (((sz.R : ℤ) - ((t : ℤ) + 256) + 255) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .s) hsub (evalInt_const env M 255)]
    congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  set rawQ : ℤ := ((sz.R : ℤ) - ((t : ℤ) + 256) + 255).tdiv 256
  have hrawQ_lo : -1 ≤ rawQ := by
    change -1 ≤ ((sz.R : ℤ) - ((t : ℤ) + 256) + 255).tdiv 256
    have : -256 ≤ (sz.R : ℤ) - ((t : ℤ) + 256) + 255 := by omega
    have hle := Int.tdiv_le_tdiv (by decide : (0 : ℤ) < 256) this
    exact le_trans (by decide : (-1 : ℤ) ≤ (-256 : ℤ).tdiv 256) hle
  have hrawQ_hi : rawQ ≤ 8388607 := by
    change ((sz.R : ℤ) - ((t : ℤ) + 256) + 255).tdiv 256 ≤ 8388607
    have : (sz.R : ℤ) - ((t : ℤ) + 256) + 255 ≤ 2147483647 := by omega
    have hle := Int.tdiv_le_tdiv (by decide : (0 : ℤ) < 256) this
    exact le_trans hle (by decide : (2147483647 : ℤ).tdiv 256 ≤ 8388607)
  have hdiv : evalInt env M (.app2 (.ibin .div ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .sub ⟨.s, .w64⟩)
          (.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 8 .w32))) t8)
        (.const 255))
      (.const 256)) = some (rawQ % 2 ^ 64) := by
    unfold evalInt
    rw [SymTerm.evalVal, evalVal_of_evalInt hnum]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, fn2_evalVal_ibin,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, Width.bits]
    have hts_num : toSigned .w64 (((sz.R : ℤ) - ((t : ℤ) + 256) + 255) % 2 ^ 64) =
        (sz.R : ℤ) - ((t : ℤ) + 256) + 255 := by
      simp only [toSigned, Width.bits]
      by_cases hneg : (sz.R : ℤ) - ((t : ℤ) + 256) + 255 < 0
      · have hmod : ((sz.R : ℤ) - ((t : ℤ) + 256) + 255) % 2 ^ 64 =
            (sz.R : ℤ) - ((t : ℤ) + 256) + 255 + 2 ^ 64 := by
          have := Int.emod_eq_of_lt (a := (sz.R : ℤ) - ((t : ℤ) + 256) + 255 + 2 ^ 64) (b := 2 ^ 64) (by omega) (by omega)
          rwa [Int.add_emod_right] at this
        rw [hmod]; split_ifs <;> omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]; split_ifs <;> omega
    have hts_256 : toSigned .w64 256 = 256 := by decide
    simp only [hts_num, hts_256, show (256 : ℤ) ≠ 0 by decide,
      show (256 : ℤ) ≠ -1 by decide, and_false, or_self, ↓reduceIte, Option.map_some]
    rfl
  have hts_rawQ : toSigned .w64 (rawQ % 2 ^ 64) = rawQ := by
    simp only [toSigned, Width.bits]
    by_cases hneg : rawQ < 0
    · have hmod : rawQ % 2 ^ 64 = rawQ + 2 ^ 64 := by
        have := Int.emod_eq_of_lt (a := rawQ + 2 ^ 64) (b := 2 ^ 64) (by omega) (by omega)
        rwa [Int.add_emod_right] at this
      rw [hmod]; split_ifs <;> omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; split_ifs <;> omega
  have ht9 : evalInt env M t9 = some q := by
    unfold t9 evalInt
    rw [SymTerm.evalVal, evalVal_of_evalInt hdiv]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, fn2_evalVal_ibin,
      Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, Width.bits, Option.map_some,
      Option.some.injEq]
    have hts0 : toSigned .w64 0 = 0 := by decide
    simp only [hts_rawQ, hts0]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hq0 : 0 ≤ q := le_max_left _ _
  have hq_hi : q ≤ 8388607 := max_le (by decide) hrawQ_hi
  have ht10 : evalInt env M t10 = some (q + 1) := by
    unfold t10
    rw [evalInt_add64 (bas := .s) ht9 (evalInt_const env M 1)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have h256q : evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 256) t9) = some (256 * q) := by
    rw [evalInt_mulLo64 (bas := .s) (evalInt_const env M 256) ht9]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hsum : evalInt env M (.app2 (.ibin .add ⟨.s, .w64⟩) t8
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 256) t9)) = some (((t : ℤ) + 256) + 256 * q) := by
    rw [evalInt_add64 (bas := .s) ht8 h256q]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have ht11 : evalInt env M t11 = some (if ((t : ℤ) + 256) + 256 * q ≤ 2147483647 then 1 else 0) := by
    unfold t11
    rw [evalInt_setp_s hsum (evalInt_const env M 2147483647)]
    rw [toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (by decide) (by decide)]
    simp [Cmp.eval]
  exact ⟨ht8, ht9, ht10, ht11⟩

private theorem row_lt_of_iter_lt {R t iter : ℕ} (_ht : t < 256) (_hR : R < 2 ^ 31)
    (htR : (t : ℤ) < R)
    (hiter : (iter : ℤ) < max 0 (((R : ℤ) - ((t : ℤ) + 256) + 255).tdiv 256) + 1) :
    t + 256 * iter < R := by
  by_cases h1 : (R : ℤ) ≤ (t : ℤ) + 256
  · have htd : ((R : ℤ) - ((t : ℤ) + 256) + 255).tdiv 256 ≤ 0 := by
      have : (R : ℤ) - ((t : ℤ) + 256) + 255 ≤ 255 := by omega
      have hle := Int.tdiv_le_tdiv (by decide : (0 : ℤ) < 256) this
      exact le_trans hle (by decide)
    have hq0 : max 0 (((R : ℤ) - ((t : ℤ) + 256) + 255).tdiv 256) = 0 := max_eq_left htd
    rw [hq0] at hiter
    omega
  · have hpos : 0 ≤ (R : ℤ) - ((t : ℤ) + 256) + 255 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hpos] at hiter
    have hq_nonneg : 0 ≤ ((R : ℤ) - ((t : ℤ) + 256) + 255) / 256 := by omega
    rw [max_eq_right hq_nonneg] at hiter
    omega

private theorem safe_tripsHold {R t : ℕ} (ht : t < 256) (hSafe : R ≤ 2 ^ 31 - 256) :
    ((t : ℤ) + 256) + 256 * max 0 (((R : ℤ) - ((t : ℤ) + 256) + 255).tdiv 256) ≤ 2147483647 := by
  by_cases h1 : (R : ℤ) ≤ (t : ℤ) + 256
  · have htd : ((R : ℤ) - ((t : ℤ) + 256) + 255).tdiv 256 ≤ 0 := by
      have : (R : ℤ) - ((t : ℤ) + 256) + 255 ≤ 255 := by omega
      have hle := Int.tdiv_le_tdiv (by decide : (0 : ℤ) < 256) this
      exact le_trans hle (by decide)
    rw [max_eq_left htd]; omega
  · have hpos : 0 ≤ (R : ℤ) - ((t : ℤ) + 256) + 255 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hpos]
    have hq_nonneg : 0 ≤ ((R : ℤ) - ((t : ℤ) + 256) + 255) / 256 := by omega
    rw [max_eq_right hq_nonneg]
    omega

private theorem evalInt_t6_t12 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t iter : ℕ}
    (htid : env .tid = some (.int t)) (hiter : env (.iter 0) = some (.int iter))
    (ht : t < 256) (hrow : t + 256 * iter < 2 ^ 31) :
    evalInt env M t6 = some ((t : ℤ) + (iter : ℤ) * 256) ∧
    evalInt env M t12 = some ((iter : ℤ) * 256 + (t : ℤ)) := by
  have h1 : evalInt env M (.var .tid) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, htid]
  have hi : evalInt env M (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, hiter]
  have hmul32 : evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 256)) =
      some ((iter : ℤ) * 256) := by
    rw [evalInt_mulLo32 (bas := .s) hi (evalInt_const env M 256)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hadd32 : evalInt env M (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid)
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 256))) =
      some ((t : ℤ) + (iter : ℤ) * 256) := by
    rw [evalInt_add32 (bas := .s) h1 hmul32]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have ht6 : evalInt env M t6 = some ((t : ℤ) + (iter : ℤ) * 256) := by
    unfold t6; exact evalInt_cvt_s32_s64_signed hadd32 (by omega) (by omega)
  have hi64 : evalInt env M (.app1 (.cvt true .w32 false .w64 .w64) (.var (.iter 0))) = some (iter : ℤ) :=
    evalInt_cvt_s32_s64_of_lt hi (by omega) (by omega)
  have ht64 : evalInt env M (.app1 (.cvt true .w32 false .w64 .w64) (.var .tid)) = some (t : ℤ) :=
    evalInt_cvt_s32_s64_of_lt h1 (by omega) (by omega)
  have hmul64 : evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
      (.app1 (.cvt true .w32 false .w64 .w64) (.var (.iter 0))) (.const 256)) =
      some ((iter : ℤ) * 256) := by
    rw [evalInt_mulLo64 (bas := .s) hi64 (evalInt_const env M 256)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have ht12 : evalInt env M t12 = some ((iter : ℤ) * 256 + (t : ℤ)) := by
    unfold t12
    rw [evalInt_add64 (bas := .s) hmul64 ht64]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨ht6, ht12⟩

private theorem evalInt_mad_addr {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {baseOff strideOff : Nat} {base stride : ℤ} {cx t iter : ℕ}
    (hbase : env (.param baseOff .w64) = some (.int base))
    (hstride : env (.param strideOff .w64) = some (.int stride))
    (hcx : env (.sreg .ctaidX) = some (.int cx))
    (ht6 : evalInt env M t6 = some ((t : ℤ) + (iter : ℤ) * 256))
    (hcx_lt : cx < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param baseOff .w64))
      (.app2 (.shl ⟨.b, .w64⟩)
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param strideOff .w64)) t6 t2)
        (.const 2))) =
    some ((base + (stride * ((t : ℤ) + (iter : ℤ) * 256) + (cx : ℤ)) * 4) % 2 ^ 64) := by
  have hb : evalInt env M (.var (.param baseOff .w64)) = some base := by simp [evalInt, SymTerm.evalVal, hbase]
  have hs : evalInt env M (.var (.param strideOff .w64)) = some stride := by simp [evalInt, SymTerm.evalVal, hstride]
  have ht2 := evalInt_t2 (M := M) hcx hcx_lt
  have hmad : evalInt env M (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param strideOff .w64)) t6 t2) =
      some ((stride * ((t : ℤ) + (iter : ℤ) * 256) + (cx : ℤ)) % 2 ^ 64) :=
    evalInt_madLo64 (bas := .s) hs ht6 ht2
  have hshl : evalInt env M (.app2 (.shl ⟨.b, .w64⟩)
      (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param strideOff .w64)) t6 t2) (.const 2)) =
      some (((stride * ((t : ℤ) + (iter : ℤ) * 256) + (cx : ℤ)) * 4) % 2 ^ 64) := by
    change evalInt env M (.app2 (.shl ⟨.b, .w64⟩) _ (.const ((2 : Nat) : ℤ))) = _
    rw [evalInt_shl64 (bas := .b) (k := 2) (by decide) hmad]
    congr 1; rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; rfl
  rw [evalInt_add64 (bas := .s) hb hshl]
  congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

/-! ## 4. Unconditional `OutputPlaces`, `WritesLand`, `OneWriter`, `ElementsWritten` -/

theorem output_places : summary.OutputPlaces (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ M₁ sz s i cuts hL _ _ hpre _ _ _ _ layout hlay view hview f_layout hfl idx
  dsimp only [MemSpec.of, memSpec, DSinkReduceKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  dsimp only at hview
  cases hview with
  | head =>
    injection hfl with hfl_eq; subst hfl_eq
    obtain ⟨h, ⟨⟩⟩ := idx
    have F := extractPre hL hpre
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
      params, binding, h_dsink_st0_str, h_dsink_st0_val, F.hint_64]
  | tail _ hmem => cases hmem

theorem writes_land : summary.WritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL _ _ hpre _ w hw
  have F := extractPre hL hpre
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw
  intro cid t hgrid
  refine ⟨trivial, ?_⟩
  intro iter hiter hgd layout hlay
  obtain rfl : iter = 0 := hiter
  have hcx_lt : cid.x < sz.H := by have := hgrid.1; rw [F.hgx] at this; exact this
  have hcx_lt31 : cid.x < 2 ^ 31 := lt_trans hcx_lt F.hH_lt
  have hcx : cutIterEnv cuts L cid t none 0 (.sreg .ctaidX) = some (.int cid.x) := by
    simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
  have hp64 : cutIterEnv cuts L cid t none 0 (.param 64 .w64) = some (.int (paramInt L 64 .w64)) := by
    simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_64]
  dsimp only [MemSpec.of, memSpec, DSinkReduceKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [(cid.x : ℤ)], ?_, ((paramInt L 64 .w64 + (cid.x : ℤ) * 2) % 2 ^ 64), ?_,
    by decide, by decide, Or.inl ?_⟩
  · simp [ViewElem.indicesAt, evalInt, SymTerm.evalVal, hcx]
  · have ht2 := evalInt_t2 (M := M₀) hcx hcx_lt31
    have h64 : evalInt (cutIterEnv cuts L cid t none 0) M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
      simp [evalInt, SymTerm.evalVal, hp64]
    have hshl : evalInt (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.shl ⟨.b, .w64⟩) t2 (.const 1)) =
        some (((cid.x : ℤ) * 2) % 2 ^ 64) := by
      change evalInt _ _ (.app2 (.shl ⟨.b, .w64⟩) t2 (.const ((1 : Nat) : ℤ))) = _
      exact evalInt_shl64 (bas := .b) (k := 1) (by decide) ht2
    rw [evalInt_add64 (bas := .s) h64 hshl]
    congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  · intro j hj
    dsimp only at hj
    obtain rfl : j = 0 := by omega
    simp only [bumpLast, Nat.cast_zero, add_zero]
    refine ⟨?_, ?_⟩
    · simp only [Spec.Shape.InShape, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      exact ⟨⟨by omega, by omega⟩, trivial⟩
    · intro e he
      obtain ⟨h, ⟨⟩⟩ := e
      dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts] at he
      injection he with he1
      have hheq : (h : ℕ) = cid.x := by omega
      refine ⟨paramInt L 64 .w64 + (cid.x : ℤ) * 2, .float .bf16, .w16, ?_, rfl, rfl, ?_, Or.inl trivial⟩
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
          params, binding, h_dsink_st0_str, h_dsink_st0_val, F.hint_64, hheq]
        rfl
      · rw [zero_mul, sub_zero]

theorem one_writer : summary.OneWriter (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL _ _ hpre _ _ w₁ hw₁ w₂ hw₂ cid cid' t t' iter₁ iter₂ a₁ a₂
    hg hg' hit₁ hit₂ hgd₁ hgd₂ ha₁ ha₂ hmeet
  have F := extractPre hL hpre
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
  subst hw₁; subst hw₂
  dsimp only at hmeet
  obtain rfl : iter₁ = 0 := hit₁
  obtain rfl : iter₂ = 0 := hit₂
  have hcx_lt : cid.x < sz.H := by have := hg.1; rw [F.hgx] at this; exact this
  have hcx'_lt : cid'.x < sz.H := by have := hg'.1; rw [F.hgx] at this; exact this
  have eval_waddr : ∀ (c : Dim3) (u : ℕ), c.x < sz.H →
      evalInt (cutIterEnv cuts L c u none 0) M₀
        (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 64 .w64)) (.app2 (.shl ⟨.b, .w64⟩) t2 (.const 1))) =
      some ((paramInt L 64 .w64 + (c.x : ℤ) * 2) % 2 ^ 64) := by
    intro c u hcx_l
    have hcx : cutIterEnv cuts L c u none 0 (.sreg .ctaidX) = some (.int c.x) := by
      simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
    have hp64 : cutIterEnv cuts L c u none 0 (.param 64 .w64) = some (.int (paramInt L 64 .w64)) := by
      simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_64]
    have ht2 := evalInt_t2 (M := M₀) hcx (lt_trans hcx_l F.hH_lt)
    have h64 : evalInt (cutIterEnv cuts L c u none 0) M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
      simp [evalInt, SymTerm.evalVal, hp64]
    have hshl : evalInt (cutIterEnv cuts L c u none 0) M₀ (.app2 (.shl ⟨.b, .w64⟩) t2 (.const 1)) =
        some (((c.x : ℤ) * 2) % 2 ^ 64) := by
      change evalInt _ _ (.app2 (.shl ⟨.b, .w64⟩) t2 (.const ((1 : Nat) : ℤ))) = _
      exact evalInt_shl64 (bas := .b) (k := 1) (by decide) ht2
    rw [evalInt_add64 (bas := .s) h64 hshl]
    congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [eval_waddr cid t hcx_lt, Option.some.injEq] at ha₁
  rw [eval_waddr cid' t' hcx'_lt, Option.some.injEq] at ha₂
  subst ha₁; subst ha₂
  have hcx_eq : cid.x = cid'.x := by
    have h1 := F.h64_0; have h2 := F.h64_lt; have hH := F.hH_lt
    have ha1_nn : 0 ≤ (paramInt L 64 .w64 + (cid.x : ℤ) * 2) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
    have ha2_nn : 0 ≤ (paramInt L 64 .w64 + (cid'.x : ℤ) * 2) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
    have hdiff_lt : -2 < ((paramInt L 64 .w64 + (cid.x : ℤ) * 2) % 2 ^ 64) -
                          ((paramInt L 64 .w64 + (cid'.x : ℤ) * 2) % 2 ^ 64) ∧
                    ((paramInt L 64 .w64 + (cid.x : ℤ) * 2) % 2 ^ 64) -
                          ((paramInt L 64 .w64 + (cid'.x : ℤ) * 2) % 2 ^ 64) < 2 := by
      rcases hmeet with heq | ⟨hlt1, hlt2⟩ <;> omega
    by_cases hw1 : paramInt L 64 .w64 + (cid.x : ℤ) * 2 < 2 ^ 64 <;>
    by_cases hw2 : paramInt L 64 .w64 + (cid'.x : ℤ) * 2 < 2 ^ 64
    · rw [Int.emod_eq_of_lt (by omega) hw1, Int.emod_eq_of_lt (by omega) hw2] at hdiff_lt; omega
    · have hm2 : (paramInt L 64 .w64 + (cid'.x : ℤ) * 2) % 2 ^ 64 =
          paramInt L 64 .w64 + (cid'.x : ℤ) * 2 - 2 ^ 64 := by
        have := Int.emod_eq_of_lt (a := paramInt L 64 .w64 + (cid'.x : ℤ) * 2 - 2 ^ 64) (b := 2 ^ 64) (by omega) (by omega)
        rwa [Int.sub_emod_right] at this
      rw [Int.emod_eq_of_lt (by omega) hw1, hm2] at hdiff_lt; omega
    · have hm1 : (paramInt L 64 .w64 + (cid.x : ℤ) * 2) % 2 ^ 64 =
          paramInt L 64 .w64 + (cid.x : ℤ) * 2 - 2 ^ 64 := by
        have := Int.emod_eq_of_lt (a := paramInt L 64 .w64 + (cid.x : ℤ) * 2 - 2 ^ 64) (b := 2 ^ 64) (by omega) (by omega)
        rwa [Int.sub_emod_right] at this
      rw [hm1, Int.emod_eq_of_lt (by omega) hw2] at hdiff_lt; omega
    · have hm1 : (paramInt L 64 .w64 + (cid.x : ℤ) * 2) % 2 ^ 64 =
          paramInt L 64 .w64 + (cid.x : ℤ) * 2 - 2 ^ 64 := by
        have := Int.emod_eq_of_lt (a := paramInt L 64 .w64 + (cid.x : ℤ) * 2 - 2 ^ 64) (b := 2 ^ 64) (by omega) (by omega)
        rwa [Int.sub_emod_right] at this
      have hm2 : (paramInt L 64 .w64 + (cid'.x : ℤ) * 2) % 2 ^ 64 =
          paramInt L 64 .w64 + (cid'.x : ℤ) * 2 - 2 ^ 64 := by
        have := Int.emod_eq_of_lt (a := paramInt L 64 .w64 + (cid'.x : ℤ) * 2 - 2 ^ 64) (b := 2 ^ 64) (by omega) (by omega)
        rwa [Int.sub_emod_right] at this
      rw [hm1, hm2] at hdiff_lt; omega
  refine ⟨by rw [hcx_eq], rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
  simp [ViewElem.indicesAt, evalInt, SymTerm.evalVal, cutIterEnv, cutThreadEnv, withCutVal,
    threadEnv, LoopSummary.envAt, hcx_eq]

theorem elements_written : summary.ElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k hk L M₀ sz s i cuts hL _ _ hpre _ layout hlay view hview idx
  have F := extractPre hL hpre
  dsimp only [MemSpec.of, memSpec, DSinkReduceKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  dsimp only at hview
  cases k with
  | succ k' => exact nomatch hview
  | zero =>
    injection hview with hview_eq
    subst hview_eq
    obtain ⟨h, ⟨⟩⟩ := idx
    have hh_lt : (h : ℕ) < sz.H := h.isLt
    have hh_lt31 : (h : ℕ) < 2 ^ 31 := lt_trans hh_lt F.hH_lt
    refine ⟨_, List.mem_cons_self, rfl, ⟨h.val, 0, 0⟩, 0, 0, ?_, ?_, rfl, ?_, by dsimp [runPos]; omega, ?_⟩
    · unfold WriteEventSummary.writerAt
      let wenv : Var → Option (Val 𝕜) := withCutVal cuts (atIndices (launchEnv L) [(h.val : ℤ)])
      have hidx0 : evalInt wenv M₀ (.var (.outIndex 0)) = some (h.val : ℤ) := by
        simp [evalInt, SymTerm.evalVal, wenv, withCutVal, atIndices]
      have hmul : evalInt wenv M₀
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 2)) = some ((h.val : ℤ) * 2) := by
        rw [evalInt_mulLo64 (bas := .s) hidx0 (evalInt_const _ _ 2)]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
      have hdiv : evalInt wenv M₀
          (.app2 (.ibin .div ⟨.u, .w64⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 2)) (.const 2)) =
          some (h.val : ℤ) := by
        rw [evalInt_div_u64 (d := (2 : ℤ)) hmul (by omega) (by omega) (by decide)]
        congr 1; omega
      change (do
        let ok ← [SymTerm.const 1].allM (fun d => do
          let v ← evalInt wenv M₀ d
          pure (v == 1))
        if ok then
          let cx ← ([(Var.sreg SReg.ctaidX, SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 2))
            (SymTerm.const 2))].lookup (Var.sreg SReg.ctaidX)).mapM (fun t => do
              let v ← evalInt wenv M₀ t
              pure v.toNat)
          let cy ← ([].lookup (Var.sreg SReg.ctaidY)).mapM (fun t => do
              let v ← evalInt wenv M₀ t
              pure v.toNat)
          let cz ← ([].lookup (Var.sreg SReg.ctaidZ)).mapM (fun t => do
              let v ← evalInt wenv M₀ t
              pure v.toNat)
          let tv ← evalInt wenv M₀ (SymTerm.const 0)
          pure (Dim3.mk (cx.getD 0) (cy.getD 0) (cz.getD 0), tv.toNat, 0)
        else none) = some (⟨h.val, 0, 0⟩, 0, 0)
      simp only [List.allM_cons, List.allM_nil, List.lookup, Option.mapM, bind, Option.bind_eq_bind,
        Option.bind_some, pure, evalInt_const, hdiv, beq_self_eq_true, Bool.and_true, ↓reduceIte,
        Int.toNat_natCast, Option.getD_some, Option.getD_none]
      rfl
    · exact ⟨by rw [F.hgx]; exact hh_lt, by dsimp; rw [F.hgy]; decide, by dsimp; rw [F.hgz]; decide, by decide⟩
    · have htid : cutIterEnv cuts L ⟨h.val, 0, 0⟩ 0 none 0 .tid = some (.int 0) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
      have h1 : evalInt (cutIterEnv cuts L ⟨h.val, 0, 0⟩ 0 none 0) M₀ (.var .tid) = some 0 := by
        simp [evalInt, SymTerm.evalVal, htid]
      have hne : evalInt (cutIterEnv cuts L ⟨h.val, 0, 0⟩ 0 none 0) M₀
          (.app2 (.setp .ne ⟨.b, .w32⟩) (.var .tid) (.const 0)) = some 0 := by
        rw [evalInt_setp_b h1 (evalInt_const _ _ 0)]; rfl
      have hnot : evalInt (cutIterEnv cuts L ⟨h.val, 0, 0⟩ 0 none 0) M₀
          (.app1 .pnot (.app2 (.setp .ne ⟨.b, .w32⟩) (.var .tid) (.const 0))) = some 1 := by
        rw [evalInt_pnot hne]; rfl
      have ht1 := evalInt_t1 (M := M₀) htid (by decide)
      exact (holdsIn_pbin_and_iff hnot ht1).mpr ⟨rfl, rfl⟩
    · dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts]
      simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, bind,
        Option.bind_some, pure, evalInt, SymTerm.evalVal, cutIterEnv, cutThreadEnv, withCutVal,
        threadEnv, LoopSummary.envAt, Option.map_some, Option.some.injEq, bumpLast, runPos,
        List.getLastD, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero]
      rfl

/-! ## 5. Conditional `ReadEventsLand` & `AllStructuralUnder SafeFromRowWrap` -/

theorem read_events_land_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeFromRowWrap L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ summary.reads, summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts r := by
  intro L M₀ sz s i cuts hSafe hL _ _ hpre _ r hr
  have F := extractPre hL hpre
  have hSafeR : sz.R ≤ 2 ^ 31 - 256 := hSafe
  have sink_read_lands : ∀ (gd : SymTerm),
      summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
        { site := 14, guard := gd, addr := t3, bytes := 2, loop := none,
          lift := .elems ({ view := 2, indices := [.var (.sreg .ctaidX)] }) 1, cells := [] } := by
    intro gd cid t hgrid
    refine ⟨trivial, ?_⟩
    intro iter hiter _ layout hlay
    obtain rfl : iter = 0 := hiter
    have hcx_lt : cid.x < sz.H := by have := hgrid.1; rw [F.hgx] at this; exact this
    have hcx_lt31 : cid.x < 2 ^ 31 := lt_trans hcx_lt F.hH_lt
    have hcx : cutIterEnv cuts L cid t none 0 (.sreg .ctaidX) = some (.int cid.x) := by
      simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
    have hp48 : cutIterEnv cuts L cid t none 0 (.param 48 .w64) = some (.int (paramInt L 48 .w64)) := by
      simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_48]
    dsimp only [MemSpec.of, memSpec, DSinkReduceKernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [(cid.x : ℤ)], ?_, ((paramInt L 48 .w64 + (cid.x : ℤ) * 2) % 2 ^ 64),
      evalInt_t3 F hcx hp48 hcx_lt31, by decide, ?_⟩
    · simp [ViewElem.indicesAt, evalInt, SymTerm.evalVal, hcx]
    · intro j hj
      obtain rfl : j = 0 := by omega
      simp only [bumpLast, Nat.cast_zero, add_zero]
      refine ⟨Or.inr ?_, ?_⟩
      · simp only [Spec.Shape.InShape, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
        exact ⟨⟨by omega, by omega⟩, trivial⟩
      · intro e he
        obtain ⟨h, ⟨⟩⟩ := e
        dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
          Spec.Shape.Index.toInts] at he
        injection he with he1
        have hheq : (h : ℕ) = cid.x := by omega
        refine ⟨paramInt L 48 .w64 + (cid.x : ℤ) * 2, .float .bf16, .w16, ?_, rfl, rfl, ?_, Or.inl trivial⟩
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
            params, binding, h_sink_st0_str, h_sink_st0_val, F.hint_48, hheq]
          rfl
        · rw [zero_mul, sub_zero]
  have loop_trips_counted : ∀ (cid : Dim3) (t : ℕ), InGrid L summary.ntid cid t →
      LoopSummary.TripsCounted (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 })
        (cutThreadEnv cuts L cid t) M₀ := by
    intro cid t hgrid
    have ht_lt : t < 256 := hgrid.2.2.2
    have htid : cutThreadEnv cuts L cid t .tid = some (.int t) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    have hp8 : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (paramInt L 8 .w32)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    intro _
    obtain ⟨_, _, _, ht11⟩ := evalInt_t8_t9_t10_t11 F (M := M₀) htid hp8 ht_lt
    rw [holdsIn_iff_evalInt ht11]
    simp [safe_tripsHold ht_lt hSafeR]
  have loop_read_lands : ∀ (site : Nat) (gd : SymTerm) (vIdx : Nat) (baseOff strideOff : Nat),
      (vIdx = 1 ∧ baseOff = 24 ∧ strideOff = 40) ∨ (vIdx = 0 ∧ baseOff = 0 ∧ strideOff = 16) →
      (∀ (cid : Dim3) (t iter : ℕ), t < 256 →
        HoldsIn (cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter) M₀ gd →
        HoldsIn (cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter) M₀ t4) →
      summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
        { site := site, guard := gd,
          addr := .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param baseOff .w64))
            (.app2 (.shl ⟨.b, .w64⟩) (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param strideOff .w64)) t6 t2) (.const 2)),
          bytes := 4,
          loop := some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 },
          lift := .elems ({ view := vIdx, indices := [.var (.sreg .ctaidX), t12] }) 1,
          cells := [] } := by
    intro site gd vIdx baseOff strideOff hvcase hgd_t4 cid t hgrid
    refine ⟨loop_trips_counted cid t hgrid, ?_⟩
    intro iter hiter hgd layout hlay
    have ht_lt : t < 256 := hgrid.2.2.2
    have hcx_lt : cid.x < sz.H := by have := hgrid.1; rw [F.hgx] at this; exact this
    have hcx_lt31 : cid.x < 2 ^ 31 := lt_trans hcx_lt F.hH_lt
    have htid_th : cutThreadEnv cuts L cid t .tid = some (.int t) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    have hp8_th : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (paramInt L 8 .w32)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8]
    have htid : cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter .tid = some (.int t) := by
      simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
    have hcx : cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter (.sreg .ctaidX) = some (.int cid.x) := by
      simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
    have hiter_v : cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter (.iter 0) = some (.int iter) := by
      simp [cutIterEnv, LoopSummary.envAt]
    have hp8 : cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter (.param 8 .w32) = some (.int (paramInt L 8 .w32)) := by
      simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_8]
    obtain ⟨n, hn, hiter_lt_n⟩ := hiter
    obtain ⟨_, _, ht10, _⟩ := evalInt_t8_t9_t10_t11 F (M := M₀) htid_th hp8_th ht_lt
    rw [ht10, Option.some.injEq] at hn; subst hn
    have ht4_holds : HoldsIn (cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter) M₀ t4 :=
      hgd_t4 cid t iter ht_lt hgd
    have ht4_ev := evalInt_t4 F (M := M₀) htid hp8 ht_lt
    rw [holdsIn_iff_evalInt ht4_ev] at ht4_holds
    have ht_lt_R : (t : ℤ) < sz.R := by by_contra hge; simp [hge] at ht4_holds
    have hrow_lt : t + 256 * iter < sz.R := row_lt_of_iter_lt ht_lt F.hR_lt ht_lt_R hiter_lt_n
    have hrow_lt31 : t + 256 * iter < 2 ^ 31 := lt_trans hrow_lt F.hR_lt
    obtain ⟨ht6, ht12⟩ := evalInt_t6_t12 (M := M₀) htid hiter_v ht_lt hrow_lt31
    dsimp only [MemSpec.of, memSpec, DSinkReduceKernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rcases hvcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hp24 : cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter (.param 24 .w64) = some (.int (paramInt L 24 .w64)) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_24]
      have hp40 : cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter (.param 40 .w64) = some (.int (paramInt L 40 .w64)) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_40]
      have haddr := evalInt_mad_addr hp24 hp40 hcx ht6 hcx_lt31
      refine ⟨_, rfl, _, rfl, [(cid.x : ℤ), (iter : ℤ) * 256 + (t : ℤ)], ?_,
        ((paramInt L 24 .w64 + (paramInt L 40 .w64 * ((t : ℤ) + (iter : ℤ) * 256) + (cid.x : ℤ)) * 4) % 2 ^ 64),
        haddr, by decide, ?_⟩
      · dsimp only [ViewElem.indicesAt]
        simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind_eq_bind, ht12, Option.bind_some, pure]
        simp [evalInt, SymTerm.evalVal, hcx]
      · intro j hj
        obtain rfl : j = 0 := by omega
        simp only [bumpLast, Nat.cast_zero, add_zero]
        refine ⟨Or.inr ?_, ?_⟩
        · simp only [Spec.Shape.InShape, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
        · intro e he
          obtain ⟨h, r, ⟨⟩⟩ := e
          dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
            Spec.Shape.Index.toInts] at he
          injection he with he1 he_tail
          injection he_tail with he2
          refine ⟨paramInt L 24 .w64 + ((r.val : ℤ) * signedBits .w64 (paramInt L 40 .w64) + (h.val : ℤ)) * 4,
            .float .fp32, .w32, ?_, rfl, rfl, ?_, Or.inl trivial⟩
          · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
              params, binding, h_lse_st0_str, h_lse_st0_val, h_lse_st1_str, h_lse_st1_val, F.hint_24, F.hint_40]
            rfl
          · rw [zero_mul, sub_zero]
            have hreqZ : (r.val : ℤ) = (t : ℤ) + (iter : ℤ) * 256 := by omega
            have hheqZ : (h.val : ℤ) = (cid.x : ℤ) := by omega
            rw [hreqZ, hheqZ]
            exact addr_mod_eq_signed (paramInt L 24 .w64) (paramInt L 40 .w64) ((t : ℤ) + (iter : ℤ) * 256) (cid.x : ℤ) F.h40_0 F.h40_lt
    · have hp0 : cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter (.param 0 .w64) = some (.int (paramInt L 0 .w64)) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_0]
      have hp16 : cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter (.param 16 .w64) = some (.int (paramInt L 16 .w64)) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_16]
      have haddr := evalInt_mad_addr hp0 hp16 hcx ht6 hcx_lt31
      refine ⟨_, rfl, _, rfl, [(cid.x : ℤ), (iter : ℤ) * 256 + (t : ℤ)], ?_,
        ((paramInt L 0 .w64 + (paramInt L 16 .w64 * ((t : ℤ) + (iter : ℤ) * 256) + (cid.x : ℤ)) * 4) % 2 ^ 64),
        haddr, by decide, ?_⟩
      · dsimp only [ViewElem.indicesAt]
        simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind_eq_bind, ht12, Option.bind_some, pure]
        simp [evalInt, SymTerm.evalVal, hcx]
      · intro j hj
        obtain rfl : j = 0 := by omega
        simp only [bumpLast, Nat.cast_zero, add_zero]
        refine ⟨Or.inr ?_, ?_⟩
        · simp only [Spec.Shape.InShape, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
        · intro e he
          obtain ⟨h, r, ⟨⟩⟩ := e
          dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
            Spec.Shape.Index.toInts] at he
          injection he with he1 he_tail
          injection he_tail with he2
          refine ⟨paramInt L 0 .w64 + ((r.val : ℤ) * signedBits .w64 (paramInt L 16 .w64) + (h.val : ℤ)) * 4,
            .float .fp32, .w32, ?_, rfl, rfl, ?_, Or.inl trivial⟩
          · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
              params, binding, h_dpsum_st0_str, h_dpsum_st0_val, h_dpsum_st1_str, h_dpsum_st1_val, F.hint_0, F.hint_16]
            rfl
          · rw [zero_mul, sub_zero]
            have hreqZ : (r.val : ℤ) = (t : ℤ) + (iter : ℤ) * 256 := by omega
            have hheqZ : (h.val : ℤ) = (cid.x : ℤ) := by omega
            rw [hreqZ, hheqZ]
            exact addr_mod_eq_signed (paramInt L 0 .w64) (paramInt L 16 .w64) ((t : ℤ) + (iter : ℤ) * 256) (cid.x : ℤ) F.h16_0 F.h16_lt
  have hand_t4_of_int : ∀ {b : SymTerm} {cid : Dim3} {t iter : ℕ} {zb : ℤ}, t < 256 →
      let env := cutIterEnv cuts L cid t (some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }) iter
      evalInt env M₀ b = some zb →
      HoldsIn env M₀ (.app2 (.pbin .and) t4 b) → HoldsIn env M₀ t4 := by
    intro b cid t iter zb ht env hb hgd
    have htid : env .tid = some (.int t) := by
      simp [env, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
    have hp8 : env (.param 8 .w32) = some (.int (paramInt L 8 .w32)) := by
      simp [env, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_8]
    have ht4_ev := evalInt_t4 F (M := M₀) htid hp8 ht
    rw [holdsIn_iff_evalInt ht4_ev]
    exact ((holdsIn_pbin_and_iff ht4_ev hb).mp hgd).1
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sink_read_lands t1
  · exact loop_read_lands 25 t5 1 24 40 (Or.inl ⟨rfl, rfl, rfl⟩) (fun cid t iter ht h =>
      hand_t4_of_int ht (evalInt_t1 (M := M₀) (by simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]) ht) h)
  · exact loop_read_lands 29 t5 0 0 16 (Or.inr ⟨rfl, rfl, rfl⟩) (fun cid t iter ht h =>
      hand_t4_of_int ht (evalInt_t1 (M := M₀) (by simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]) ht) h)
  · exact sink_read_lands t0
  · exact loop_read_lands 25 t14 1 24 40 (Or.inl ⟨rfl, rfl, rfl⟩) (fun cid t iter ht h =>
      hand_t4_of_int ht (evalInt_t0 (M := M₀) (by simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]) ht) h)
  · exact loop_read_lands 29 t14 0 0 16 (Or.inr ⟨rfl, rfl, rfl⟩) (fun cid t iter ht h =>
      hand_t4_of_int ht (evalInt_t0 (M := M₀) (by simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]) ht) h)

/-- Full Structural Correctness Bundle under `SafeFromRowWrap` (`sz.R ≤ 2 ^ 31 - 256`). -/
theorem all_structural_safe :
    summary.AllStructuralUnder (memSpec (𝕜 := 𝕜)) SafeFromRowWrap where
  view_forms := view_forms
  output_places := fun L M₀ M₁ sz s i cuts _ => output_places L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => cuts_hold L M₀ sz s i cuts
  writes_land := fun L M₀ sz s i cuts _ => writes_land L M₀ sz s i cuts
  read_events_land := read_events_land_safe
  one_writer := fun L M₀ sz s i cuts _ => one_writer L M₀ sz s i cuts
  elements_written := fun k hk L M₀ sz s i cuts _ => elements_written k hk L M₀ sz s i cuts



/-! ## 7. Axiom Audit -/

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms output_places
#print axioms writes_land
#print axioms one_writer
#print axioms elements_written
#print axioms read_events_land_safe
#print axioms all_structural_safe

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.Structural
