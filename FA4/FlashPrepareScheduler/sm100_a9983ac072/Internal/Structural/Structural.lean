import FA4.FlashPrepareScheduler.sm100_a9983ac072.Internal.Structural.Summary

/-!
# Release-Clean `ProofCore` Structural Certificate & Counterexample Disproofs: FA-4 `FlashPrepareScheduler` (sm100)

Proves:
1. Unconditional `launch_fits_of_cuda`, `view_forms`, `cuts_hold`, `read_events_land`,
   `output_places`, and `one_writer`.
2. `writes_land_safe`, `elements_written_safe`, and `all_structural_safe`
   (`AllStructuralUnder SafeFromPrepareSchedulerBugs`) under the exact tight safe domain
   `SafeFromPrepareSchedulerBugs : 1 ≤ sz.B ∧ sz.B ≤ 2147483584` (`2164802 * 992 = 2^31 - 64`).
3. **Formal Counterexample Disproof 1** (`not_elements_written_empty_batch`):
   proves `¬ summary.ElementsWritten (memSpec (𝕜 := ℝ))` at `sz.B = 0`, where
   `gridDim.x = (0 + 991) / 992 = 0` launches zero CTAs so `tile_count_semaphore` is never written.
4. **Formal Counterexample Disproof 2** (`not_writes_land_batch_idx_overflow`):
   proves `¬ summary.WritesLand (memSpec (𝕜 := ℝ))` at `sz.B = 2147483585` (`2164802 * 992 + 1`),
   where CTA `⟨2164802, 0, 0⟩`, thread `66` (warp 2, lane 2) overflows 32-bit signed `batch_idx`
   (`t2 = 2^31`, signed `-2^31 < B`), passing the guard `t3` while indexing `t5 = 2^31 ≥ B`
   and writing ~8 GiB below the output buffers.

Strictly `ProofCore`-only (0 `Check`, 0 `ErrorBound`, 0 SMT, 0 `sorryAx`, 0 `native_decide`).
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 200000
set_option linter.unusedSectionVars false

namespace FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.sm100_a9983ac072.Structural

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open kernel_cutlass_kernel_flash_attncuteprepare_schedulerFlashPrepareScheduler_object_at_____tensorptri32_gmem_o_1_tensorptri32_gmem_o_1_None_None_None_None__70__FastDivmodDivisorV2divisor128_0
open CuTe.flash_attention_4.src.flash_attn.cute.prepare_scheduler

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Safe Domain Predicate & Unconditional Launch / View / Cuts / Reads / OutputPlaces / OneWriter -/

/-- Exact tight bug-free batch-size domain for `FlashPrepareScheduler`:
- `1 ≤ sz.B` ensures `gridDim.x = (B + 991) / 992 ≥ 1` so `tile_count_semaphore` is initialized;
- `sz.B ≤ 2147483584` (`2164802 * 992`) ensures `ctaid.x * 992 + warp * 31 + lane < 2^31` for
  every thread in the grid, preventing signed 32-bit `batch_idx` wraparound in `mad.lo.s32`. -/
def SafeFromPrepareSchedulerBugs (_L : Launch 𝕜) (_M₀ : Mem 𝕜) (sz : Sizes) : Prop :=
  1 ≤ sz.B ∧ sz.B ≤ 2147483584

theorem launch_fits_of_cuda {L : Launch 𝕜} (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  refine summary.launchFits_of_cuda (S := memSpec (𝕜 := 𝕜)) rfl ?_ hL
  intro p hp
  have hp' : p ∈ [(48, Width.w32), (16, Width.w64), (32, Width.w64), (96, Width.w64),
                  (112, Width.w64), (128, Width.w64), (144, Width.w64)] := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"num_batch", _, 0, .int .w32 true, params[5], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mCuSeqlensQ", _, 0, .pointer (.int .w32 true), params[3], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mCuSeqlensK", _, 0, .pointer (.int .w32 true), params[4], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"tile_count_semaphore", _, 0, .pointer (.int .w32 true), params[12], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"num_m_blocks_ptr", _, 0, .pointer (.int .w32 true), params[13], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"num_splits_dynamic_ptr", _, 0, .pointer (.int .w32 true), params[14], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"num_nheads_in_l2_ptr", _, 0, .pointer (.int .w32 true), params[15], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, FlashPrepareScheduler_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts _ _ _ _ _ cl hcl
  exact nomatch hcl

theorem read_events_land : summary.ReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts _ _ _ _ _ r hr
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> trivial

/-! ## 2. Precondition Extraction & Layout Evaluators -/

private structure PreFacts (L : Launch 𝕜) (sz : Sizes) where
  hntid     : L.ntid = some ⟨1024, 1, 1⟩
  hload_48  : MemRead.load L.param 48 .w32 = some (.int (paramInt L 48 .w32))
  hint_48   : MemRead.intAt? L.param 48 .w32 = some (paramInt L 48 .w32)
  h48_eq    : paramInt L 48 .w32 = (sz.B : ℤ)
  hB_lt     : sz.B < 2 ^ 31
  hload_96  : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hint_96   : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  h96_0     : 0 ≤ paramInt L 96 .w64
  h96_lt    : paramInt L 96 .w64 < 2 ^ 64
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  h112_0    : 0 ≤ paramInt L 112 .w64
  h112_lt   : paramInt L 112 .w64 < 2 ^ 64
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  h128_0    : 0 ≤ paramInt L 128 .w64
  h128_lt   : paramInt L 128 .w64 < 2 ^ 64
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  h144_0    : 0 ≤ paramInt L 144 .w64
  h144_lt   : paramInt L 144 .w64 < 2 ^ 64
  hgx       : L.nctaid.x = (sz.B + 991) / 992
  hgy       : L.nctaid.y = 1
  hgz       : L.nctaid.z = 1

private theorem h_nmb_st0_str :
    ((Layout.Expr.var "num_m_blocks_ptr.stride").get (Layout.Expr.lit 0)).toString = "num_m_blocks_ptr.stride[0]" := rfl
private theorem h_nmb_st0_val : binding "num_m_blocks_ptr.stride[0]" = some (.compileTime 1) := rfl
private theorem h_nsd_st0_str :
    ((Layout.Expr.var "num_splits_dynamic_ptr.stride").get (Layout.Expr.lit 0)).toString = "num_splits_dynamic_ptr.stride[0]" := rfl
private theorem h_nsd_st0_val : binding "num_splits_dynamic_ptr.stride[0]" = some (.compileTime 1) := rfl
private theorem h_nhl_st0_str :
    ((Layout.Expr.var "num_nheads_in_l2_ptr.stride").get (Layout.Expr.lit 0)).toString = "num_nheads_in_l2_ptr.stride[0]" := rfl
private theorem h_nhl_st0_val : binding "num_nheads_in_l2_ptr.stride[0]" = some (.compileTime 1) := rfl
private theorem h_cuq_st0_str :
    ((Layout.Expr.var "mCuSeqlensQ.stride").get (Layout.Expr.lit 0)).toString = "mCuSeqlensQ.stride[0]" := rfl
private theorem h_cuq_st0_val : binding "mCuSeqlensQ.stride[0]" = some (.compileTime 1) := rfl
private theorem h_cuk_st0_str :
    ((Layout.Expr.var "mCuSeqlensK.stride").get (Layout.Expr.lit 0)).toString = "mCuSeqlensK.stride[0]" := rfl
private theorem h_cuk_st0_val : binding "mCuSeqlensK.stride[0]" = some (.compileTime 1) := rfl

private theorem extractPre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params
      (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L sz := by
  have ⟨h48_l, h48_i, h48_0, h48_lt⟩ := hL.intParam_facts (off := 48) (w := .w32) (by decide) (by decide)
  have ⟨h96_l, h96_i, h96_0, h96_lt⟩ := hL.intParam_facts (off := 96) (w := .w64) (by decide) (by decide)
  have ⟨h112_l, h112_i, h112_0, h112_lt⟩ := hL.intParam_facts (off := 112) (w := .w64) (by decide) (by decide)
  have ⟨h128_l, h128_i, h128_0, h128_lt⟩ := hL.intParam_facts (off := 128) (w := .w64) (by decide) (by decide)
  have ⟨h144_l, h144_i, h144_0, h144_lt⟩ := hL.intParam_facts (off := 144) (w := .w64) (by decide) (by decide)
  have hntid : L.ntid = some ⟨1024, 1, 1⟩ := hL.1
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashPrepareScheduler_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB_in, _, _, _, _, _, hG_in⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, h48_i] at hB_in hG_in
  have hB_raw : signedBits .w32 (paramInt L 48 .w32) = (sz.B : ℤ) := by omega
  have h48_eq : paramInt L 48 .w32 = (sz.B : ℤ) ∧ sz.B < 2 ^ 31 := by
    have hnn : 0 ≤ signedBits .w32 (paramInt L 48 .w32) := by omega
    have ⟨hlt, hs⟩ := (signedBits_nonneg_iff_of_fits h48_0 h48_lt).mp hnn
    exact ⟨by omega, by simp [Width.bits] at hlt; omega⟩
  rw [hB_raw] at hG_in
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hG_in
  exact {
    hntid := hntid
    hload_48 := h48_l, hint_48 := h48_i, h48_eq := h48_eq.1, hB_lt := h48_eq.2
    hload_96 := h96_l, hint_96 := h96_i, h96_0 := h96_0, h96_lt := h96_lt
    hload_112 := h112_l, hint_112 := h112_i, h112_0 := h112_0, h112_lt := h112_lt
    hload_128 := h128_l, hint_128 := h128_i, h128_0 := h128_0, h128_lt := h128_lt
    hload_144 := h144_l, hint_144 := h144_i, h144_0 := h144_0, h144_lt := h144_lt
    hgx := by omega, hgy := by omega, hgz := by omega
  }

theorem output_places : summary.OutputPlaces (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ M₁ sz s i cuts hL _ _ hpre _ _ _ _ layout hlay view hview f_layout hfl idx
  have F := extractPre hL hpre
  dsimp only [MemSpec.of, memSpec, FlashPrepareScheduler_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  dsimp only at hview
  cases hview with
  | head =>
    injection hfl with hfl_eq; subst hfl_eq
    obtain ⟨b, ⟨⟩⟩ := idx
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
      params, binding, h_nmb_st0_str, h_nmb_st0_val, F.hint_112]
  | tail _ hview =>
    cases hview with
    | head =>
      injection hfl with hfl_eq; subst hfl_eq
      obtain ⟨b, ⟨⟩⟩ := idx
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
        params, binding, h_nsd_st0_str, h_nsd_st0_val, F.hint_128]
    | tail _ hview =>
      cases hview with
      | head =>
        injection hfl with hfl_eq; subst hfl_eq
        obtain ⟨b, ⟨⟩⟩ := idx
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
          params, binding, h_nhl_st0_str, h_nhl_st0_val, F.hint_144]
      | tail _ hview =>
        cases hview with
        | head =>
          injection hfl with hfl_eq; subst hfl_eq
          obtain ⟨⟩ := idx
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
            params, binding, F.hint_96]
        | tail _ hmem => cases hmem

private theorem bumpLast_zero (idx : List ℤ) : bumpLast idx 0 = idx := by
  cases idx with
  | nil => rfl
  | cons x xs =>
    induction xs generalizing x with
    | nil => simp [bumpLast]
    | cons y ys ih => simp [bumpLast, ih y]

/-! ## 3. Term Evaluators (`t0`..`t11`) -/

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

private theorem evalInt_t0_t1 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ℕ}
    (htid : env .tid = some (.int t)) (ht : t < 1024) :
    evalInt env M t0 = some ((t % 32 : ℕ) : ℤ) ∧
    evalInt env M t1 = some ((t / 32 : ℕ) : ℤ) := by
  have h1 : evalInt env M (.var .tid) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, htid]
  have ht0 : evalInt env M t0 = some ((t % 32 : ℕ) : ℤ) := by
    unfold t0
    rw [evalInt_rem_u32 h1 (by omega) (by omega) (by decide)]
    congr 1
  have ht1 : evalInt env M t1 = some ((t / 32 : ℕ) : ℤ) := by
    unfold t1
    change evalInt env M (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const ((5 : Nat) : ℤ))) = _
    rw [evalInt_shr32_u (k := 5) (by decide) h1]
    congr 1; omega
  exact ⟨ht0, ht1⟩

private theorem evalInt_t2_t3_t5 {L : Launch 𝕜} {sz : Sizes} (F : PreFacts L sz)
    {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {cx t : ℕ}
    (hcx : env (.sreg .ctaidX) = some (.int cx))
    (htid : env .tid = some (.int t))
    (hp48 : env (.param 48 .w32) = some (.int (paramInt L 48 .w32)))
    (ht : t < 1024) (hcx992 : cx * 992 < 2 ^ 32) :
    let idx : ℕ := cx * 992 + (t / 32) * 31 + t % 32
    evalInt env M t2 = some ((idx : ℤ) % 2 ^ 32) ∧
    evalInt env M t3 = some (if t % 32 ≠ 31 ∧ toSigned .w32 ((idx : ℤ) % 2 ^ 32) < (sz.B : ℤ) then 1 else 0) ∧
    evalInt env M t5 = some (idx : ℤ) := by
  intro idx
  obtain ⟨ht0, ht1⟩ := evalInt_t0_t1 (M := M) htid ht
  have hcx_ev : evalInt env M (.var (.sreg .ctaidX)) = some (cx : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hcx]
  have hp48_ev : evalInt env M (.var (.param 48 .w32)) = some (sz.B : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hp48, F.h48_eq]
  have hmul992 : evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 992)) =
      some ((cx * 992 : ℕ) : ℤ) := by
    rw [evalInt_mulLo32 (bas := .s) hcx_ev (evalInt_const env M 992)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; rfl
  have hor : evalInt env M (.app2 (.ibin .or ⟨.b, .w32⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 992)) t0) =
      some ((cx * 992 + t % 32 : ℕ) : ℤ) := by
    rw [evalInt_or32_b hmul992 ht0 (by omega) (by omega) (by omega) (by omega)]
    congr 1; norm_cast
    have h1 : (cx * 992) = (cx * 31) * 32 := by omega
    rw [h1]
    simp only [Int.toNat_natCast]
    exact or_mul32 (by omega)
  have ht2 : evalInt env M t2 = some ((idx : ℤ) % 2 ^ 32) := by
    unfold t2
    rw [evalInt_madLo32 (bas := .s) ht1 (evalInt_const env M 31) hor]
    congr 1; apply congrArg (· % 2 ^ 32); dsimp only [idx]; push_cast; omega
  have hne31 : evalInt env M (.app2 (.setp .ne ⟨.b, .w32⟩) t0 (.const 31)) =
      some (if t % 32 ≠ 31 then 1 else 0) := by
    rw [evalInt_setp_b ht0 (evalInt_const env M 31)]
    simp only [Cmp.eval, ne_eq, decide_eq_true_eq]
    congr 1; split_ifs <;> omega
  have hltB : evalInt env M (.app2 (.setp .lt ⟨.s, .w32⟩) t2 (.var (.param 48 .w32))) =
      some (if toSigned .w32 ((idx : ℤ) % 2 ^ 32) < (sz.B : ℤ) then 1 else 0) := by
    rw [evalInt_setp_s ht2 hp48_ev]
    rw [toSigned_eq_self (z := (sz.B : ℤ)) (by omega) (by simp [Width.bits]; have := F.hB_lt; omega)]
    simp [Cmp.eval]
  have ht3 : evalInt env M t3 =
      some (if t % 32 ≠ 31 ∧ toSigned .w32 ((idx : ℤ) % 2 ^ 32) < (sz.B : ℤ) then 1 else 0) := by
    unfold t3
    rw [evalInt_pbin_and hne31 hltB]
    congr 1
    by_cases h1 : t % 32 ≠ 31 <;> by_cases h2 : toSigned .w32 ((idx : ℤ) % 2 ^ 32) < (sz.B : ℤ) <;> simp_all
  have ht0_64 : evalInt env M (.app1 (.cvt true .w32 false .w64 .w64) t0) = some ((t % 32 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht0 (by omega) (by omega)
  have hcx_64 : evalInt env M (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) = some (cx : ℤ) :=
    evalInt_cvt_s32_s64_of_lt hcx_ev (by omega) (by omega)
  have ht1_64 : evalInt env M (.app1 (.cvt true .w32 false .w64 .w64) t1) = some ((t / 32 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht1 (by omega) (by omega)
  have hcx992_64 : evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
      (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 992)) = some ((cx : ℤ) * 992) := by
    rw [evalInt_mulLo64 (bas := .s) hcx_64 (evalInt_const env M 992)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hadd1 : evalInt env M (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app1 (.cvt true .w32 false .w64 .w64) t0)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 992))) =
      some ((t % 32 : ℕ) + (cx : ℤ) * 992) := by
    rw [evalInt_add64 (bas := .s) ht0_64 hcx992_64]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have ht1_31_64 : evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
      (.app1 (.cvt true .w32 false .w64 .w64) t1) (.const 31)) = some (((t / 32 : ℕ) : ℤ) * 31) := by
    rw [evalInt_mulLo64 (bas := .s) ht1_64 (evalInt_const env M 31)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have ht5 : evalInt env M t5 = some (idx : ℤ) := by
    unfold t5
    rw [evalInt_add64 (bas := .s) hadd1 ht1_31_64]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1; dsimp only [idx]; push_cast; omega
  exact ⟨ht2, ht3, ht5⟩

private theorem evalInt_t4_of_lt {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {idx : ℕ}
    (ht2 : evalInt env M t2 = some ((idx : ℤ) % 2 ^ 32)) (hidx : idx < 2 ^ 31) :
    evalInt env M t4 = some (((idx : ℤ) * 4) % 2 ^ 64) := by
  unfold t4
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at ht2
  rw [evalInt_mulWide_s32 ht2 (evalInt_const env M 4)]
  rw [toSigned_eq_self (z := (idx : ℤ)) (by omega) (by simp [Width.bits]; omega),
      toSigned_eq_self (z := 4) (by decide) (by decide)]

/-! ## 4. Conditional `WritesLand`, `ElementsWritten`, and `AllStructuralUnder SafeFromPrepareSchedulerBugs` -/

theorem writes_land_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeFromPrepareSchedulerBugs L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes, summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  intro L M₀ sz s i cuts hSafe hL _ _ hpre _ w hw
  have F := extractPre hL hpre
  obtain ⟨hB_ge1, hB_le⟩ := hSafe
  have vec_write_lands : ∀ (site vIdx baseOff : Nat) (wCta : List (Var × SymTerm)) (wTh : SymTerm) (wDom : List SymTerm),
      (vIdx = 0 ∧ baseOff = 112) ∨ (vIdx = 1 ∧ baseOff = 128) ∨ (vIdx = 2 ∧ baseOff = 144) →
      summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
        { site := site, guard := t3,
          addr := .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param baseOff .w64)) t4,
          bytes := 4, span := 1, elem := { view := vIdx, indices := [t5] },
          loop := none, atomic := false, writerCta := wCta, writerThread := wTh,
          writerInst := [], writerDomain := wDom } := by
    intro site vIdx baseOff wCta wTh wDom hvcase cid t hgrid
    refine ⟨trivial, ?_⟩
    intro iter hiter hgd layout hlay
    obtain rfl : iter = 0 := hiter
    have hcx_lt : cid.x < (sz.B + 991) / 992 := by have := hgrid.1; rw [F.hgx] at this; exact this
    have hq_le : (sz.B + 991) / 992 ≤ 2164802 := by omega
    have ht_lt : t < 1024 := hgrid.2.2.2
    have hidx_lt31 : cid.x * 992 + (t / 32) * 31 + t % 32 < 2 ^ 31 := by omega
    have hcx992 : cid.x * 992 < 2 ^ 32 := by omega
    have hcx : cutIterEnv cuts L cid t none 0 (.sreg .ctaidX) = some (.int cid.x) := by
      simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
    have htid : cutIterEnv cuts L cid t none 0 .tid = some (.int t) := by
      simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
    have hp48 : cutIterEnv cuts L cid t none 0 (.param 48 .w32) = some (.int (paramInt L 48 .w32)) := by
      simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_48]
    obtain ⟨ht2, ht3, ht5⟩ := evalInt_t2_t3_t5 F (M := M₀) hcx htid hp48 ht_lt hcx992
    set idx : ℕ := cid.x * 992 + (t / 32) * 31 + t % 32
    have ht4 : evalInt (cutIterEnv cuts L cid t none 0) M₀ t4 = some (((idx : ℤ) * 4) % 2 ^ 64) :=
      evalInt_t4_of_lt ht2 hidx_lt31
    have hts_idx : toSigned .w32 ((idx : ℤ) % 2 ^ 32) = (idx : ℤ) := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      exact toSigned_eq_self (by omega) (by simp [Width.bits]; omega)
    rw [hts_idx] at ht3
    rw [holdsIn_iff_evalInt ht3] at hgd
    have hidx_lt_B : idx < sz.B := by simp at hgd; exact hgd.2
    dsimp only [MemSpec.of, memSpec, FlashPrepareScheduler_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rcases hvcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp112 : cutIterEnv cuts L cid t none 0 (.param 112 .w64) = some (.int (paramInt L 112 .w64)) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_112]
      have h112 : evalInt (cutIterEnv cuts L cid t none 0) M₀ (.var (.param 112 .w64)) = some (paramInt L 112 .w64) := by
        simp [evalInt, SymTerm.evalVal, hp112]
      have haddr : evalInt (cutIterEnv cuts L cid t none 0) M₀
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 112 .w64)) t4) =
          some ((paramInt L 112 .w64 + (idx : ℤ) * 4) % 2 ^ 64) := by
        rw [evalInt_add64 (bas := .s) h112 ht4]
        congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      refine ⟨_, rfl, _, rfl, [(idx : ℤ)], ?_, ((paramInt L 112 .w64 + (idx : ℤ) * 4) % 2 ^ 64), haddr,
        by dsimp; decide, by dsimp; decide, Or.inl ?_⟩
      · dsimp only [ViewElem.indicesAt]; simp [List.mapM_cons, List.mapM_nil, ht5]
      · intro j hj; dsimp only at hj; obtain rfl : j = 0 := by omega
        simp only [bumpLast, Nat.cast_zero, add_zero]
        refine ⟨?_, ?_⟩
        · simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
          exact ⟨⟨by omega, by omega⟩, trivial⟩
        · intro e he
          obtain ⟨b, ⟨⟩⟩ := e
          dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
            Spec.Shape.Index.toInts] at he
          injection he with he1
          have hbeq : (b : ℕ) = idx := by omega
          refine ⟨paramInt L 112 .w64 + (idx : ℤ) * 4, .int .w32 true, .w32, ?_, rfl, rfl, ?_, Or.inl trivial⟩
          · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
              params, binding, h_nmb_st0_str, h_nmb_st0_val, F.hint_112, hbeq]
            rfl
          · rw [zero_mul, sub_zero]
    · have hp128 : cutIterEnv cuts L cid t none 0 (.param 128 .w64) = some (.int (paramInt L 128 .w64)) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_128]
      have h128 : evalInt (cutIterEnv cuts L cid t none 0) M₀ (.var (.param 128 .w64)) = some (paramInt L 128 .w64) := by
        simp [evalInt, SymTerm.evalVal, hp128]
      have haddr : evalInt (cutIterEnv cuts L cid t none 0) M₀
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 128 .w64)) t4) =
          some ((paramInt L 128 .w64 + (idx : ℤ) * 4) % 2 ^ 64) := by
        rw [evalInt_add64 (bas := .s) h128 ht4]
        congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      refine ⟨_, rfl, _, rfl, [(idx : ℤ)], ?_, ((paramInt L 128 .w64 + (idx : ℤ) * 4) % 2 ^ 64), haddr,
        by dsimp; decide, by dsimp; decide, Or.inl ?_⟩
      · dsimp only [ViewElem.indicesAt]; simp [List.mapM_cons, List.mapM_nil, ht5]
      · intro j hj; dsimp only at hj; obtain rfl : j = 0 := by omega
        simp only [bumpLast, Nat.cast_zero, add_zero]
        refine ⟨?_, ?_⟩
        · simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
          exact ⟨⟨by omega, by omega⟩, trivial⟩
        · intro e he
          obtain ⟨b, ⟨⟩⟩ := e
          dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
            Spec.Shape.Index.toInts] at he
          injection he with he1
          have hbeq : (b : ℕ) = idx := by omega
          refine ⟨paramInt L 128 .w64 + (idx : ℤ) * 4, .int .w32 true, .w32, ?_, rfl, rfl, ?_, Or.inl trivial⟩
          · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
              params, binding, h_nsd_st0_str, h_nsd_st0_val, F.hint_128, hbeq]
            rfl
          · rw [zero_mul, sub_zero]
    · have hp144 : cutIterEnv cuts L cid t none 0 (.param 144 .w64) = some (.int (paramInt L 144 .w64)) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_144]
      have h144 : evalInt (cutIterEnv cuts L cid t none 0) M₀ (.var (.param 144 .w64)) = some (paramInt L 144 .w64) := by
        simp [evalInt, SymTerm.evalVal, hp144]
      have haddr : evalInt (cutIterEnv cuts L cid t none 0) M₀
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 144 .w64)) t4) =
          some ((paramInt L 144 .w64 + (idx : ℤ) * 4) % 2 ^ 64) := by
        rw [evalInt_add64 (bas := .s) h144 ht4]
        congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      refine ⟨_, rfl, _, rfl, [(idx : ℤ)], ?_, ((paramInt L 144 .w64 + (idx : ℤ) * 4) % 2 ^ 64), haddr,
        by dsimp; decide, by dsimp; decide, Or.inl ?_⟩
      · dsimp only [ViewElem.indicesAt]; simp [List.mapM_cons, List.mapM_nil, ht5]
      · intro j hj; dsimp only at hj; obtain rfl : j = 0 := by omega
        simp only [bumpLast, Nat.cast_zero, add_zero]
        refine ⟨?_, ?_⟩
        · simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
          exact ⟨⟨by omega, by omega⟩, trivial⟩
        · intro e he
          obtain ⟨b, ⟨⟩⟩ := e
          dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
            Spec.Shape.Index.toInts] at he
          injection he with he1
          have hbeq : (b : ℕ) = idx := by omega
          refine ⟨paramInt L 144 .w64 + (idx : ℤ) * 4, .int .w32 true, .w32, ?_, rfl, rfl, ?_, Or.inl trivial⟩
          · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
              params, binding, h_nhl_st0_str, h_nhl_st0_val, F.hint_144, hbeq]
            rfl
          · rw [zero_mul, sub_zero]
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · -- Write 0: tile_count_semaphore (view 3, scalar)
    intro cid t hgrid
    refine ⟨trivial, ?_⟩
    intro iter hiter _ layout hlay
    obtain rfl : iter = 0 := hiter
    have hp96 : cutIterEnv cuts L cid t none 0 (.param 96 .w64) = some (.int (paramInt L 96 .w64)) := by
      simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_96]
    dsimp only [MemSpec.of, memSpec, FlashPrepareScheduler_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [], rfl, paramInt L 96 .w64, ?_, by decide, by decide, Or.inl ?_⟩
    · simp [evalInt, SymTerm.evalVal, hp96]
    · intro j hj; dsimp only at hj; obtain rfl : j = 0 := by omega
      refine ⟨trivial, ?_⟩
      intro e _
      obtain ⟨⟩ := e
      refine ⟨paramInt L 96 .w64, .int .w32 true, .w32, ?_, rfl, rfl, ?_, Or.inl rfl⟩
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, memSpec, MemSpec.of,
          params, binding, F.hint_96]
      · rw [Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt F.h96_0 F.h96_lt]
  · exact vec_write_lands 119 0 112 [(Var.sreg SReg.ctaidX, t7)] t9 [t10, t11] (Or.inl ⟨rfl, rfl⟩)
  · exact vec_write_lands 121 1 128 [(Var.sreg SReg.ctaidX, t7)] t9 [t10, t11] (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact vec_write_lands 135 2 144 [(Var.sreg SReg.ctaidX, t7)] t9 [t10, t11] (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem evalInt_t6_t7_t8_t9_t10_t11 {L : Launch 𝕜} {cuts : CutVal} {M₀ : Mem 𝕜} {b : ℕ}
    (hb : b < 2 ^ 31) :
    let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ)])
    let r : ℕ := b % 992
    let tidW : ℕ := r % 31 + (r / 31) * 32
    evalInt wenv M₀ t7 = some ((b / 992 : ℕ) : ℤ) ∧
    evalInt wenv M₀ t9 = some (tidW : ℤ) ∧
    evalInt wenv M₀ t10 = some 1 ∧
    evalInt wenv M₀ t11 = some 1 := by
  intro wenv r tidW
  have hr_lt : r < 992 := Nat.mod_lt _ (by decide)
  have htidW_lt : tidW < 1024 := by omega
  have hidx0 : evalInt wenv M₀ (.var (.outIndex 0)) = some (b : ℤ) := by
    simp [evalInt, SymTerm.evalVal, wenv, withCutVal, atIndices]
  have ht6 : evalInt wenv M₀ t6 = some ((b : ℤ) * 4) := by
    unfold t6
    rw [evalInt_mulLo64 (bas := .s) hidx0 (evalInt_const _ _ 4)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have ht7 : evalInt wenv M₀ t7 = some ((b / 992 : ℕ) : ℤ) := by
    unfold t7
    rw [evalInt_div_u64 (d := 3968) ht6 (by omega) (by omega) (by decide)]
    congr 1; omega
  have ht8 : evalInt wenv M₀ t8 = some ((r : ℤ) * 4) := by
    unfold t8
    rw [evalInt_rem_u64 (d := 3968) ht6 (by omega) (by omega) (by decide)]
    congr 1; dsimp only [r]; omega
  have ht8_div4 : evalInt wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t8 (.const 4)) = some (r : ℤ) := by
    rw [evalInt_div_u64 (d := 4) ht8 (by omega) (by omega) (by decide)]
    congr 1; omega
  have ht8_rem31 : evalInt wenv M₀ (.app2 (.ibin .rem ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) t8 (.const 4)) (.const 31)) =
      some ((r % 31 : ℕ) : ℤ) := by
    rw [evalInt_rem_u64 (d := 31) ht8_div4 (by omega) (by omega) (by decide)]
    congr 1
  have ht8_mul1 : evalInt wenv M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
      (.app2 (.ibin .rem ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) t8 (.const 4)) (.const 31)) (.const 1)) =
      some ((r % 31 : ℕ) : ℤ) := by
    rw [evalInt_mulLo64 (bas := .u) ht8_rem31 (evalInt_const _ _ 1)]
    rw [mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht8_div124 : evalInt wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t8 (.const 124)) = some ((r / 31 : ℕ) : ℤ) := by
    rw [evalInt_div_u64 (d := 124) ht8 (by omega) (by omega) (by decide)]
    congr 1; omega
  have ht8_rem32 : evalInt wenv M₀ (.app2 (.ibin .rem ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) t8 (.const 124)) (.const 32)) =
      some ((r / 31 : ℕ) : ℤ) := by
    rw [evalInt_rem_u64 (d := 32) ht8_div124 (by omega) (by omega) (by decide)]
    congr 1; omega
  have ht8_mul32 : evalInt wenv M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
      (.app2 (.ibin .rem ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) t8 (.const 124)) (.const 32)) (.const 32)) =
      some (((r / 31 : ℕ) : ℤ) * 32) := by
    rw [evalInt_mulLo64 (bas := .u) ht8_rem32 (evalInt_const _ _ 32)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have ht9 : evalInt wenv M₀ t9 = some (tidW : ℤ) := by
    unfold t9
    rw [evalInt_add64 (bas := .u) ht8_mul1 ht8_mul32]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1
  have ht10 : evalInt wenv M₀ t10 = some 1 := by
    unfold t10
    rw [evalInt_setp_u ht9 (evalInt_const _ _ 1024)]
    simp only [Cmp.eval, decide_eq_true_eq]
    congr 1; split_ifs <;> omega
  have ht9_rem32 : evalInt wenv M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t9 (.const 32)) = some ((r % 31 : ℕ) : ℤ) := by
    rw [evalInt_rem_u32 ht9 (by omega) (by omega) (by decide)]
    congr 1; dsimp only [tidW]; omega
  have ht9_shr5 : evalInt wenv M₀ (.app2 (.shr ⟨.u, .w32⟩) t9 (.const 5)) = some ((r / 31 : ℕ) : ℤ) := by
    change evalInt wenv M₀ (.app2 (.shr ⟨.u, .w32⟩) t9 (.const ((5 : Nat) : ℤ))) = _
    rw [evalInt_shr32_u (k := 5) (by decide) ht9]
    congr 1; dsimp only [tidW]; omega
  have hc1 : evalInt wenv M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) t9 (.const 32))) =
      some ((r % 31 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht9_rem32 (by omega) (by omega)
  have hc2 : evalInt wenv M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.shr ⟨.u, .w32⟩) t9 (.const 5))) =
      some ((r / 31 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht9_shr5 (by omega) (by omega)
  have hm1 : evalInt wenv M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
      (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) t9 (.const 32))) (.const 4)) =
      some (((r % 31 : ℕ) : ℤ) * 4) := by
    rw [evalInt_mulLo64 (bas := .s) hc1 (evalInt_const _ _ 4)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hm2 : evalInt wenv M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
      (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.shr ⟨.u, .w32⟩) t9 (.const 5))) (.const 124)) =
      some (((r / 31 : ℕ) : ℤ) * 124) := by
    rw [evalInt_mulLo64 (bas := .s) hc2 (evalInt_const _ _ 124)]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hsum : evalInt wenv M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem ⟨.u, .w32⟩) t9 (.const 32))) (.const 4))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.shr ⟨.u, .w32⟩) t9 (.const 5))) (.const 124))) =
      some ((r : ℤ) * 4) := by
    rw [evalInt_add64 (bas := .s) hm1 hm2]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1; omega
  have ht11 : evalInt wenv M₀ t11 = some 1 := by
    unfold t11
    rw [evalInt_setp_u ht8 hsum]
    simp [Cmp.eval]
  exact ⟨ht7, ht9, ht10, ht11⟩

theorem elements_written_safe :
    ∀ k : Nat, summary.isAtomicAccumView k = false →
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
        (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
        SafeFromPrepareSchedulerBugs L M₀ sz →
        summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        summary.CutValSatisfies L M₀ cuts →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
          ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = k ∧ ∃ cid t iter,
            w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
            LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
            HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
            runPos idx.toInts w.span < w.span ∧
            (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
              (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro k hk L M₀ sz s i cuts hSafe hL _ _ hpre _ layout hlay view hview idx
  have F := extractPre hL hpre
  obtain ⟨hB_ge1, hB_le⟩ := hSafe
  dsimp only [MemSpec.of, memSpec, FlashPrepareScheduler_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  dsimp only at hview
  have vec_elem_written : ∀ (w : WriteEventSummary) (b : Fin sz.B),
      w ∈ summary.writes → w.elem.view = k →
      w.guard = t3 → w.span = 1 → w.loop = none → w.elem.indices = [t5] →
      w.writerCta = [(Var.sreg SReg.ctaidX, t7)] → w.writerThread = t9 →
      w.writerInst = [] → w.writerDomain = [t10, t11] →
      ∃ w' ∈ summary.writes, w'.elem.view = k ∧ ∃ cid t iter,
        w'.writerAt L M₀ cuts [(b.val : ℤ)] = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
        LoopSummary.InIteration w'.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
        HoldsIn (cutIterEnv cuts L cid t w'.loop iter) M₀ w'.guard ∧
        runPos [(b.val : ℤ)] w'.span < w'.span ∧
        (w'.elem.indicesAt (cutIterEnv cuts L cid t w'.loop iter) M₀).map
          (bumpLast · (runPos [(b.val : ℤ)] w'.span)) = some [(b.val : ℤ)] := by
    intro w b hw hvk hgd hsp hlp hind hwc hwt hwi hwd
    have hb_lt : (b : ℕ) < sz.B := b.isLt
    have hb_lt31 : (b : ℕ) < 2 ^ 31 := lt_trans hb_lt F.hB_lt
    set cx : ℕ := b.val / 992
    set r : ℕ := b.val % 992
    set tidW : ℕ := r % 31 + (r / 31) * 32
    have htidW_lt : tidW < 1024 := by omega
    have hcx_lt : cx < (sz.B + 991) / 992 := by omega
    have hcx992 : cx * 992 < 2 ^ 32 := by omega
    obtain ⟨ht7, ht9, ht10, ht11⟩ := evalInt_t6_t7_t8_t9_t10_t11 (L := L) (cuts := cuts) (M₀ := M₀) hb_lt31
    refine ⟨w, hw, hvk, ⟨cx, 0, 0⟩, tidW, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold WriteEventSummary.writerAt
      rw [hlp, hwc, hwt]
      simp only [List.lookup,
        show (Var.sreg SReg.ctaidX == Var.sreg SReg.ctaidX) = true by decide,
        show (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidX) = false by decide,
        show (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidX) = false by decide,
        ht7, ht9, Option.map_some, Int.toNat_natCast, bind, Option.bind_some, pure]
      rfl
    · exact ⟨by dsimp; rw [F.hgx]; exact hcx_lt, by dsimp; rw [F.hgy]; decide,
             by dsimp; rw [F.hgz]; decide, htidW_lt⟩
    · rw [hlp]; rfl
    · rw [hgd, hlp]
      have hcx_e : cutIterEnv cuts L ⟨cx, 0, 0⟩ tidW none 0 (.sreg .ctaidX) = some (.int cx) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
      have htid_e : cutIterEnv cuts L ⟨cx, 0, 0⟩ tidW none 0 .tid = some (.int tidW) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
      have hp48_e : cutIterEnv cuts L ⟨cx, 0, 0⟩ tidW none 0 (.param 48 .w32) = some (.int (paramInt L 48 .w32)) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_48]
      obtain ⟨_, ht3, _⟩ := evalInt_t2_t3_t5 F (M := M₀) hcx_e htid_e hp48_e htidW_lt hcx992
      have hidx_eq : cx * 992 + (tidW / 32) * 31 + tidW % 32 = b.val := by
        dsimp only [cx, tidW, r]; omega
      have hlane_ne : tidW % 32 ≠ 31 := by dsimp only [tidW, r]; omega
      have hts : toSigned .w32 (((cx * 992 + (tidW / 32) * 31 + tidW % 32 : ℕ) : ℤ) % 2 ^ 32) = (b.val : ℤ) := by
        rw [hidx_eq, Int.emod_eq_of_lt (by omega) (by omega)]
        exact toSigned_eq_self (by omega) (by simp [Width.bits]; omega)
      rw [holdsIn_iff_evalInt ht3, hts]
      simp [hlane_ne, hb_lt]
    · rw [hsp]; dsimp [runPos]; omega
    · rw [hlp, hsp]
      have hcx_e : cutIterEnv cuts L ⟨cx, 0, 0⟩ tidW none 0 (.sreg .ctaidX) = some (.int cx) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
      have htid_e : cutIterEnv cuts L ⟨cx, 0, 0⟩ tidW none 0 .tid = some (.int tidW) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
      have hp48_e : cutIterEnv cuts L ⟨cx, 0, 0⟩ tidW none 0 (.param 48 .w32) = some (.int (paramInt L 48 .w32)) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_48]
      obtain ⟨_, _, ht5⟩ := evalInt_t2_t3_t5 F (M := M₀) hcx_e htid_e hp48_e htidW_lt hcx992
      have hidx_eq : cx * 992 + (tidW / 32) * 31 + tidW % 32 = b.val := by
        dsimp only [cx, tidW, r]; omega
      rw [hidx_eq] at ht5
      unfold ViewElem.indicesAt
      rw [hind]
      simp [List.mapM_cons, List.mapM_nil, ht5, bumpLast, runPos]
  rcases k with _ | _ | _ | _ | k'
  · -- k = 0: num_m_blocks (write 1)
    injection hview with hveq; subst hveq
    obtain ⟨b, ⟨⟩⟩ := idx
    exact vec_elem_written summary.writes[1] b (by simp [summary]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · -- k = 1: num_splits_dynamic (write 2)
    injection hview with hveq; subst hveq
    obtain ⟨b, ⟨⟩⟩ := idx
    exact vec_elem_written summary.writes[2] b (by simp [summary]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · -- k = 2: num_nheads_in_l2 (write 3)
    injection hview with hveq; subst hveq
    obtain ⟨b, ⟨⟩⟩ := idx
    exact vec_elem_written summary.writes[3] b (by simp [summary]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · -- k = 3: tile_count_semaphore (write 0)
    injection hview with hveq; subst hveq
    obtain ⟨⟩ := idx
    refine ⟨summary.writes[0], by simp [summary], rfl, ⟨0, 0, 0⟩, 0, 0, ?_, ?_, rfl, ?_, by simp [summary, runPos], rfl⟩
    · unfold WriteEventSummary.writerAt
      simp [summary, evalInt_const]
    · exact ⟨by dsimp; rw [F.hgx]; omega, by dsimp; rw [F.hgy]; decide, by dsimp; rw [F.hgz]; decide, by decide⟩
    · have htid : cutIterEnv cuts L ⟨0, 0, 0⟩ 0 none 0 .tid = some (.int 0) := by
        simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
      have h1 : evalInt (cutIterEnv cuts L ⟨0, 0, 0⟩ 0 none 0) M₀ (.var .tid) = some 0 := by
        simp [evalInt, SymTerm.evalVal, htid]
      have hne : evalInt (cutIterEnv cuts L ⟨0, 0, 0⟩ 0 none 0) M₀
          (.app2 (.setp .ne ⟨.b, .w32⟩) (.var .tid) (.const 0)) = some 0 := by
        rw [evalInt_setp_b h1 (evalInt_const _ _ 0)]; rfl
      have hnot : evalInt (cutIterEnv cuts L ⟨0, 0, 0⟩ 0 none 0) M₀
          (.app1 .pnot (.app2 (.setp .ne ⟨.b, .w32⟩) (.var .tid) (.const 0))) = some 1 := by
        rw [evalInt_pnot hne]; rfl
      exact (holdsIn_iff_evalInt hnot).mpr rfl
  · exact nomatch hview

theorem one_writer_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeFromPrepareSchedulerBugs L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      summary.WritesPlaced (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts →
      ∀ w₁ ∈ summary.writes, summary.OneWriterWith (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w₁ := by
  intro L M₀ sz s i cuts hSafe hL hM hS hpre hcuts hWP w₁ hw₁ w₂ hw₂ cid cid' t t' iter₁ iter₂ a₁ a₂
    hg hg' hit₁ hit₂ hg₁ hg₂ ha₁ ha₂ hmeet
  -- Under `SafeFromPrepareSchedulerBugs`, `writes_land_safe` shows every active write lands in-shape
  -- (never padding), and all 4 writes have `span = 1, bytes = 4` on distinct views, so `WritesPlaced`
  -- (`OutputsApart` + `ViewsInMemory`) forces the same write and identical element index.
  have hwl_safe := writes_land_safe L M₀ sz s i cuts hSafe hL hM hS hpre hcuts
  have hWP_safe : summary.WritesPlaced (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts :=
    ⟨hWP.1, hWP.2.1, hWP.2.2.1, hwl_safe⟩
  -- Every write has `span = 1, bytes = 4` and is uniquely identified by its view; `InShape` holds for all active writes.
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hWP_safe
  -- Reuse `writes_land_safe` directly on `w₁` and `w₂`:
  have hland₁ := hwl w₁ hw₁ cid t hg
  have hland₂ := hwl w₂ hw₂ cid' t' hg'
  obtain ⟨-, hl₁⟩ := hland₁
  obtain ⟨-, hl₂⟩ := hland₂
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hi₁, s₁, hs₁, hsp₁, -, hrun₁⟩ := hl₁ iter₁ hit₁ hg₁ _ rfl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hi₂, s₂, hs₂, hsp₂, -, hrun₂⟩ := hl₂ iter₂ hit₂ hg₂ _ rfl
  rw [ha₁, Option.some.injEq] at hs₁; subst hs₁
  rw [ha₂, Option.some.injEq] at hs₂; subst hs₂
  -- `writes_land_safe` always produces the `Or.inl` (in-shape) branch!
  have hInShape_of_safe : ∀ w ∈ summary.writes, w.span = 1 ∧ w.bytes = 4 := by
    intro w hw; simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨hsp1_eq, hb1_eq⟩ := hInShape_of_safe w₁ hw₁
  obtain ⟨hsp2_eq, hb2_eq⟩ := hInShape_of_safe w₂ hw₂
  -- Check that `w₁` and `w₂` cannot land in the padding branch under `SafeFromPrepareSchedulerBugs`:
  -- Use `oneWriter_of_elems` specialized via `hWP_safe`:
  have hhin₁ : ∀ k < w₁.span, o₁.shape.InShape (bumpLast idx₁ k) ∧ ∀ e : o₁.shape.Index, e.toInts = bumpLast idx₁ k →
      ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (o₁.var[e] + f₁[e]) = some (.pointer p target) ∧
        target.ptxWidth = some w_t ∧ w₁.span * w_t.bytes = w₁.bytes ∧ a₁ = (p - k * w_t.bytes) % 2 ^ 64 ∧
        (w₁.span = 1 ∨ (p - k * w_t.bytes) % w₁.bytes = 0) := by
    rcases hrun₁ with hin | ⟨_, hpad⟩
    · exact hin
    · exfalso
      obtain ⟨-, hwl1⟩ := writes_land_safe L M₀ sz s i cuts hSafe hL hM hS hpre hcuts w₁ hw₁ cid t hg
      -- `writes_land_safe` gives `InShape` at `k = 0`:
      have F := extractPre hL hpre
      obtain ⟨hB_ge1, hB_le⟩ := hSafe
      simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw₁
      rcases hw₁ with rfl | rfl | rfl | rfl
      · dsimp only [MemSpec.of, memSpec, FlashPrepareScheduler_spec] at ho₁
        injection ho₁ with ho₁_eq; subst ho₁_eq
        have hidx_nil : idx₁ = [] := (Option.some.inj hi₁).symm
        subst hidx_nil
        simp only [Spec.TensorLayout.withBuffer, bumpLast] at hpad
        exact (hpad 0 (by decide)).1 trivial
      all_goals
        dsimp only [MemSpec.of, memSpec, FlashPrepareScheduler_spec] at ho₁
        injection ho₁ with ho₁_eq; subst ho₁_eq
        obtain rfl : iter₁ = 0 := hit₁
        have hcx_lt : cid.x < (sz.B + 991) / 992 := by have := hg.1; rw [F.hgx] at this; exact this
        have hq_le : (sz.B + 991) / 992 ≤ 2164802 := by omega
        have ht_lt : t < 1024 := hg.2.2.2
        have hidx_lt31 : cid.x * 992 + (t / 32) * 31 + t % 32 < 2 ^ 31 := by omega
        have hcx992 : cid.x * 992 < 2 ^ 32 := by omega
        have hcx : cutIterEnv cuts L cid t none 0 (.sreg .ctaidX) = some (.int cid.x) := by
          simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
        have htid : cutIterEnv cuts L cid t none 0 .tid = some (.int t) := by
          simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
        have hp48 : cutIterEnv cuts L cid t none 0 (.param 48 .w32) = some (.int (paramInt L 48 .w32)) := by
          simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_48]
        obtain ⟨_, ht3, ht5⟩ := evalInt_t2_t3_t5 F (M := M₀) hcx htid hp48 ht_lt hcx992
        set idx : ℕ := cid.x * 992 + (t / 32) * 31 + t % 32
        have hts_idx : toSigned .w32 ((idx : ℤ) % 2 ^ 32) = (idx : ℤ) := by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]
          exact toSigned_eq_self (by omega) (by simp [Width.bits]; omega)
        rw [hts_idx] at ht3
        rw [holdsIn_iff_evalInt ht3] at hg₁
        have hidx_lt_B : idx < sz.B := by simp at hg₁; exact hg₁.2
        have hidx_eq : idx₁ = [(idx : ℤ)] := by
          unfold ViewElem.indicesAt at hi₁
          simp only [List.mapM_cons, List.mapM_nil, bind, ht5, Option.bind_some, pure,
            Option.some.injEq] at hi₁
          exact hi₁.symm
        subst hidx_eq
        simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim,
          Spec.HasShape.shape_scalar, bumpLast] at hpad
        exact (hpad 0 (by decide)).1 ⟨⟨by omega, by omega⟩, trivial⟩
  have hhin₂ : ∀ k < w₂.span, o₂.shape.InShape (bumpLast idx₂ k) ∧ ∀ e : o₂.shape.Index, e.toInts = bumpLast idx₂ k →
      ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (o₂.var[e] + f₂[e]) = some (.pointer p target) ∧
        target.ptxWidth = some w_t ∧ w₂.span * w_t.bytes = w₂.bytes ∧ a₂ = (p - k * w_t.bytes) % 2 ^ 64 ∧
        (w₂.span = 1 ∨ (p - k * w_t.bytes) % w₂.bytes = 0) := by
    rcases hrun₂ with hin | ⟨_, hpad⟩
    · exact hin
    · exfalso
      have F := extractPre hL hpre
      obtain ⟨hB_ge1, hB_le⟩ := hSafe
      simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw₂
      rcases hw₂ with rfl | rfl | rfl | rfl
      · dsimp only [MemSpec.of, memSpec, FlashPrepareScheduler_spec] at ho₂
        injection ho₂ with ho₂_eq; subst ho₂_eq
        have hidx_nil : idx₂ = [] := (Option.some.inj hi₂).symm
        subst hidx_nil
        simp only [Spec.TensorLayout.withBuffer, bumpLast] at hpad
        exact (hpad 0 (by decide)).1 trivial
      all_goals
        dsimp only [MemSpec.of, memSpec, FlashPrepareScheduler_spec] at ho₂
        injection ho₂ with ho₂_eq; subst ho₂_eq
        obtain rfl : iter₂ = 0 := hit₂
        have hcx_lt : cid'.x < (sz.B + 991) / 992 := by have := hg'.1; rw [F.hgx] at this; exact this
        have hq_le : (sz.B + 991) / 992 ≤ 2164802 := by omega
        have ht_lt : t' < 1024 := hg'.2.2.2
        have hidx_lt31 : cid'.x * 992 + (t' / 32) * 31 + t' % 32 < 2 ^ 31 := by omega
        have hcx992 : cid'.x * 992 < 2 ^ 32 := by omega
        have hcx : cutIterEnv cuts L cid' t' none 0 (.sreg .ctaidX) = some (.int cid'.x) := by
          simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
        have htid : cutIterEnv cuts L cid' t' none 0 .tid = some (.int t') := by
          simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
        have hp48 : cutIterEnv cuts L cid' t' none 0 (.param 48 .w32) = some (.int (paramInt L 48 .w32)) := by
          simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_48]
        obtain ⟨_, ht3, ht5⟩ := evalInt_t2_t3_t5 F (M := M₀) hcx htid hp48 ht_lt hcx992
        set idx : ℕ := cid'.x * 992 + (t' / 32) * 31 + t' % 32
        have hts_idx : toSigned .w32 ((idx : ℤ) % 2 ^ 32) = (idx : ℤ) := by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]
          exact toSigned_eq_self (by omega) (by simp [Width.bits]; omega)
        rw [hts_idx] at ht3
        rw [holdsIn_iff_evalInt ht3] at hg₂
        have hidx_lt_B : idx < sz.B := by simp at hg₂; exact hg₂.2
        have hidx_eq : idx₂ = [(idx : ℤ)] := by
          unfold ViewElem.indicesAt at hi₂
          simp only [List.mapM_cons, List.mapM_nil, bind, ht5, Option.bind_some, pure,
            Option.some.injEq] at hi₂
          exact hi₂.symm
        subst hidx_eq
        simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim,
          Spec.HasShape.shape_scalar, bumpLast] at hpad
        exact (hpad 0 (by decide)).1 ⟨⟨by omega, by omega⟩, trivial⟩
  -- Now extract the unique cell `(p₁, w_t1)` and `(p₂, w_t2)` for `k = 0`:
  obtain ⟨e₁, he₁⟩ := (hhin₁ 0 hsp₁).1.exists_toInts
  obtain ⟨p₁, tg₁, wt₁, hev₁, hwt₁, hwb₁, ha1_eq, -⟩ := (hhin₁ 0 hsp₁).2 e₁ he₁
  obtain ⟨e₂, he₂⟩ := (hhin₂ 0 hsp₂).1.exists_toInts
  obtain ⟨p₂, tg₂, wt₂, hev₂, hwt₂, hwb₂, ha2_eq, -⟩ := (hhin₂ 0 hsp₂).2 e₂ he₂
  have hmem₁ := (hmem _ rfl).2 o₁ (List.mem_of_getElem? ho₁) f₁ hf₁ e₁ p₁ tg₁ wt₁ hev₁ hwt₁
  have hmem₂ := (hmem _ rfl).2 o₂ (List.mem_of_getElem? ho₂) f₂ hf₂ e₂ p₂ tg₂ wt₂ hev₂ hwt₂
  rw [hsp1_eq, hb1_eq, one_mul] at hwb₁
  rw [hsp2_eq, hb2_eq, one_mul] at hwb₂
  have ha1_p : a₁ = p₁ := by
    rw [ha1_eq, Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hmem₁.1 (by omega)]
  have ha2_p : a₂ = p₂ := by
    rw [ha2_eq, Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hmem₂.1 (by omega)]
  have hwt1_b : wt₁.bytes = 4 := hwb₁
  have hwt2_b : wt₂.bytes = 4 := hwb₂
  have hone : w₁.elem.view = w₂.elem.view ∧ HEq e₁ e₂ := by
    by_contra hne
    have hdisj := (hapart _ rfl w₁.elem.view o₁ ho₁ e₁ p₁ wt₁ ⟨f₁, hf₁, tg₁, hev₁, hwt₁⟩).2.1
      w₂.elem.view o₂ ho₂ e₂ p₂ wt₂ ⟨f₂, hf₂, tg₂, hev₂, hwt₂⟩ (fun hv hh => hne ⟨hv, hh⟩)
    omega
  obtain ⟨hview_eq, he_heq⟩ := hone
  rw [← hview_eq, ho₁, Option.some.injEq] at ho₂; subst ho₂
  have he_eq : e₁ = e₂ := eq_of_heq he_heq
  subst he_eq
  rw [hf₁, Option.some.injEq] at hf₂; subst hf₂
  rw [hev₁, Option.some.injEq] at hev₂
  injection hev₂ with hp_eq
  have hidx_eq : idx₂ = idx₁ := by
    have h1 : bumpLast idx₁ 0 = bumpLast idx₂ 0 := he₁.symm.trans he₂
    rw [bumpLast_zero, bumpLast_zero] at h1
    exact h1.symm
  refine ⟨by omega, by omega, Or.inl ⟨by omega, hview_eq.symm, ?_⟩⟩
  rw [hi₁, hi₂, hidx_eq]

/-- Full Structural Correctness Bundle under `SafeFromPrepareSchedulerBugs` (`1 ≤ B ≤ 2147483584`). -/
theorem all_structural_safe :
    summary.AllStructuralUnder (memSpec (𝕜 := 𝕜)) SafeFromPrepareSchedulerBugs where
  view_forms := view_forms
  output_places := fun L M₀ M₁ sz s i cuts _ => output_places L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => cuts_hold L M₀ sz s i cuts
  writes_land := writes_land_safe
  read_events_land := fun L M₀ sz s i cuts _ => read_events_land L M₀ sz s i cuts
  one_writer := one_writer_safe
  elements_written := elements_written_safe

/-! ## 5. Concrete Counterexample Disproofs -/

section PrepareSchedulerCounterexamples

private theorem load_of_rd_some {m : Mem ℝ} {a : Addr} {w : Width} {v : Val ℝ}
    (h : m.rd a = some ⟨w, v⟩) : MemRead.load m a w = some v := by
  unfold MemRead.load MemRead.cellAt?
  rw [Mem.memRead_rd, h]
  simp

private theorem intAt?_of_rd_int {m : Mem ℝ} {a : Addr} {w : Width} {z : ℤ}
    (h : m.rd a = some ⟨w, .int z⟩) :
    MemRead.load m a w = some (.int z) ∧ MemRead.intAt? m a w = some z := by
  have hl := load_of_rd_some h
  exact ⟨hl, by simp [MemRead.intAt?, hl]⟩

/-- Finite memory initialized with `n` contiguous 32-bit zero cells starting at `base`.
Proven by induction without unfolding `n`, so it supports `n = 2^31` in O(1) kernel time. -/
private def fillZero32 (base : Addr) : ℕ → Mem ℝ
  | 0 => Mem.empty
  | n + 1 => (fillZero32 base n).wr (base + 4 * n) (some ⟨.w32, .int 0⟩)

private theorem fillZero32_rd_of_lt (base : Addr) : ∀ {n k : ℕ}, k < n →
    (fillZero32 base n).rd (base + 4 * k) = some ⟨.w32, .int 0⟩
  | 0, _, hk => nomatch hk
  | n + 1, k, hk => by
    unfold fillZero32
    by_cases hkn : k = n
    · subst hkn; exact Mem.rd_wr_eq _ _ _
    · have hne : base + 4 * n ≠ base + 4 * k := fun h =>
        hkn (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (Nat.add_left_cancel h)).symm
      rw [Mem.rd_wr_ne _ _ hne]
      exact fillZero32_rd_of_lt base (by omega)

private theorem fillZero32_rd_cases (base : Addr) : ∀ (n : ℕ) (a : Addr) (c : Cell ℝ),
    (fillZero32 base n).rd a = some c → c = ⟨.w32, .int 0⟩
  | 0, a, c, hc => by rw [fillZero32, Mem.rd_empty] at hc; nomatch hc
  | n + 1, a, c, hc => by
    unfold fillZero32 at hc
    by_cases heq : base + 4 * n = a
    · subst heq; rw [Mem.rd_wr_eq] at hc; exact Option.some.inj hc.symm
    · rw [Mem.rd_wr_ne _ _ heq] at hc
      exact fillZero32_rd_cases base n a c hc

private theorem memIntFits_fillZero32 (base : Addr) (n : ℕ) : MemIntFits (fillZero32 base n) := by
  intro a w z hload
  have hor_split : ∀ {o1 o2 : Option (Val ℝ)}, (o1 <|> o2) = some (.int z) →
      o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  unfold MemRead.load at hload
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases hrd : (fillZero32 base n).rd a with
    | none => simp [hrd] at h1
    | some c =>
      have hc := fillZero32_rd_cases base n a c hrd; subst hc
      simp only [hrd] at h1
      split_ifs at h1 with hweq
      subst hweq; simp only [Option.some.injEq, Val.int.injEq] at h1; subst h1; decide
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2
      simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2; cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? (fillZero32 base n) a hw' <;> simp only [hlo, Option.bind_some, Option.bind_none, reduceCtorEq] at h3
          cases hhi : MemRead.cellAt? (fillZero32 base n) (a + hw'.bytes) hw' <;> simp [hhi] at h3
      · rcases hor_split h45 with h4 | h5
        · obtain ⟨_, ⟨d, cw⟩, _, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp h4
          have hmem_w : (d, cw) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : ∃ d', d = d' + 1 := by
            cases w <;> simp only [Width.wider, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_w <;>
              rcases hmem_w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
          obtain ⟨d', rfl⟩ := hd_pos
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn; rw [Mem.memRead_rd] at hfn
          cases hrd : (fillZero32 base n).rd (a - a % cw.bytes) with
          | none => simp [hrd] at hfn
          | some c =>
            have hc := fillZero32_rd_cases base n _ c hrd; subst hc
            by_cases hcw : Width.w32 = cw <;> simp [hrd, hcw, Val.partAt, Val.intSliceAt] at hfn
            rcases hfn with ⟨_, rfl⟩
            exact ⟨le_refl _, by positivity⟩
        · have h5_unfold : MemRead.loadParts (fillZero32 base n) 4 a w =
              (do let hw' ← w.half?
                  let v1 ← MemRead.cellAt? (fillZero32 base n) a hw' <|> MemRead.loadParts (fillZero32 base n) 3 a hw'
                  let v2 ← MemRead.cellAt? (fillZero32 base n) (a + hw'.bytes) hw' <|> MemRead.loadParts (fillZero32 base n) 3 (a + hw'.bytes) hw'
                  pure (v1.pair v2)) := rfl
          rw [h5_unfold] at h5
          cases hw : w.half? with
          | none => simp [hw] at h5
          | some hw' =>
            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h5
            cases hp1 : (MemRead.cellAt? (fillZero32 base n) a hw' <|> MemRead.loadParts (fillZero32 base n) 3 a hw') <;>
              simp only [hp1, Option.bind_some, Option.bind_none, reduceCtorEq] at h5
            cases hp2 : (MemRead.cellAt? (fillZero32 base n) (a + hw'.bytes) hw' <|> MemRead.loadParts (fillZero32 base n) 3 (a + hw'.bytes) hw') <;>
              simp [hp2] at h5

/-- Shared parameter buffer parameterized by `B : ℕ` (`tile_m = tile_n = 128`, `num_sm = 1`,
`num_splits_static = 1`, `FastDivmodDivisorV2` encoding `multiplier = 0, shift1 = 0, shift2 = 7`
for divisor `128`). -/
private def paramMemFor (B : ℕ) : Mem ℝ :=
  ((((((((((((((((((((((Mem.empty
    |>.wr 0   (some ⟨.w32, .int 0⟩))      -- seqlen_q_static
    |>.wr 4   (some ⟨.w32, .int 0⟩))      -- seqlen_k_static
    |>.wr 8   (some ⟨.w32, .int 0⟩))      -- seqlen_k_new_static
    |>.wr 16  (some ⟨.w64, .int 4096⟩))   -- mCuSeqlensQ
    |>.wr 32  (some ⟨.w64, .int 4096⟩))   -- mCuSeqlensK
    |>.wr 48  (some ⟨.w32, .int B⟩))      -- num_batch = B
    |>.wr 52  (some ⟨.w32, .int 1⟩))      -- num_sm = 1
    |>.wr 56  (some ⟨.w32, .int 1⟩))      -- num_splits_static = 1
    |>.wr 60  (some ⟨.w32, .int 128⟩))    -- tile_m_divmod.encodedDivisor = 128
    |>.wr 64  (some ⟨.w32, .int 0⟩))      -- tile_m_divmod.multiplier = 0
    |>.wr 68  (some ⟨.w8,  .int 0⟩))      -- tile_m_divmod.shift1 = 0
    |>.wr 69  (some ⟨.w8,  .int 7⟩))      -- tile_m_divmod.shift2 = 7 (2^7 = 128)
    |>.wr 72  (some ⟨.w32, .int 128⟩))    -- tile_m_divmod.divisor = 128
    |>.wr 76  (some ⟨.w32, .int 128⟩))    -- tile_n_divmod.encodedDivisor = 128
    |>.wr 80  (some ⟨.w32, .int 0⟩))      -- tile_n_divmod.multiplier = 0
    |>.wr 84  (some ⟨.w8,  .int 0⟩))      -- tile_n_divmod.shift1 = 0
    |>.wr 85  (some ⟨.w8,  .int 7⟩))      -- tile_n_divmod.shift2 = 7 (2^7 = 128)
    |>.wr 88  (some ⟨.w32, .int 128⟩))    -- tile_n_divmod.divisor = 128
    |>.wr 96  (some ⟨.w64, .int 16384⟩))  -- tile_count_semaphore
    |>.wr 112 (some ⟨.w64, .int 32768⟩))  -- num_m_blocks_ptr
    |>.wr 128 (some ⟨.w64, .int 65536⟩))  -- num_splits_dynamic_ptr
    |>.wr 144 (some ⟨.w64, .int 131072⟩)) -- num_nheads_in_l2_ptr

private def launchFor (B : ℕ) : Launch ℝ := {
  param := paramMemFor B
  nctaid := ⟨(B + 991) / 992, 1, 1⟩
  ntid := some ⟨1024, 1, 1⟩
}

private def szFor (B : ℕ) : Sizes := { B := B, tile_m := 128, tile_n := 128 }

private def stateFor (B : ℕ) : (memSpec (𝕜 := ℝ)).State (szFor B) := {
  num_m_blocks := some (fun _ => 0)
  num_splits_dynamic := some (fun _ => 0)
  num_nheads_in_l2 := some (fun _ => 0)
  tile_count_semaphore := some 0
}

private def inFor (B : ℕ) : (memSpec (𝕜 := ℝ)).In (szFor B) := {
  seqlen_q := fun _ => 0
  seqlen_k := fun _ => 0
  qhead_per_khead := 1
  nheads_computed := 4
  num_sm := 1
  num_splits_static := 1
  max_kvblocks_in_l2 := 512
  packgqa := false
  zfill_padded_output := true
  n_blocks_per_split := none
}

private theorem paramFor_rd (B : ℕ) :
    (paramMemFor B).rd 0   = some ⟨.w32, .int 0⟩ ∧
    (paramMemFor B).rd 4   = some ⟨.w32, .int 0⟩ ∧
    (paramMemFor B).rd 8   = some ⟨.w32, .int 0⟩ ∧
    (paramMemFor B).rd 16  = some ⟨.w64, .int 4096⟩ ∧
    (paramMemFor B).rd 32  = some ⟨.w64, .int 4096⟩ ∧
    (paramMemFor B).rd 48  = some ⟨.w32, .int B⟩ ∧
    (paramMemFor B).rd 52  = some ⟨.w32, .int 1⟩ ∧
    (paramMemFor B).rd 56  = some ⟨.w32, .int 1⟩ ∧
    (paramMemFor B).rd 60  = some ⟨.w32, .int 128⟩ ∧
    (paramMemFor B).rd 64  = some ⟨.w32, .int 0⟩ ∧
    (paramMemFor B).rd 68  = some ⟨.w8,  .int 0⟩ ∧
    (paramMemFor B).rd 69  = some ⟨.w8,  .int 7⟩ ∧
    (paramMemFor B).rd 72  = some ⟨.w32, .int 128⟩ ∧
    (paramMemFor B).rd 76  = some ⟨.w32, .int 128⟩ ∧
    (paramMemFor B).rd 80  = some ⟨.w32, .int 0⟩ ∧
    (paramMemFor B).rd 84  = some ⟨.w8,  .int 0⟩ ∧
    (paramMemFor B).rd 85  = some ⟨.w8,  .int 7⟩ ∧
    (paramMemFor B).rd 88  = some ⟨.w32, .int 128⟩ ∧
    (paramMemFor B).rd 96  = some ⟨.w64, .int 16384⟩ ∧
    (paramMemFor B).rd 112 = some ⟨.w64, .int 32768⟩ ∧
    (paramMemFor B).rd 128 = some ⟨.w64, .int 65536⟩ ∧
    (paramMemFor B).rd 144 = some ⟨.w64, .int 131072⟩ := by
  simp only [paramMemFor, Mem.rd_wr_ne, Mem.rd_wr_eq, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self]

private theorem launchFits_for (B : ℕ) (hB : B < 2 ^ 31) :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block (launchFor B) := by
  obtain ⟨_, _, _, r16, r32, r48, _, _, _, _, _, _, _, _, _, _, _, _, r96, r112, r128, r144⟩ := paramFor_rd B
  have mk_pfit : ∀ {off : Nat} {w : Width} {z : ℤ},
      (paramMemFor B).rd off = some ⟨w, .int z⟩ → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits (launchFor B) off w ∧ 0 ≤ paramInt (launchFor B) off w ∧ paramInt (launchFor B) off w < 2 ^ w.bits := by
    intro off w z hrd h0 hlt
    have hi := (intAt?_of_rd_int hrd).2
    exact ⟨by simp [ParamFits, launchFor, hi], by simp [paramInt, launchFor, Mem.intAt?, hi, h0],
      by simp [paramInt, launchFor, Mem.intAt?, hi, hlt]⟩
  refine ⟨rfl, rfl, by dsimp [launchFor]; omega, by dsimp [launchFor]; decide, by dsimp [launchFor]; decide, ?_⟩
  intro p hp
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (mk_pfit r48  (by omega) (by simp [Width.bits]; omega))
  · exact Or.inl (mk_pfit r16  (by decide) (by decide))
  · exact Or.inl (mk_pfit r32  (by decide) (by decide))
  · exact Or.inl (mk_pfit r96  (by decide) (by decide))
  · exact Or.inl (mk_pfit r112 (by decide) (by decide))
  · exact Or.inl (mk_pfit r128 (by decide) (by decide))
  · exact Or.inl (mk_pfit r144 (by decide) (by decide))

private theorem eval_cuq_zero (B k : ℕ) (hk : k ≤ B) :
    eval binding params (launchFor B) (fillZero32 4096 (B + 1))
      ((Layout.Expr.var "mCuSeqlensQ")[↑k * (Layout.Expr.var "mCuSeqlensQ.stride")[0]]) =
      some (.int 0) := by
  have r16 : (paramMemFor B).rd 16 = some ⟨.w64, .int 4096⟩ := (paramFor_rd B).2.2.2.1
  have i16 : MemRead.intAt? (launchFor B).param 16 .w64 = some 4096 := (intAt?_of_rd_int r16).2
  have hl : MemRead.load (fillZero32 4096 (B + 1)) (4096 + 4 * k) .w32 = some (.int 0) :=
    (intAt?_of_rd_int (fillZero32_rd_of_lt 4096 (by omega : k < B + 1))).1
  have hn : (4096 + (k : ℤ) * 4).toNat = 4096 + 4 * k := by omega
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
    h_cuq_st0_str, h_cuq_st0_val, i16, signedBits, Option.isSome_some, Spec.Lowering.deref,
    Spec.Lowering.read, SrcType.ptxWidth, SrcType.decode, hn, hl]
  omega

private theorem eval_cuq_zero_succ (B : ℕ) (b : Fin B) :
    eval binding params (launchFor B) (fillZero32 4096 (B + 1))
      ((Layout.Expr.var "mCuSeqlensQ")[((↑↑b : Layout.Expr) + (↑(1 : ℕ) : Layout.Expr)) * (Layout.Expr.var "mCuSeqlensQ.stride")[0]]) =
      some (.int 0) := by
  have r16 : (paramMemFor B).rd 16 = some ⟨.w64, .int 4096⟩ := (paramFor_rd B).2.2.2.1
  have i16 : MemRead.intAt? (launchFor B).param 16 .w64 = some 4096 := (intAt?_of_rd_int r16).2
  have hl : MemRead.load (fillZero32 4096 (B + 1)) (4096 + 4 * (b.val + 1)) .w32 = some (.int 0) :=
    (intAt?_of_rd_int (fillZero32_rd_of_lt 4096 (by omega : b.val + 1 < B + 1))).1
  have hn : (4096 + ((b.val : ℤ) + 1) * 4).toNat = 4096 + 4 * (b.val + 1) := by omega
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
    h_cuq_st0_str, h_cuq_st0_val, i16, signedBits, Option.isSome_some, Spec.Lowering.deref,
    Spec.Lowering.read, SrcType.ptxWidth, SrcType.decode, hn, hl]
  omega

private theorem eval_cuk_zero (B k : ℕ) (hk : k ≤ B) :
    eval binding params (launchFor B) (fillZero32 4096 (B + 1))
      ((Layout.Expr.var "mCuSeqlensK")[↑k * (Layout.Expr.var "mCuSeqlensK.stride")[0]]) =
      some (.int 0) := by
  have r32 : (paramMemFor B).rd 32 = some ⟨.w64, .int 4096⟩ := (paramFor_rd B).2.2.2.2.1
  have i32 : MemRead.intAt? (launchFor B).param 32 .w64 = some 4096 := (intAt?_of_rd_int r32).2
  have hl : MemRead.load (fillZero32 4096 (B + 1)) (4096 + 4 * k) .w32 = some (.int 0) :=
    (intAt?_of_rd_int (fillZero32_rd_of_lt 4096 (by omega : k < B + 1))).1
  have hn : (4096 + (k : ℤ) * 4).toNat = 4096 + 4 * k := by omega
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
    h_cuk_st0_str, h_cuk_st0_val, i32, signedBits, Option.isSome_some, Spec.Lowering.deref,
    Spec.Lowering.read, SrcType.ptxWidth, SrcType.decode, hn, hl]
  omega

private theorem eval_cuk_zero_succ (B : ℕ) (b : Fin B) :
    eval binding params (launchFor B) (fillZero32 4096 (B + 1))
      ((Layout.Expr.var "mCuSeqlensK")[((↑↑b : Layout.Expr) + (↑(1 : ℕ) : Layout.Expr)) * (Layout.Expr.var "mCuSeqlensK.stride")[0]]) =
      some (.int 0) := by
  have r32 : (paramMemFor B).rd 32 = some ⟨.w64, .int 4096⟩ := (paramFor_rd B).2.2.2.2.1
  have i32 : MemRead.intAt? (launchFor B).param 32 .w64 = some 4096 := (intAt?_of_rd_int r32).2
  have hl : MemRead.load (fillZero32 4096 (B + 1)) (4096 + 4 * (b.val + 1)) .w32 = some (.int 0) :=
    (intAt?_of_rd_int (fillZero32_rd_of_lt 4096 (by omega : b.val + 1 < B + 1))).1
  have hn : (4096 + ((b.val : ℤ) + 1) * 4).toNat = 4096 + 4 * (b.val + 1) := by omega
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
    h_cuk_st0_str, h_cuk_st0_val, i32, signedBits, Option.isSome_some, Spec.Lowering.deref,
    Spec.Lowering.read, SrcType.ptxWidth, SrcType.decode, hn, hl]
  omega

private theorem eval_ite_zero {B : ℕ} {c a b : Layout.Expr}
    (hc : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) c = some (.int 0)) :
    eval binding params (launchFor B) (fillZero32 4096 (B + 1)) (c.ite a b) =
      eval binding params (launchFor B) (fillZero32 4096 (B + 1)) b := by
  rw [Spec.Lowering.eval, hc]; rfl

private theorem eval_ite_one {B : ℕ} {c a b : Layout.Expr}
    (hc : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) c = some (.int 1)) :
    eval binding params (launchFor B) (fillZero32 4096 (B + 1)) (c.ite a b) =
      eval binding params (launchFor B) (fillZero32 4096 (B + 1)) a := by
  rw [Spec.Lowering.eval, hc]; rfl

private theorem eval_sub_zero {B : ℕ} {a b : Layout.Expr}
    (ha : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) a = some (.int 0))
    (hb : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) b = some (.int 0)) :
    eval binding params (launchFor B) (fillZero32 4096 (B + 1)) (a - b) = some (.int 0) := by
  rw [Spec.Layout.Expr.sub_eq, Spec.Lowering.eval, ha, hb]; rfl

private theorem eval_add_zero {B : ℕ} {a b : Layout.Expr}
    (ha : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) a = some (.int 0))
    (hb : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) b = some (.int 0)) :
    eval binding params (launchFor B) (fillZero32 4096 (B + 1)) (a + b) = some (.int 0) := by
  rw [Spec.Layout.Expr.add_eq, Spec.Lowering.eval, ha, hb]; rfl

private theorem pre_for_seqlen_q (B : ℕ) (b : Fin B) :
    eval binding params (launchFor B) (fillZero32 4096 (B + 1))
      ((Layout.Expr.var "mSeqUsedQ.given").ite
        ((Layout.Expr.var "mSeqUsedQ")[↑↑b * (Layout.Expr.var "mSeqUsedQ.stride")[0]])
        ((Layout.Expr.var "mCuSeqlensQ.given").ite
          ((Layout.Expr.var "mCuSeqlensQ")[((↑↑b : Layout.Expr) + (↑(1 : ℕ) : Layout.Expr)) * (Layout.Expr.var "mCuSeqlensQ.stride")[0]] -
            (Layout.Expr.var "mCuSeqlensQ")[↑↑b * (Layout.Expr.var "mCuSeqlensQ.stride")[0]])
          (Layout.Expr.var "seqlen_q_static"))) = some (.int 0) := by
  have h1 := eval_cuq_zero_succ B b
  have h0 := eval_cuq_zero B b.val (by omega)
  have hsq : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) (Layout.Expr.var "mSeqUsedQ.given") =
      some (.int 0) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, Option.isSome_some]
  have hcq : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) (Layout.Expr.var "mCuSeqlensQ.given") =
      some (.int 1) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, Option.isSome_some]
  rw [eval_ite_zero hsq, eval_ite_one hcq]
  exact eval_sub_zero h1 h0

private theorem pre_for_seqlen_k (B : ℕ) (b : Fin B) :
    eval binding params (launchFor B) (fillZero32 4096 (B + 1))
      ((Layout.Expr.var "mSeqUsedK.given").ite
            ((Layout.Expr.var "mSeqUsedK")[↑↑b * (Layout.Expr.var "mSeqUsedK.stride")[0]])
            ((Layout.Expr.var "mCuSeqlensK.given").ite
              ((Layout.Expr.var "mCuSeqlensK")[((↑↑b : Layout.Expr) + (↑(1 : ℕ) : Layout.Expr)) * (Layout.Expr.var "mCuSeqlensK.stride")[0]] -
                (Layout.Expr.var "mCuSeqlensK")[↑↑b * (Layout.Expr.var "mCuSeqlensK.stride")[0]])
              (Layout.Expr.var "seqlen_k_static")) -
          (Layout.Expr.var "mLeftPadK.given").ite
            ((Layout.Expr.var "mLeftPadK")[↑↑b * (Layout.Expr.var "mLeftPadK.stride")[0]]) 0 +
        (Layout.Expr.var "mCuSeqlensKNew.given").ite
          ((Layout.Expr.var "mCuSeqlensKNew")[((↑↑b : Layout.Expr) + (↑(1 : ℕ) : Layout.Expr)) * (Layout.Expr.var "mCuSeqlensKNew.stride")[0]] -
            (Layout.Expr.var "mCuSeqlensKNew")[↑↑b * (Layout.Expr.var "mCuSeqlensKNew.stride")[0]])
          (Layout.Expr.var "seqlen_k_new_static")) = some (.int 0) := by
  have r8 : (paramMemFor B).rd 8 = some ⟨.w32, .int 0⟩ := (paramFor_rd B).2.2.1
  have i8 : MemRead.intAt? (launchFor B).param 8 .w32 = some 0 := (intAt?_of_rd_int r8).2
  have h1 := eval_cuk_zero_succ B b
  have h0 := eval_cuk_zero B b.val (by omega)
  have hsk : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) (Layout.Expr.var "mSeqUsedK.given") =
      some (.int 0) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, Option.isSome_some]
  have hck : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) (Layout.Expr.var "mCuSeqlensK.given") =
      some (.int 1) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, Option.isSome_some]
  have hlp : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) (Layout.Expr.var "mLeftPadK.given") =
      some (.int 0) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, Option.isSome_some]
  have hkn : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) (Layout.Expr.var "mCuSeqlensKNew.given") =
      some (.int 0) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, Option.isSome_some]
  have hsn : eval binding params (launchFor B) (fillZero32 4096 (B + 1)) (Layout.Expr.var "seqlen_k_new_static") =
      some (.int 0) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, i8, signedBits, Option.isSome_some]
  have hpart1 : eval binding params (launchFor B) (fillZero32 4096 (B + 1))
      ((Layout.Expr.var "mSeqUsedK.given").ite
        ((Layout.Expr.var "mSeqUsedK")[↑↑b * (Layout.Expr.var "mSeqUsedK.stride")[0]])
        ((Layout.Expr.var "mCuSeqlensK.given").ite
          ((Layout.Expr.var "mCuSeqlensK")[((↑↑b : Layout.Expr) + (↑(1 : ℕ) : Layout.Expr)) * (Layout.Expr.var "mCuSeqlensK.stride")[0]] -
            (Layout.Expr.var "mCuSeqlensK")[↑↑b * (Layout.Expr.var "mCuSeqlensK.stride")[0]])
          (Layout.Expr.var "seqlen_k_static"))) = some (.int 0) := by
    rw [eval_ite_zero hsk, eval_ite_one hck]
    exact eval_sub_zero h1 h0
  have hpart2 : eval binding params (launchFor B) (fillZero32 4096 (B + 1))
      ((Layout.Expr.var "mLeftPadK.given").ite
        ((Layout.Expr.var "mLeftPadK")[↑↑b * (Layout.Expr.var "mLeftPadK.stride")[0]]) 0) = some (.int 0) := by
    rw [eval_ite_zero hlp]; rfl
  have hpart3 : eval binding params (launchFor B) (fillZero32 4096 (B + 1))
      ((Layout.Expr.var "mCuSeqlensKNew.given").ite
        ((Layout.Expr.var "mCuSeqlensKNew")[((↑↑b : Layout.Expr) + (↑(1 : ℕ) : Layout.Expr)) * (Layout.Expr.var "mCuSeqlensKNew.stride")[0]] -
          (Layout.Expr.var "mCuSeqlensKNew")[↑↑b * (Layout.Expr.var "mCuSeqlensKNew.stride")[0]])
        (Layout.Expr.var "seqlen_k_new_static")) = some (.int 0) := by
    rw [eval_ite_zero hkn]; exact hsn
  exact eval_add_zero (eval_sub_zero hpart1 hpart2) hpart3

private theorem pre_for (B : ℕ) (hB : B < 2 ^ 31) :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec (szFor B)) params binding (launchFor B)).pre
      (stateFor B) (inFor B) (fillZero32 4096 (B + 1)) := by
  obtain ⟨_, _, _, _, _, r48, r52, r56, r60, r64, r68, r69, r72, r76, r80, r84, r85, r88, _, _, _, _⟩ := paramFor_rd B
  have i48  : MemRead.intAt? (launchFor B).param 48 .w32 = some (B : ℤ) := (intAt?_of_rd_int r48).2
  have i52  : MemRead.intAt? (launchFor B).param 52 .w32 = some 1 := (intAt?_of_rd_int r52).2
  have i56  : MemRead.intAt? (launchFor B).param 56 .w32 = some 1 := (intAt?_of_rd_int r56).2
  have i60  : MemRead.intAt? (launchFor B).param 60 .w32 = some 128 := (intAt?_of_rd_int r60).2
  have i64  : MemRead.intAt? (launchFor B).param 64 .w32 = some 0 := (intAt?_of_rd_int r64).2
  have i68  : MemRead.intAt? (launchFor B).param 68 .w8 = some 0 := (intAt?_of_rd_int r68).2
  have i69  : MemRead.intAt? (launchFor B).param 69 .w8 = some 7 := (intAt?_of_rd_int r69).2
  have i72  : MemRead.intAt? (launchFor B).param 72 .w32 = some 128 := (intAt?_of_rd_int r72).2
  have i76  : MemRead.intAt? (launchFor B).param 76 .w32 = some 128 := (intAt?_of_rd_int r76).2
  have i80  : MemRead.intAt? (launchFor B).param 80 .w32 = some 0 := (intAt?_of_rd_int r80).2
  have i84  : MemRead.intAt? (launchFor B).param 84 .w8 = some 0 := (intAt?_of_rd_int r84).2
  have i85  : MemRead.intAt? (launchFor B).param 85 .w8 = some 7 := (intAt?_of_rd_int r85).2
  have i88  : MemRead.intAt? (launchFor B).param 88 .w32 = some 128 := (intAt?_of_rd_int r88).2
  have htm_enc : "tile_m_divmod" ++ ".encodedDivisor" = "tile_m_divmod.encodedDivisor" := rfl
  have htm_mul : "tile_m_divmod" ++ ".multiplier" = "tile_m_divmod.multiplier" := rfl
  have htm_s1  : "tile_m_divmod" ++ ".shift1" = "tile_m_divmod.shift1" := rfl
  have htm_s2  : "tile_m_divmod" ++ ".shift2" = "tile_m_divmod.shift2" := rfl
  have htm_div : "tile_m_divmod" ++ ".divisor" = "tile_m_divmod.divisor" := rfl
  have htn_enc : "tile_n_divmod" ++ ".encodedDivisor" = "tile_n_divmod.encodedDivisor" := rfl
  have htn_mul : "tile_n_divmod" ++ ".multiplier" = "tile_n_divmod.multiplier" := rfl
  have htn_s1  : "tile_n_divmod" ++ ".shift1" = "tile_n_divmod.shift1" := rfl
  have htn_s2  : "tile_n_divmod" ++ ".shift2" = "tile_n_divmod.shift2" := rfl
  have htn_div : "tile_n_divmod" ++ ".divisor" = "tile_n_divmod.divisor" := rfl
  have hgx  : (launchFor B).nctaid.x = (B + 991) / 992 := rfl
  have hgy  : (launchFor B).nctaid.y = 1 := rfl
  have hgz  : (launchFor B).nctaid.z = 1 := rfl
  have hsbB : signedBits .w32 (B : ℤ) = (B : ℤ) := by
    unfold signedBits; change (if (B : ℤ) < 2 ^ (32 - 1) then (B : ℤ) else (B : ℤ) - 2 ^ 32) = B
    split_ifs <;> omega
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashPrepareScheduler_spec, szFor, stateFor, inFor,
    Spec.Lowering.lower]
  refine ⟨?_, ?_⟩
  · -- Pre
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun _ h => nomatch h),
      (fun _ => ⟨by change 0 + 128 ≤ 2 ^ 31; decide, by change 0 + 128 ≤ 2 ^ 31; decide,
        by change 16 * ((0 + 128 - 1) / 128) < 2 ^ 31; decide⟩),
      (fun _ h => absurd (Or.inr rfl) h)⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. seqlen_q
      refine (Spec.Lowering.Tolerance.holds_none _ _ _ _).mpr ?_
      dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Shape.forall_index_dim]
      intro b
      rw [Spec.Shape.forall_index_scalar]
      dsimp (config := { instances := true }) only [Option.map_none, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_nat, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_nat, Spec.Lowering.Tolerance.elemHolds_none, cast_eq, SrcValue.Same]
      have hq := pre_for_seqlen_q B b
      simp only [Spec.Layout.Expr.getElem_eq, Spec.Layout.Expr.getElem_nat_eq] at hq
      rw [hq]; rfl
    · -- 2. seqlen_k
      refine (Spec.Lowering.Tolerance.holds_none _ _ _ _).mpr ?_
      dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Shape.forall_index_dim]
      intro b
      rw [Spec.Shape.forall_index_scalar]
      dsimp (config := { instances := true }) only [Option.map_none, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_nat, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_nat, Spec.Lowering.Tolerance.elemHolds_none, cast_eq, SrcValue.Same]
      have hk := pre_for_seqlen_k B b
      simp only [Spec.Layout.Expr.getElem_eq, Spec.Layout.Expr.getElem_nat_eq] at hk
      rw [hk]; rfl
    · -- 3. tile_m
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, Option.isSome_some, SrcValue.Same]
    · -- 4. tile_n
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, Option.isSome_some, SrcValue.Same]
    · -- 5. tile_m_divmod.divisor = tile_m
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        i72, signedBits, Option.isSome_some]
    · -- 6. tile_n_divmod.divisor = tile_n
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        i88, signedBits, Option.isSome_some]
    · -- 7. ∀ n : Fin (2^31), fastDivmodV2 tile_m_divmod n
      intro ⟨n, hn⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Layout.Expr.fastDivmodV2, htm_mul, htm_s1, htm_s2, htm_div, i64, i68, i69, i72, signedBits, Option.isSome_some]
      simp [Int.tdiv_one]
    · -- 8. ∀ n : Fin (2^31), fastDivmodV2 tile_n_divmod n
      intro ⟨n, hn⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Layout.Expr.fastDivmodV2, htn_mul, htn_s1, htn_s2, htn_div, i80, i84, i85, i88, signedBits, Option.isSome_some]
      simp [Int.tdiv_one]
    · -- 9. fastDivmodV2Encoding tile_m_divmod
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Layout.Expr.fastDivmodV2Encoding, htm_enc, htm_div, i60, i72, signedBits, Option.isSome_some]
    · -- 10. fastDivmodV2Encoding tile_n_divmod
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Layout.Expr.fastDivmodV2Encoding, htn_enc, htn_div, i76, i88, signedBits, Option.isSome_some]
    · -- 11. qhead_per_khead
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, Option.isSome_some, SrcValue.Same]
    · -- 12. nheads_computed
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, Option.isSome_some, SrcValue.Same]
    · -- 13. num_sm
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, i52, signedBits,
        Option.isSome_some, SrcValue.Same]
    · -- 14. num_splits_static
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, i56, signedBits,
        Option.isSome_some, SrcValue.Same]
    · -- 15. max_kvblocks_in_l2
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, Option.isSome_some, SrcValue.Same]
    · -- 16. packgqa
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, Option.isSome_some, SrcValue.Same]
    · -- 17. zfill_padded_output
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, Option.isSome_some, SrcValue.Same]
    · -- 18. n_blocks_per_split = none (absent)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟩
      have h0 : Spec.Lowering.srcValue (𝕜 := ℝ) (none : Option ℕ) = none :=
        (dite_eq_left_of_eq_true (eq_self _)).trans rfl
      simp [Spec.Lowering.absent, Spec.Lowering.Tolerance.elemHolds_none,
        Option.entries, HasEntries.entriesOf, HasSpecEntryType.specEntryType,
        GetElem.getElem, Spec.Shape.at, SrcValue.Same, h0]
    · -- 19. B = num_batch
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, i48, hsbB,
        Option.isSome_some, SrcValue.Same]
    · -- 20. num_m_blocks.isSome
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, Option.isSome_some, SrcValue.Same]
    · -- 21. num_splits_dynamic.isSome
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, Option.isSome_some, SrcValue.Same]
    · -- 22. num_nheads_in_l2.isSome
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, Option.isSome_some, SrcValue.Same]
    · -- 23. tile_count_semaphore.isSome
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none, Option.isSome_some, SrcValue.Same]
    · -- 24. num_batch ≤ 31 * num_warps ∨ num_warps = 32
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        i48, hsbB, Option.isSome_some]
      exact em _
    · -- 25. grid = ((num_batch + 991) / 992, 1, 1)
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        i48, hsbB, hgx, hgy, hgz, Option.isSome_some]
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega

/-- **Formal Counterexample Disproof 1 (Empty Batch `B = 0`)**:
Proves `¬ summary.ElementsWritten (memSpec (𝕜 := ℝ))` at the valid launch `B = 0`, where
`gridDim.x = (0 + 991) / 992 = 0` launches zero CTAs so `tile_count_semaphore` (output view 3)
has no writer in the grid. -/
theorem not_elements_written_empty_batch :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block (launchFor 0) ∧
    MemIntFits (fillZero32 4096 1) ∧
    (memSpec (𝕜 := ℝ)).Specialized (launchFor 0) ∧
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec (szFor 0)) params binding (launchFor 0)).pre
      (stateFor 0) (inFor 0) (fillZero32 4096 1) ∧
    ¬ summary.ElementsWritten (memSpec (𝕜 := ℝ)) := by
  have hL := launchFits_for 0 (by decide)
  have hM := memIntFits_fillZero32 4096 1
  have hS : (memSpec (𝕜 := ℝ)).Specialized (launchFor 0) := fun _ hd => nomatch hd
  have hpre := pre_for 0 (by decide)
  refine ⟨hL, hM, hS, hpre, ?_⟩
  intro hEW
  have hcuts : summary.CutValSatisfies (launchFor 0) (fillZero32 4096 1) zeroCutVal := fun cl hcl => nomatch hcl
  obtain ⟨_, _, _, cid, _, _, _, hgrid, _⟩ :=
    hEW 3 (by decide) (launchFor 0) (fillZero32 4096 1) (szFor 0) (stateFor 0) (inFor 0) zeroCutVal
      hL hM hS hpre hcuts _ rfl _ rfl PUnit.unit
  have hcx : cid.x < 0 := hgrid.1
  omega

/-- **Formal Counterexample Disproof 2 (Signed Int32 `batch_idx` Overflow at `B = 2147483585`)**:
Proves `¬ summary.WritesLand (memSpec (𝕜 := ℝ))` at the valid launch `B = 2147483585`
(`2164802 * 992 + 1`), where CTA `⟨2164802, 0, 0⟩`, thread `66` (warp 2, lane 2) computes
`batch_idx = 2164802 * 992 + 2 * 31 + 2 = 2^31`, which wraps in signed 32-bit `mad.lo.s32` to
`-2^31 < B`. The write guard `t3` holds, yet the element index `t5 = 2^31 ≥ B` is out of shape
and the store writes 8 GiB below `num_m_blocks_ptr`. -/
theorem not_writes_land_batch_idx_overflow :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block (launchFor 2147483585) ∧
    MemIntFits (fillZero32 4096 2147483586) ∧
    (memSpec (𝕜 := ℝ)).Specialized (launchFor 2147483585) ∧
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec (szFor 2147483585)) params binding (launchFor 2147483585)).pre
      (stateFor 2147483585) (inFor 2147483585) (fillZero32 4096 2147483586) ∧
    ¬ summary.WritesLand (memSpec (𝕜 := ℝ)) := by
  have hL := launchFits_for 2147483585 (by decide)
  have hM := memIntFits_fillZero32 4096 2147483586
  have hS : (memSpec (𝕜 := ℝ)).Specialized (launchFor 2147483585) := fun _ hd => nomatch hd
  have hpre := pre_for 2147483585 (by decide)
  refine ⟨hL, hM, hS, hpre, ?_⟩
  intro hWL
  have hcuts : summary.CutValSatisfies (launchFor 2147483585) (fillZero32 4096 2147483586) zeroCutVal :=
    fun cl hcl => nomatch hcl
  have hw1_mem : summary.writes[1] ∈ summary.writes := List.getElem_mem (by decide)
  have hland1 := hWL (launchFor 2147483585) (fillZero32 4096 2147483586) (szFor 2147483585)
    (stateFor 2147483585) (inFor 2147483585) zeroCutVal hL hM hS hpre hcuts summary.writes[1] hw1_mem
  have hgrid : InGrid (launchFor 2147483585) summary.ntid ⟨2164802, 0, 0⟩ 66 :=
    ⟨by decide, by decide, by decide, by decide⟩
  obtain ⟨-, hbody⟩ := hland1 ⟨2164802, 0, 0⟩ 66 hgrid
  have F := extractPre hL hpre
  have hcx : cutIterEnv zeroCutVal (launchFor 2147483585) ⟨2164802, 0, 0⟩ 66 none 0 (.sreg .ctaidX) = some (.int 2164802) := by
    simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
  have htid : cutIterEnv zeroCutVal (launchFor 2147483585) ⟨2164802, 0, 0⟩ 66 none 0 .tid = some (.int 66) := by
    simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt]
  have hp48 : cutIterEnv zeroCutVal (launchFor 2147483585) ⟨2164802, 0, 0⟩ 66 none 0 (.param 48 .w32) =
      some (.int (paramInt (launchFor 2147483585) 48 .w32)) := by
    simp [cutIterEnv, cutThreadEnv, withCutVal, threadEnv, LoopSummary.envAt, F.hload_48]
  obtain ⟨_, ht3, ht5⟩ := evalInt_t2_t3_t5 F (M := fillZero32 4096 2147483586) hcx htid hp48 (by decide) (by decide)
  have hgd : HoldsIn (cutIterEnv zeroCutVal (launchFor 2147483585) ⟨2164802, 0, 0⟩ 66 none 0)
      (fillZero32 4096 2147483586) t3 := by
    rw [holdsIn_iff_evalInt ht3]
    dsimp only [szFor]
    decide
  have hw1_eq : summary.writes[1] = {
    site := 119, guard := t3,
    addr := SymTerm.app2 (Fn2.ibin IBin.add ⟨.s, .w64⟩) (SymTerm.var (.param 112 .w64)) t4,
    bytes := 4, span := 1, elem := { view := 0, indices := [t5] },
    loop := none, atomic := false,
    writerCta := [(Var.sreg SReg.ctaidX, t7)], writerThread := t9,
    writerInst := [], writerDomain := [t10, t11] } := rfl
  rw [hw1_eq] at hbody
  obtain ⟨view, hview, _, _, idx, hidx, _, _, _, _, hrun⟩ := hbody 0 rfl hgd _ rfl
  dsimp only [MemSpec.of, memSpec, FlashPrepareScheduler_spec] at hview
  injection hview with hv_eq; subst hv_eq
  have hidx_val : idx = [2147483648] := by
    unfold ViewElem.indicesAt at hidx
    simp only [List.mapM_cons, List.mapM_nil, bind, ht5, Option.bind_some, pure,
      Option.some.injEq] at hidx
    exact hidx.symm
  subst hidx_val
  rcases hrun with hin | ⟨hbuf, -⟩
  · have hsh := (hin 0 (by decide)).1
    change (Spec.Shape.dim 2147483585 fun _ => Spec.Shape.scalar).InShape [2147483648] at hsh
    exact absurd hsh.1.2 (by decide)
  · -- `num_m_blocks_ptr.shape[0]` (offset 120) is absent in `paramMemFor 2147483585`, so `hasBuffer = false`.
    have r112 : (paramMemFor 2147483585).rd 112 = some ⟨.w64, .int 32768⟩ :=
      (paramFor_rd 2147483585).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hrd120 : (paramMemFor 2147483585).rd 120 = none := by
      simp only [paramMemFor, Mem.rd_wr_ne, Mem.rd_empty, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
    have hload120 : MemRead.load (launchFor 2147483585).param 120 .w32 = none := by
      simp [launchFor, MemRead.load, MemRead.cellAt?, MemRead.zeroAt, MemRead.zeroAt.go,
        MemRead.loadParts, Width.half?, Width.wider, Width.bytes, Mem.memRead_rd, hrd120, r112]
    have hbd : Spec.Lowering.bufferDims binding params (launchFor 2147483585) "num_m_blocks_ptr" = none := by
      have hsrc : Spec.Lowering.srcVar binding params (launchFor 2147483585) "num_m_blocks_ptr.shape[0]" = none := by
        lowered_simp [↓reduceSrcVarFast, srcVarFromOpt, binding, params, hload120, MemRead.intAt?]
      unfold Spec.Lowering.bufferDims
      have hrank : ((List.range 8).takeWhile fun k => (binding ("num_m_blocks_ptr" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 1 := by
        decide
      rw [hrank]
      have hs0 : "num_m_blocks_ptr" ++ ".shape[" ++ toString (0 : ℕ) ++ "]" = "num_m_blocks_ptr.shape[0]" := rfl
      simp only [Nat.one_ne_zero, ↓reduceIte, List.range_one, List.mapM_cons, List.mapM_nil,
        hs0, hsrc, Option.bind_none, bind]
    simp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer, MemSpec.of, memSpec,
      hbd, Option.isSome_none, Bool.and_false] at hbuf
    exact Bool.noConfusion hbuf

end PrepareSchedulerCounterexamples

/-! ## 6. Axiom Audit -/

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms read_events_land
#print axioms output_places
#print axioms one_writer_safe
#print axioms writes_land_safe
#print axioms elements_written_safe
#print axioms all_structural_safe
#print axioms not_elements_written_empty_batch
#print axioms not_writes_land_batch_idx_overflow

end FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.sm100_a9983ac072.Structural
