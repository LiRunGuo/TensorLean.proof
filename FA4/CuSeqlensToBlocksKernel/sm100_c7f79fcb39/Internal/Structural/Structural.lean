import FA4.CuSeqlensToBlocksKernel.sm100_c7f79fcb39.Internal.Structural.Summary

/-!
# Release-Clean `ProofCore` Structural Certificate: FA-4 `CuBlocksToBatchKernel` (sm100)

Proves `launch_fits_of_cuda`, `view_forms`, and `all_structural` (`RunValAllStructuralUnder`)
for `CuBlocksToBatchKernel` (`sm100_c7f79fcb39`) strictly inside `ProofCore` (0 `Check`, 0 `ErrorBound`,
0 SMT, 0 `sorryAx`, 0 `native_decide`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_c7f79fcb39.Structural

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuBlocksToBatchKernel_object_at__tensorptri32gmemo1_tensorptri32gmemo1_0
open CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Launch Contract & View Forms -/

theorem launch_fits_of_cuda {L : Launch 𝕜} (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  refine summary.launchFits_of_cuda (S := memSpec (𝕜 := 𝕜)) rfl ?_ hL
  intro p hp
  have hp' : p ∈ [(24, Width.w32), (8, Width.w32), (0, Width.w64), (16, Width.w64)] := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl
  · exact ⟨"mBlocksToBatchIdx.shape[0]", _, 8, .int .w32 true, params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mCuTotalBlocks.shape[0]", _, 8, .int .w32 true, params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mCuTotalBlocks", _, 0, .pointer (.int .w32 true), params[0], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"mBlocksToBatchIdx", _, 0, .pointer (.int .w32 true), params[1], rfl, by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, CuBlocksToBatchKernel_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl
    exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

/-! ## 2. Runtime Oracle Contract for the Binary-Search Loop (`$L__BB0_3`, site 15) -/

/-- Exact PTX execution contract for `CuBlocksToBatchKernel`'s binary search loop (`site 15`,
`$L__BB0_3`, carried registers `16 = hi`, `17 = lo`): `rv.spec "sz.B"` matches `sz.B`,
`mCuTotalBlocks` sits inside the 64-bit address space, and whenever a grid thread enters the loop
(`idx < N ∧ 1 ≤ B`), `rv.trips 15` and `rv.carried 15 3 16/17` follow the exact binary-search
recurrence starting at `(lo, hi) = (0, B)` until `lo = hi`. -/
def SafeRun (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (rv : RunVal 𝕜) : Prop :=
  rv.spec "sz.B" [] = some (.int sz.B) ∧
  paramInt L 0 .w64 + ((sz.B + 1 : ℕ) : ℤ) * 4 ≤ 2 ^ 64 ∧
  ∀ (cid : Dim3) (t : ℕ), InGrid L summary.ntid cid t →
    cid.x * 128 + t < sz.N → 1 ≤ sz.B →
    let ctaKey : ℤ := (cid.z : ℤ) * 140737488355328 + (cid.y : ℤ) * 2147483648 + (cid.x : ℤ)
    ∃ (k_trips : ℕ) (lo hi : ℕ → ℕ),
      1 ≤ k_trips ∧ k_trips < 2 ^ 64 ∧
      rv.trips 15 ctaKey t = some (k_trips : ℤ) ∧
      lo 0 = 0 ∧ hi 0 = sz.B ∧
      (∀ j < k_trips, lo j < hi j) ∧
      lo k_trips = hi k_trips ∧
      (∀ j < k_trips,
        rv.carried 15 3 16 t j = some (.int (hi j)) ∧
        rv.carried 15 3 17 t j = some (.int (lo j))) ∧
      (∀ j < k_trips,
        let mid := (hi j + lo j) / 2
        ∀ v : ℤ, M₀.load (paramInt L 0 .w64 + ((mid + 1 : ℕ) : ℤ) * 4).toNat .w32 = some (.int v) →
          if ((cid.x * 128 + t : ℕ) : ℤ) < toSigned .w32 v then
            hi (j + 1) = mid ∧ lo (j + 1) = lo j
          else
            hi (j + 1) = hi j ∧ lo (j + 1) = mid + 1)

/-! ## 3. Precondition Extraction & Concrete Subterm Evaluators -/

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (i : (memSpec (𝕜 := 𝕜)).In sz) where
  hntid    : L.ntid = some ⟨128, 1, 1⟩
  hload_0  : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hint_0   : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  h0_0     : 0 ≤ paramInt L 0 .w64
  h0_lt    : paramInt L 0 .w64 < 2 ^ 64
  hload_8  : MemRead.load L.param 8 .w32 = some (.int (paramInt L 8 .w32))
  h8_eq    : paramInt L 8 .w32 = (sz.B : ℤ) + 1
  hload_16 : MemRead.load L.param 16 .w64 = some (.int (paramInt L 16 .w64))
  hint_16  : MemRead.intAt? L.param 16 .w64 = some (paramInt L 16 .w64)
  h16_0    : 0 ≤ paramInt L 16 .w64
  h16_lt   : paramInt L 16 .w64 < 2 ^ 64
  hload_24 : MemRead.load L.param 24 .w32 = some (.int (paramInt L 24 .w32))
  h24_eq   : paramInt L 24 .w32 = (sz.N : ℤ)
  hN_lt    : sz.N < 2 ^ 31
  hB_bound : 2 * sz.B ≤ 2 ^ 31
  hgx      : L.nctaid.x = (sz.N + 127) / 128
  hgy      : L.nctaid.y = 1
  hgz      : L.nctaid.z = 1
  hcu_load : ∀ b : Fin (sz.B + 1),
    ∃ z : ℤ, M₀.load (paramInt L 0 .w64 + (b.val : ℤ) * 4).toNat .w32 = some (.int z) ∧
      0 ≤ z ∧ z < 2 ^ 31 ∧ z = (i.mCuTotalBlocks b : ℤ)

private theorem h_cu_shape_str :
    ((Layout.Expr.var "mCuTotalBlocks.shape").get (Layout.Expr.lit 0)).toString = "mCuTotalBlocks.shape[0]" := rfl
private theorem h_cu_shape_val :
    binding "mCuTotalBlocks.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuBlocksToBatchKernel_object_at__tensorptri32gmemo1_tensorptri32gmemo1_0_param_0" 8 (.int .w32 true)) := rfl
private theorem h_b2b_shape_str :
    ((Layout.Expr.var "mBlocksToBatchIdx.shape").get (Layout.Expr.lit 0)).toString = "mBlocksToBatchIdx.shape[0]" := rfl
private theorem h_b2b_shape_val :
    binding "mBlocksToBatchIdx.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuBlocksToBatchKernel_object_at__tensorptri32gmemo1_tensorptri32gmemo1_0_param_1" 8 (.int .w32 true)) := rfl
private theorem h_cu_stride_str :
    ((Layout.Expr.var "mCuTotalBlocks.stride").get (Layout.Expr.lit 0)).toString = "mCuTotalBlocks.stride[0]" := rfl
private theorem h_cu_stride_val :
    binding "mCuTotalBlocks.stride[0]" = some (.compileTime 1) := rfl
private theorem h_b2b_stride_str :
    ((Layout.Expr.var "mBlocksToBatchIdx.stride").get (Layout.Expr.lit 0)).toString = "mBlocksToBatchIdx.stride[0]" := rfl
private theorem h_b2b_stride_val :
    binding "mBlocksToBatchIdx.stride[0]" = some (.compileTime 1) := rfl

private theorem eval_mCuTotalBlocks_addr {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (h0 : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)) (b : ℕ) :
    Spec.Lowering.eval binding params L M₀
      (Layout.Expr.var "mCuTotalBlocks" + (b : Layout.Expr) * (Layout.Expr.var "mCuTotalBlocks.stride").get (Layout.Expr.lit 0)) =
      some (.pointer (paramInt L 0 .w64 + (b : ℤ) * 4) (.int .w32 true)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h_cu_stride_str, h_cu_stride_val, h0]
  rfl

private theorem eval_mBlocksToBatchIdx_addr {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (h16 : MemRead.intAt? L.param 16 .w64 = some (paramInt L 16 .w64)) (n : ℕ) :
    Spec.Lowering.eval binding params L M₀
      (Layout.Expr.var "mBlocksToBatchIdx" + (n : Layout.Expr) * (Layout.Expr.var "mBlocksToBatchIdx.stride").get (Layout.Expr.lit 0)) =
      some (.pointer (paramInt L 16 .w64 + (n : ℤ) * 4) (.int .w32 true)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h_b2b_stride_str, h_b2b_stride_val, h16]
  rfl

set_option maxRecDepth 4096 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz i := by
  have ⟨h0_l, h0_i, h0_0, h0_lt⟩ := hL.intParam_facts (off := 0) (w := .w64) (by decide) (by decide)
  have ⟨h8_l, h8_i, h8_0, h8_lt⟩ := hL.intParam_facts (off := 8) (w := .w32) (by decide) (by decide)
  have ⟨h16_l, h16_i, h16_0, h16_lt⟩ := hL.intParam_facts (off := 16) (w := .w64) (by decide) (by decide)
  have ⟨h24_l, h24_i, h24_0, h24_lt⟩ := hL.intParam_facts (off := 24) (w := .w32) (by decide) (by decide)
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, CuBlocksToBatchKernel_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨⟨_, hB_bound⟩, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨hcu_in, hB_in, hN_in, hG_in⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h_cu_shape_str, h_cu_shape_val, h_b2b_shape_str, h_b2b_shape_val, h8_i, h24_i] at hB_in hN_in hG_in
  have h8_signed : signedBits .w32 (paramInt L 8 .w32) = (sz.B : ℤ) + 1 := by omega
  have h8_eq : paramInt L 8 .w32 = (sz.B : ℤ) + 1 := by
    have hnn : 0 ≤ signedBits .w32 (paramInt L 8 .w32) := by omega
    have ⟨_, hs⟩ := (signedBits_nonneg_iff_of_fits h8_0 h8_lt).mp hnn
    omega
  have h24_signed : signedBits .w32 (paramInt L 24 .w32) = (sz.N : ℤ) := by omega
  have h24_eq : paramInt L 24 .w32 = (sz.N : ℤ) ∧ sz.N < 2 ^ 31 := by
    have hnn : 0 ≤ signedBits .w32 (paramInt L 24 .w32) := by omega
    have ⟨hlt, hs⟩ := (signedBits_nonneg_iff_of_fits h24_0 h24_lt).mp hnn
    exact ⟨by omega, by simp [Width.bits] at hlt; omega⟩
  rw [h24_signed] at hG_in
  have hgx : L.nctaid.x = (sz.N + 127) / 128 := by
    have h1 := hG_in.2.1
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at h1
    omega
  have hgy : L.nctaid.y = 1 := by have := hG_in.2.2.1; omega
  have hgz : L.nctaid.z = 1 := by have := hG_in.2.2.2; omega
  have hcu_load : ∀ b : Fin (sz.B + 1),
      ∃ z : ℤ, M₀.load (paramInt L 0 .w64 + (b.val : ℤ) * 4).toNat .w32 = some (.int z) ∧
        0 ≤ z ∧ z < 2 ^ 31 ∧ z = (i.mCuTotalBlocks b : ℤ) := by
    simp only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer] at hcu_in
    dsimp only [Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] at hcu_in
    simp only [cast_eq, Option.map_some] at hcu_in
    intro b
    have hb := hcu_in (Sigma.mk b PUnit.unit)
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Lowering.tensor_nil,
      Spec.Lowering.instHasSpecEntryTypeα] at hb
    simp only [Spec.Layout.Expr.add_eq, Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.natCast_eq,
      Spec.Layout.Expr.getElem_nat_eq, Nat.cast_zero] at hb
    have haddr_eq : Spec.Lowering.eval binding params L M₀
        (Layout.Expr.add (Layout.Expr.var "mCuTotalBlocks")
          (Layout.Expr.mul (Layout.Expr.lit (b.val : ℤ))
            (Layout.Expr.get (Layout.Expr.var "mCuTotalBlocks.stride") (Layout.Expr.lit 0)))) =
        some (.pointer (paramInt L 0 .w64 + (b.val : ℤ) * 4) (.int .w32 true)) :=
      eval_mCuTotalBlocks_addr h0_i b.val
    rw [haddr_eq] at hb
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer,
      Spec.Lowering.instHasSpecEntryTypeα] at hb
    rw [Spec.Lowering.absent_nat, Spec.Lowering.srcValue_nat] at hb
    unfold Spec.Lowering.deref Spec.Lowering.read at hb
    simp only [Bool.false_eq_true, ↓reduceIte, show ¬ (paramInt L 0 .w64 + (b.val : ℤ) * 4 < 0) by omega,
      SrcType.ptxWidth, Option.bind_eq_bind, Option.bind_some] at hb
    cases hl : MemRead.load M₀ (paramInt L 0 .w64 + (b.val : ℤ) * 4).toNat .w32 with
    | none => simp [hl, Spec.Lowering.SrcValue.Same] at hb
    | some v =>
      rw [hl] at hb
      cases v with
      | int z =>
        simp only [Option.bind_some, SrcType.decode, Spec.Lowering.SrcValue.Same,
          Option.some.injEq, SrcValue.int.injEq] at hb
        have ⟨hz0, hz32⟩ := hM _ _ _ hl
        split_ifs at hb with hlt
        · simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hlt
          exact ⟨z, hl, hz0, hlt, hb⟩
        · simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hlt hb hz32
          have hge : (0 : ℤ) ≤ ((i.mCuTotalBlocks b : ℕ) : ℤ) := Int.natCast_nonneg _
          omega
      | num _ _ | pair _ _ => simp [SrcType.decode, Spec.Lowering.SrcValue.Same] at hb
  exact ⟨hL.1, h0_l, h0_i, h0_0, h0_lt, h8_l, h8_eq, h16_l, h16_i, h16_0, h16_lt, h24_l, h24_eq.1, h24_eq.2,
    hB_bound, hgx, hgy, hgz, hcu_load⟩

/-! ### Shared Term Definitions (matching `Summary.lean`) -/

private abbrev t0 : SymTerm :=
  .app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7)) (.var .tid)
private abbrev t1 : SymTerm :=
  .app1 .pnot (.app2 (.setp .le ⟨.s, .w32⟩) (.var (.param 24 .w32)) t0)
private abbrev t5 : SymTerm :=
  .app2 (.setp .lt ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 2)
private abbrev t6 : SymTerm :=
  .app2 (.pbin .and) t1 (.app1 .pnot t5)
private abbrev t14 : SymTerm :=
  .app2 (.ibin .add ⟨.u, .w64⟩)
    (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.var (.sreg .ctaidZ)) (.const 140737488355328))
    (.app2 (.ibin .add ⟨.u, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.var (.sreg .ctaidY)) (.const 2147483648))
      (.var (.sreg .ctaidX)))
private abbrev t15 : SymTerm :=
  .app2 (.tripsOf 15) t14 (.var .tid)
private abbrev loop15 : LoopSummary :=
  { depth := 0, trips := t15, tripsHold := .const 1, site := 15, entry := t6 }

private theorem or_mul128 {q r : ℕ} (hr : r < 128) : (q * 128) ||| r = q * 128 + r := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  rcases lt_or_ge k 7 with hk | hk
  · have hpow : 2 ^ (k + 1) ∣ 128 := ⟨2 ^ (6 - k), by
      rw [show (128 : ℕ) = 2 ^ 7 by decide, ← Nat.pow_add]; congr 1; omega⟩
    obtain ⟨m, hm⟩ := hpow
    have hq0 : (q * 128).testBit k = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, bne_eq_false_iff_eq]
      have hdiv : q * 128 / 2 ^ k = q * 2 * m := by
        rw [hm, show q * (2 ^ (k + 1) * m) = (q * 2 * m) * 2 ^ k by rw [Nat.pow_succ]; ring,
          Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      rw [hdiv, show q * 2 * m = (q * m) * 2 by ring, Nat.mul_mod_left]
    have hsum : (q * 128 + r).testBit k = r.testBit k := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      have hdiv : (q * 128 + r) / 2 ^ k = q * 2 * m + r / 2 ^ k := by
        rw [hm, show q * (2 ^ (k + 1) * m) + r = r + (q * 2 * m) * 2 ^ k by rw [Nat.pow_succ]; ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.add_comm]
      rw [hdiv, show q * 2 * m = (q * m) * 2 by ring, Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [hq0, Bool.false_or, hsum]
  · have hpow : 128 ∣ 2 ^ k := ⟨2 ^ (k - 7), by
      rw [show (128 : ℕ) = 2 ^ 7 by decide, ← Nat.pow_add, Nat.add_sub_of_le hk]⟩
    obtain ⟨m, hm⟩ := hpow
    have hlt_pow : r < 2 ^ k := lt_of_lt_of_le hr (by rw [show (128 : ℕ) = 2 ^ 7 by decide]; exact Nat.pow_le_pow_right (by decide) hk)
    have hr0 : r.testBit k = false := Nat.testBit_lt_two_pow hlt_pow
    have hdiv : (q * 128 + r) / 2 ^ k = (q * 128) / 2 ^ k := by
      rw [hm]
      have h1 : (q * 128 + r) / (128 * m) = (q * 128 + r) / 128 / m := (Nat.div_div_eq_div_mul _ _ _).symm
      have h2 : (q * 128) / (128 * m) = (q * 128) / 128 / m := (Nat.div_div_eq_div_mul _ _ _).symm
      rw [h1, h2]
      have h3 : (q * 128 + r) / 128 = q := by omega
      have h4 : (q * 128) / 128 = q := by omega
      rw [h3, h4]
    have hsum : (q * 128 + r).testBit k = (q * 128).testBit k := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [hr0, Bool.or_false, hsum]

private theorem idx_lt_2p31 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz i) {cid : Dim3} {t : ℕ} (hg : InGrid L summary.ntid cid t) :
    cid.x * 128 + t < 2 ^ 31 := by
  have hcx : cid.x < (sz.N + 127) / 128 := F.hgx ▸ hg.1
  have ht : t < 128 := hg.2.2.2
  have hN := F.hN_lt
  omega

private theorem eval_t0_t1_t5_t6 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {rv : RunVal 𝕜} (F : PreFacts L M₀ sz i) {cid : Dim3} {t : ℕ}
    (hg : InGrid L summary.ntid cid t)
    {env : Var → Option (Val 𝕜)}
    (hcx_v : env (.sreg .ctaidX) = some (.int cid.x))
    (hcy_v : env (.sreg .ctaidY) = some (.int cid.y))
    (hcz_v : env (.sreg .ctaidZ) = some (.int cid.z))
    (htid_v : env .tid = some (.int t))
    (hp8_v : env (.param 8 .w32) = some (.int ((sz.B : ℤ) + 1)))
    (hp24_v : env (.param 24 .w32) = some (.int (sz.N : ℤ))) :
    let idx := cid.x * 128 + t
    let ctaKey : ℤ := (cid.z : ℤ) * 140737488355328 + (cid.y : ℤ) * 2147483648 + (cid.x : ℤ)
    evalIntRV rv env M₀ t0 = some (idx : ℤ) ∧
    evalIntRV rv env M₀ t1 = some (if idx < sz.N then 1 else 0) ∧
    evalIntRV rv env M₀ t5 = some (if sz.B < 1 then 1 else 0) ∧
    evalIntRV rv env M₀ t6 = some (if idx < sz.N ∧ 1 ≤ sz.B then 1 else 0) ∧
    evalIntRV rv env M₀ t14 = some ctaKey := by
  have ht_lt : t < 128 := hg.2.2.2
  have hidx_lt : cid.x * 128 + t < 2 ^ 31 := idx_lt_2p31 F hg
  have hcx_lt : cid.x < 2 ^ 24 := by omega
  have hcy_0 : cid.y = 0 := by have := hg.2.1; rw [F.hgy] at this; omega
  have hcz_0 : cid.z = 0 := by have := hg.2.2.1; rw [F.hgz] at this; omega
  have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, hcx_v]
  have hcy_e : evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, hcy_v]
  have hcz_e : evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, hcz_v]
  have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, htid_v]
  have hp8_e : evalIntRV rv env M₀ (.var (.param 8 .w32)) = some ((sz.B : ℤ) + 1) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp8_v]
  have hp24_e : evalIntRV rv env M₀ (.var (.param 24 .w32)) = some (sz.N : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp24_v]
  have hshl : evalIntRV rv env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7)) =
      some ((cid.x * 128 : ℕ) : ℤ) := by
    rw [evalIntRV_shl hcx_e (evalIntRV_const _ _ _ _)]
    simp only [Width.bits, show min (7 : ℤ).toNat 32 = 7 from rfl, Int.reducePow]
    rw [Option.some.injEq, Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
  have ht0 : evalIntRV rv env M₀ t0 = some ((cid.x * 128 + t : ℕ) : ℤ) := by
    have hor := evalIntRV_ibin (op := .or) (t := ⟨.b, .w32⟩) hshl htid_e rfl
    rw [hor, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow]
    have h1 : ((cid.x * 128 : ℕ) : ℤ) % 4294967296 = ((cid.x * 128 : ℕ) : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (t : ℤ) % 4294967296 = (t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast, or_mul128 ht_lt]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hN_lt := F.hN_lt
  have hB_b := F.hB_bound
  have ht1 : evalIntRV rv env M₀ t1 = some (if cid.x * 128 + t < sz.N then 1 else 0) := by
    have hsp := evalIntRV_setp (c := .le) (t := ⟨.s, .w32⟩) hp24_e ht0
    rw [evalIntRV_pnot hsp, Option.some.injEq]
    simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow, Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  have ht5 : evalIntRV rv env M₀ t5 = some (if sz.B < 1 then 1 else 0) := by
    rw [evalIntRV_setp (c := .lt) (t := ⟨.s, .w32⟩) hp8_e (evalIntRV_const _ _ _ _), Option.some.injEq]
    simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow, Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  have ht6 : evalIntRV rv env M₀ t6 = some (if cid.x * 128 + t < sz.N ∧ 1 ≤ sz.B then 1 else 0) := by
    rw [evalIntRV_pbin_and ht1 (evalIntRV_pnot ht5), Option.some.injEq]
    by_cases h1 : cid.x * 128 + t < sz.N <;> by_cases h2 : 1 ≤ sz.B
    · have hltB : ¬ (sz.B < 1) := by omega
      simp [h1, h2, hltB]
    · have hltB : sz.B < 1 := by omega
      simp [h1, h2, hltB]
    · have hltB : ¬ (sz.B < 1) := by omega
      simp [h1, h2, hltB]
    · have hltB : sz.B < 1 := by omega
      simp [h1, h2, hltB]
  have ht14 : evalIntRV rv env M₀ t14 =
      some ((cid.z : ℤ) * 140737488355328 + (cid.y : ℤ) * 2147483648 + (cid.x : ℤ)) := by
    have hm1 := evalIntRV_ibin (op := .mulLo) (t := ⟨.u, .w64⟩) hcz_e (evalIntRV_const _ _ _ 140737488355328) rfl
    have hm2 := evalIntRV_ibin (op := .mulLo) (t := ⟨.u, .w64⟩) hcy_e (evalIntRV_const _ _ _ 2147483648) rfl
    have ha1 := evalIntRV_ibin (op := .add) (t := ⟨.u, .w64⟩) hm2 hcx_e rfl
    have ha2 := evalIntRV_ibin (op := .add) (t := ⟨.u, .w64⟩) hm1 ha1 rfl
    rw [ha2, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Int.reducePow, hcy_0, hcz_0, Nat.cast_zero,
      zero_mul, Int.zero_emod, zero_add]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨ht0, ht1, ht5, ht6, ht14⟩

/-! ### Binary-Search Floor-Div Helper for Non-Negative Sums -/

private theorem evalIntRV_cvt_s32_64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {ds : Bool} {a : SymTerm} {x : ℤ} (ha : evalIntRV rv env M₀ a = some x)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) :
    evalIntRV rv env M₀ (.app1 (.cvt true .w32 ds .w64 .w64) a) = some x := by
  rw [evalIntRV_cvt ha, Option.some.injEq]
  simp only [Width.bits, toSigned, Nat.reduceSub, Int.reducePow, bne_self_eq_false, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, Int.emod_eq_of_lt hx0 (by omega : x < 4294967296),
    show ¬((2147483648 : ℤ) ≤ x) by omega, Int.emod_eq_of_lt hx0 (by omega : x < 18446744073709551616)]

private theorem toSigned_w64_add_emod (x y : ℤ) :
    (toSigned .w64 x + y) % 2 ^ 64 = (x + y) % 2 ^ 64 := by
  unfold toSigned
  split_ifs
  · simp only [Width.bits, Int.reducePow]
    rw [Int.add_emod, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod, ← Int.add_emod]
  · rfl

private theorem eval_mid_nonneg {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ))
    (hb : evalIntRV rv env M₀ b = some (vb : ℤ))
    (hsum : va + vb < 2 ^ 31) :
    let sumT := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) a b
    let t10 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) sumT (.app2 (.shr ⟨.u, .w32⟩) sumT (.const 31))
    let t11 := SymTerm.app2 (.shr ⟨.s, .w32⟩) t10 (.const 1)
    let t12 := SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) sumT (.const 0)
    let t13 := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) t10 (.const 4294967294)
    evalIntRV rv env M₀ sumT = some ((va + vb : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t10 = some ((va + vb : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t11 = some (((va + vb) / 2 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t12 = some 0 ∧
    evalIntRV rv env M₀ t13 = some (((va + vb) &&& 4294967294 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t11
      (.app3 .selp (.app2 (.pbin .and) t12 (.app2 (.setp .ne ⟨.b, .w32⟩) sumT t13))
        (.const 4294967295) (.const 0))) = some (((va + vb) / 2 : ℕ) : ℤ) := by
  intro sumT t10 t11 t12 t13
  have hsum_ev : evalIntRV rv env M₀ sumT = some ((va + vb : ℕ) : ℤ) := by
    rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) ha hb rfl, Option.some.injEq]
    simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
      show ¬((2147483648 : ℤ) ≤ (va : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (vb : ℤ)) by omega]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
  have hshr31 : evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w32⟩) sumT (.const 31)) = some 0 := by
    rw [evalIntRV_shr hsum_ev (evalIntRV_const _ _ _ 31), Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, show min (31 : ℤ).toNat 32 = 31 from rfl, Int.reducePow]
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; rfl
  have ht10 : evalIntRV rv env M₀ t10 = some ((va + vb : ℕ) : ℤ) := by
    rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) hsum_ev hshr31 rfl, Option.some.injEq]
    simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
      show ¬((2147483648 : ℤ) ≤ ((va + vb : ℕ) : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (0 : ℤ)) by decide]
    rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht11 : evalIntRV rv env M₀ t11 = some (((va + vb) / 2 : ℕ) : ℤ) := by
    rw [evalIntRV_shr ht10 (evalIntRV_const _ _ _ 1), Option.some.injEq]
    simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, show min (1 : ℤ).toNat 32 = 1 from rfl, Int.reducePow, pow_one,
      show ¬((2147483648 : ℤ) ≤ ((va + vb : ℕ) : ℤ)) by omega]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact (Int.natCast_ediv (va + vb) 2).symm
  have ht12 : evalIntRV rv env M₀ t12 = some 0 := by
    rw [evalIntRV_setp hsum_ev (evalIntRV_const _ _ _ 0), Option.some.injEq]
    simp only [↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow, Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  have ht13 : evalIntRV rv env M₀ t13 = some (((va + vb) &&& 4294967294 : ℕ) : ℤ) := by
    rw [evalIntRV_ibin (op := .and) (t := ⟨.b, .w32⟩) ht10 (evalIntRV_const _ _ _ 4294967294) rfl, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Int.reducePow]
    have h1 : ((va + vb : ℕ) : ℤ) % 4294967296 = ((va + vb : ℕ) : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (4294967294 : ℤ) % 4294967296 = 4294967294 := by decide
    rw [h1, h2, Int.toNat_natCast, show (4294967294 : ℤ).toNat = 4294967294 from rfl]
    have hlt : (va + vb) &&& 4294967294 < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left (by omega)
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
  have hand := evalIntRV_pbin_and_left0 (b := .app2 (.setp .ne ⟨.b, .w32⟩) sumT t13) ht12
  have hsel := evalIntRV_selp (a := .const 4294967295) (va := 0) hand (fun h => by omega) (fun _ => evalIntRV_const _ _ _ 0)
  simp only [show (0 : ℤ) ≠ 1 by omega, ↓reduceIte] at hsel
  have hmid : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t11
      (.app3 .selp (.app2 (.pbin .and) t12 (.app2 (.setp .ne ⟨.b, .w32⟩) sumT t13))
        (.const 4294967295) (.const 0))) = some (((va + vb) / 2 : ℕ) : ℤ) := by
    rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) ht11 hsel rfl, Option.some.injEq]
    simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
      show ¬((2147483648 : ℤ) ≤ (((va + vb) / 2 : ℕ) : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (0 : ℤ)) by decide]
    rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨hsum_ev, ht10, ht11, ht12, ht13, hmid⟩

/-! ### Binary-Search Loop Invariant by Induction -/

private theorem binsearch_inv {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz i) {idx k_trips : ℕ} {lo hi : ℕ → ℕ}
    (hlo0 : lo 0 = 0) (hhi0 : hi 0 = sz.B)
    (hlt : ∀ j < k_trips, lo j < hi j)
    (hstep : ∀ j < k_trips,
      let mid := (hi j + lo j) / 2
      ∀ v : ℤ, M₀.load (paramInt L 0 .w64 + ((mid + 1 : ℕ) : ℤ) * 4).toNat .w32 = some (.int v) →
        if (idx : ℤ) < toSigned .w32 v then
          hi (j + 1) = mid ∧ lo (j + 1) = lo j
        else
          hi (j + 1) = hi j ∧ lo (j + 1) = mid + 1) :
    ∀ j ≤ k_trips,
      lo j ≤ hi j ∧ hi j ≤ sz.B ∧
      (lo j = 0 ∨ ∃ hl : lo j < sz.B + 1, i.mCuTotalBlocks ⟨lo j, hl⟩ ≤ idx) ∧
      (hi j = sz.B ∨ ∃ hh : hi j + 1 < sz.B + 1, idx < i.mCuTotalBlocks ⟨hi j + 1, hh⟩) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [hlo0, hhi0]
    exact ⟨Nat.zero_le _, le_rfl, Or.inl rfl, Or.inl rfl⟩
  | succ j ih =>
    intro hj
    have hj_lt : j < k_trips := by omega
    obtain ⟨hlo_hi, hhi_B, hlo_inv, hhi_inv⟩ := ih (by omega)
    have hlt_j : lo j < hi j := hlt j hj_lt
    set mid := (hi j + lo j) / 2
    have hmid_lo : lo j ≤ mid := by dsimp [mid]; omega
    have hmid_hi : mid < hi j := by dsimp [mid]; omega
    have hmid1_lt : mid + 1 < sz.B + 1 := by omega
    obtain ⟨v, hv_load, hv0, hv31, hv_eq⟩ := F.hcu_load ⟨mid + 1, hmid1_lt⟩
    have hst := hstep j hj_lt v hv_load
    have hts : toSigned .w32 v = (i.mCuTotalBlocks ⟨mid + 1, hmid1_lt⟩ : ℤ) := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
      split_ifs <;> omega
    split_ifs at hst with hcmp
    · obtain ⟨hhi', hlo'⟩ := hst
      have hlt_cu : idx < i.mCuTotalBlocks ⟨mid + 1, hmid1_lt⟩ := Int.ofNat_lt.mp (hts ▸ hcmp)
      refine ⟨by omega, by omega, by rwa [hlo'], Or.inr ⟨by omega, ?_⟩⟩
      simpa [hhi'] using hlt_cu
    · obtain ⟨hhi', hlo'⟩ := hst
      have hle_cu : i.mCuTotalBlocks ⟨mid + 1, hmid1_lt⟩ ≤ idx := Int.ofNat_le.mp (not_lt.mp (hts ▸ hcmp))
      refine ⟨by omega, by omega, Or.inr ⟨by omega, ?_⟩, by rwa [hhi']⟩
      simpa [hlo'] using hle_cu

/-! ## 4. Proof of All Six Structural Obligations -/

private theorem cuts_hold_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (hSafe : SafeRun L M₀ sz rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAtRV L M₀ rv cl := by
  have F := extract_pre_facts hL hM hpre
  obtain ⟨hspecB, hcu_fit, hloop⟩ := hSafe
  intro cl hcl _
  dsimp only [summary] at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · -- CutLine 0 (site 15): loop invariant
    intro cid t hg hruns iter hit
    have hloop_at : summary.loopAt 15 = some loop15 := rfl
    rw [hloop_at] at hit
    have hbase := eval_t0_t1_t5_t6 (rv := rv) (env := threadEnv L cid t) F hg rfl rfl rfl rfl
      (by simp [threadEnv, launchEnv, F.hload_8, F.h8_eq])
      (by simp [threadEnv, launchEnv, F.hload_24, F.h24_eq])
    have ⟨hidx_lt_N, hB_ge1⟩ : cid.x * 128 + t < sz.N ∧ 1 ≤ sz.B := by
      have h1 := (holdsInRV_iff_evalIntRV hbase.2.2.2.1).mp hruns
      split_ifs at h1 with h
      · exact h
      · omega
    obtain ⟨k_trips, lo, hi, hk1, hk64, htrips, hlo0, hhi0, hlt, hterm, hcar, hstep⟩ :=
      hloop cid t hg hidx_lt_N hB_ge1
    obtain ⟨n_tr, hn_ev, hiter_lt_n⟩ := hit
    have ht15_ev : evalIntRV rv (threadEnv L cid t) M₀ t15 = some (k_trips : ℤ) :=
      evalIntRV_tripsOf hbase.2.2.2.2 (by simp [evalIntRV, evalRunVal, withRunVal, threadEnv]) htrips
    rw [ht15_ev, Option.some.injEq] at hn_ev; subst hn_ev
    have hiter_lt : iter < k_trips := by exact_mod_cast hiter_lt_n
    have hinv := binsearch_inv F hlo0 hhi0 hlt hstep iter (by omega)
    obtain ⟨hlo_hi, hhi_B, hlo_inv, hhi_inv⟩ := hinv
    have hB_b := F.hB_bound
    set env := LoopSummary.envAt (some loop15) (threadEnv L cid t) iter
    have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
      simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal, threadEnv]
    have hiter_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
      simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal]
    have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
      simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal, threadEnv]
    have hp0_e : evalIntRV rv env M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := by
      simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_0]
    set hiT : SymTerm := .app2 (.carried 15 3 16) (.var .tid) (.var (.iter 0))
    set loT : SymTerm := .app2 (.carried 15 3 17) (.var .tid) (.var (.iter 0))
    set t17T : SymTerm := .app3 .selp (.app2 (.zcmp .le) (.const 2147483648) loT)
      (.app2 (.zbin .sub .int) loT (.const 4294967296)) loT
    set t18T : SymTerm := .app3 .selp (.app2 (.zcmp .le) (.const 2147483648) hiT)
      (.app2 (.zbin .sub .int) hiT (.const 4294967296)) hiT
    set t19T : SymTerm := .app1 (.specElem "sz.B" .nat) (.const 0)
    set t20T : SymTerm := .app2 (.zbin .add .int) (.app2 (.zbin .mul .int) (.var (.sreg .ctaidX)) (.const 128)) (.var .tid)
    have ht7 : evalIntRV rv env M₀ hiT = some (hi iter : ℤ) :=
      evalIntRV_carried htid_e hiter_e (hcar iter hiter_lt).1
    have ht8 : evalIntRV rv env M₀ loT = some (lo iter : ℤ) :=
      evalIntRV_carried htid_e hiter_e (hcar iter hiter_lt).2
    refine ⟨(fun h => by cases h), fun h hh => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh
    have ht17 : evalIntRV rv env M₀ t17T = some (lo iter : ℤ) := by
      have hc := evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M₀ 2147483648) ht8
      simp only [Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ (lo iter : ℤ)) by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hc
      rw [evalIntRV_selp (va := 0) hc (fun h => by omega) (fun _ => ht8)]
      simp
    have ht18 : evalIntRV rv env M₀ t18T = some (hi iter : ℤ) := by
      have hc := evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M₀ 2147483648) ht7
      simp only [Cmp.eval, show ¬ ((2147483648 : ℤ) ≤ (hi iter : ℤ)) by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hc
      rw [evalIntRV_selp (va := 0) hc (fun h => by omega) (fun _ => ht7)]
      simp
    have ht19 : evalIntRV rv env M₀ t19T = some (sz.B : ℤ) :=
      evalIntRV_specElem rfl hspecB
    have ht20 : evalIntRV rv env M₀ t20T = some ((cid.x * 128 + t : ℕ) : ℤ) := by
      rw [evalIntRV_zbin_add (evalIntRV_zbin_mul hcx_e (evalIntRV_const _ _ _ 128)) htid_e, Option.some.injEq]
      push_cast; ring
    have hc1 : evalIntRV rv env M₀ (.app2 (.zcmp .le) (.const 0) t17T) = some 1 := by
      rw [evalIntRV_zcmp (evalIntRV_const _ _ _ 0) ht17]; simp [Cmp.eval]
    have hc2 : evalIntRV rv env M₀ (.app2 (.zcmp .le) t17T t18T) = some 1 := by
      rw [evalIntRV_zcmp ht17 ht18]; simp [Cmp.eval, hlo_hi]
    have hc3 : evalIntRV rv env M₀ (.app2 (.zcmp .le) t18T t19T) = some 1 := by
      rw [evalIntRV_zcmp ht18 ht19]; simp [Cmp.eval, hhi_B]
    set c4R : SymTerm := .app2 (.zcmp .le)
      (.app1 (.cvt true .w32 true .w64 .w64) (.app1 (.initCell .w32)
        (.app2 (.zbin .add .int) (.var (.param 0 .w64)) (.app2 (.zbin .mul .int) t17T (.const 4)))))
      t20T
    have hc4 : evalIntRV rv env M₀ (.app2 (.pbin .or) (.app2 (.zcmp .eq) t17T (.const 0)) c4R) = some 1 := by
      rcases hlo_inv with hlo_z | ⟨hlo_lt, hlo_le⟩
      · apply evalIntRV_pbin_or_left
        rw [evalIntRV_zcmp (c := .eq) ht17 (evalIntRV_const _ _ _ 0)]
        simp [Cmp.eval, hlo_z]
      · apply evalIntRV_pbin_or_right
        have haddr := evalIntRV_zbin_add hp0_e (evalIntRV_zbin_mul ht17 (evalIntRV_const _ _ _ 4))
        obtain ⟨z, hz_l, hz0, hz31, hz_eq⟩ := F.hcu_load ⟨lo iter, hlo_lt⟩
        have hic := evalIntRV_initCell haddr (by have := F.h0_0; omega) hz_l
        have hcv := evalIntRV_cvt_s32_64 (ds := true) hic hz0 hz31
        have hle : z ≤ ((cid.x * 128 + t : ℕ) : ℤ) := by rw [hz_eq]; exact Int.ofNat_le.mpr hlo_le
        rw [evalIntRV_zcmp (c := .le) hcv ht20]
        simp only [Cmp.eval, hle, decide_true, ↓reduceIte]
    set c5R : SymTerm := .app2 (.zcmp .lt) t20T
      (.app1 (.cvt true .w32 true .w64 .w64) (.app1 (.initCell .w32)
        (.app2 (.zbin .add .int) (.var (.param 0 .w64))
          (.app2 (.zbin .mul .int) (.app2 (.zbin .add .int) t18T (.const 1)) (.const 4)))))
    have hc5 : evalIntRV rv env M₀ (.app2 (.pbin .or) (.app2 (.zcmp .eq) t18T t19T) c5R) = some 1 := by
      rcases hhi_inv with hhi_z | ⟨hhi_lt, hhi_gt⟩
      · apply evalIntRV_pbin_or_left
        rw [evalIntRV_zcmp (c := .eq) ht18 ht19]
        simp [Cmp.eval, hhi_z]
      · apply evalIntRV_pbin_or_right
        have hadd1 := evalIntRV_zbin_add ht18 (evalIntRV_const _ _ _ 1)
        have haddr := evalIntRV_zbin_add hp0_e (evalIntRV_zbin_mul hadd1 (evalIntRV_const _ _ _ 4))
        obtain ⟨z, hz_l, hz0, hz31, hz_eq⟩ := F.hcu_load ⟨hi iter + 1, hhi_lt⟩
        have hic := evalIntRV_initCell haddr (by have := F.h0_0; omega) (by simpa [Nat.cast_add, Nat.cast_one] using hz_l)
        have hcv := evalIntRV_cvt_s32_64 (ds := true) hic hz0 hz31
        have hlt_z : ((cid.x * 128 + t : ℕ) : ℤ) < z := by rw [hz_eq]; exact Int.ofNat_lt.mpr hhi_gt
        rw [evalIntRV_zcmp (c := .lt) ht20 hcv]
        simp only [Cmp.eval, hlt_z, decide_true, ↓reduceIte]
    have ha12 := evalIntRV_pbin_and hc1 hc2
    have ha123 := evalIntRV_pbin_and ha12 hc3
    have ha1234 := evalIntRV_pbin_and ha123 hc4
    have ha12345 := evalIntRV_pbin_and ha1234 hc5
    exact (holdsInRV_iff_evalIntRV ha12345).mpr (by simp)
  · -- CutLine 1 (site 36): binary search result in [0, 2^32)
    intro cid t hg hruns iter hit
    have hloop_at : summary.loopAt 36 = none := rfl
    rw [hloop_at] at hit
    cases hit
    set env := threadEnv L cid t
    have hbase := eval_t0_t1_t5_t6 (rv := rv) (env := env) F hg rfl rfl rfl rfl
      (by simp [env, threadEnv, launchEnv, F.hload_8, F.h8_eq])
      (by simp [env, threadEnv, launchEnv, F.hload_24, F.h24_eq])
    have hidx_lt_N : cid.x * 128 + t < sz.N := by
      have h1 := (holdsInRV_iff_evalIntRV hbase.2.1).mp hruns
      split_ifs at h1 with h
      · exact h
      · omega
    refine ⟨fun _ raw hraw => ?_, fun h hh => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw
      subst hraw
      by_cases hB0 : sz.B < 1
      · have ht5_1 : evalIntRV rv env M₀ t5 = some 1 := by simpa [hB0] using hbase.2.2.1
        refine ⟨0, ?_, by decide, by decide⟩
        dsimp only [LoopSummary.envAt, hloop_at]
        change evalIntRV rv env M₀ _ = some 0
        rw [evalIntRV_selp (vb := 0) ht5_1 (fun _ => evalIntRV_const _ _ _ 0) (fun h => absurd rfl h)]
        simp
      · have hB_ge1 : 1 ≤ sz.B := by omega
        have ht5_0 : evalIntRV rv env M₀ t5 = some 0 := by simpa [hB0] using hbase.2.2.1
        obtain ⟨k_trips, lo, hi, hk1, hk64, htrips, hlo0, hhi0, hlt, hterm, hcar, hstep⟩ :=
          hloop cid t hg hidx_lt_N hB_ge1
        set j := k_trips - 1
        have hj_lt : j < k_trips := by omega
        have hinv := binsearch_inv F hlo0 hhi0 hlt hstep j (by omega)
        obtain ⟨hlo_hi, hhi_B, _, _⟩ := hinv
        have hlt_j : lo j < hi j := hlt j hj_lt
        have hB_b := F.hB_bound
        have hsum_lt : hi j + lo j < 2 ^ 31 := by omega
        set mid := (hi j + lo j) / 2
        have hmid1_lt : mid + 1 < sz.B + 1 := by omega
        have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
          simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv]
        have hp0_e : evalIntRV rv env M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := by
          simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_0]
        have ht15_ev : evalIntRV rv env M₀ t15 = some (k_trips : ℤ) :=
          evalIntRV_tripsOf hbase.2.2.2.2 htid_e htrips
        set t21T : SymTerm := .app2 (.ibin .sub ⟨.u, .w64⟩) t15 (.const 1)
        set t22T : SymTerm := .app2 (.carried 15 3 17) (.var .tid) t21T
        set hiJT : SymTerm := .app2 (.carried 15 3 16) (.var .tid) t21T
        set t23T : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) hiJT t22T
        set t24T : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) t23T (.app2 (.shr ⟨.u, .w32⟩) t23T (.const 31))
        set t25T : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩)
          (.app2 (.shr ⟨.s, .w32⟩) t24T (.const 1))
          (.app3 .selp (.app2 (.pbin .and) (.app2 (.setp .lt ⟨.s, .w32⟩) t23T (.const 0))
            (.app2 (.setp .ne ⟨.b, .w32⟩) t23T (.app2 (.ibin .and ⟨.b, .w32⟩) t24T (.const 4294967294))))
            (.const 4294967295) (.const 0))
        have ht21 : evalIntRV rv env M₀ t21T = some (j : ℤ) := by
          rw [evalIntRV_ibin (op := .sub) (t := ⟨.u, .w64⟩) ht15_ev (evalIntRV_const _ _ _ 1) rfl, Option.some.injEq]
          simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Int.reducePow]
          rw [show (k_trips : ℤ) - 1 = (j : ℤ) by omega, Int.emod_eq_of_lt (by omega) (by omega)]
        have hhi_ev : evalIntRV rv env M₀ hiJT = some (hi j : ℤ) :=
          evalIntRV_carried htid_e ht21 (hcar j hj_lt).1
        have hlo_ev : evalIntRV rv env M₀ t22T = some (lo j : ℤ) :=
          evalIntRV_carried htid_e ht21 (hcar j hj_lt).2
        have hmid_ev : evalIntRV rv env M₀ t25T = some (mid : ℤ) :=
          (eval_mid_nonneg hhi_ev hlo_ev hsum_lt).2.2.2.2.2
        set mulT : SymTerm := .app2 (.mulWide ⟨.s, .w32⟩) t25T (.const 4)
        set add1T : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 0 .w64)) mulT
        set add2T : SymTerm := .app2 (.ibin .add ⟨.b, .w64⟩) add1T (.const 4)
        have hmul : evalIntRV rv env M₀ mulT = some ((mid : ℤ) * 4) := by
          rw [evalIntRV_mulWide (by decide) hmid_ev (evalIntRV_const _ _ _ 4), Option.some.injEq]
          simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Width.dbl, Nat.reduceSub, Int.reducePow,
            show ¬((2147483648 : ℤ) ≤ (mid : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (4 : ℤ)) by decide]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        have hadd1 : evalIntRV rv env M₀ add1T = some (paramInt L 0 .w64 + (mid : ℤ) * 4) := by
          rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w64⟩) hp0_e hmul rfl, Option.some.injEq]
          have h0_0 := F.h0_0
          have hmid_small : toSigned .w64 ((mid : ℤ) * 4) = (mid : ℤ) * 4 := by
            unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow,
              show ¬((9223372036854775808 : ℤ) ≤ (mid : ℤ) * 4) by omega, ↓reduceIte]
          simp only [ITy.read, ↓reduceIte, hmid_small, Width.bits]
          rw [toSigned_w64_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
        have hadd2 : evalIntRV rv env M₀ add2T = some (paramInt L 0 .w64 + ((mid + 1 : ℕ) : ℤ) * 4) := by
          rw [evalIntRV_ibin (op := .add) (t := ⟨.b, .w64⟩) hadd1 (evalIntRV_const _ _ _ 4) rfl, Option.some.injEq]
          have h0_0 := F.h0_0
          simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Int.reducePow]
          rw [show paramInt L 0 .w64 + (mid : ℤ) * 4 + 4 = paramInt L 0 .w64 + ((mid + 1 : ℕ) : ℤ) * 4 by push_cast; ring]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        obtain ⟨z, hz_l, hz0, hz31, _⟩ := F.hcu_load ⟨mid + 1, hmid1_lt⟩
        have hic := evalIntRV_initCell hadd2 (by have := F.h0_0; omega) hz_l
        have hgt := evalIntRV_setp (c := .gt) (t := ⟨.s, .w32⟩) hic hbase.1
        have hmid1_ev : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t25T (.const 1)) = some ((mid + 1 : ℕ) : ℤ) := by
          rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w32⟩) hmid_ev (evalIntRV_const _ _ _ 1) rfl, Option.some.injEq]
          simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
            show ¬((2147483648 : ℤ) ≤ (mid : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (1 : ℤ)) by decide]
          rw [show (mid : ℤ) + 1 = ((mid + 1 : ℕ) : ℤ) by push_cast; ring]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        have hinner := evalIntRV_selp hgt (fun _ => hlo_ev) (fun _ => hmid1_ev)
        have houter := evalIntRV_selp (a := .const 0) (va := 0) ht5_0 (fun h => by omega) (fun _ => hinner)
        refine ⟨_, houter, ?_, ?_⟩ <;>
        · simp only [Width.bits, Int.reducePow]; split_ifs <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      subst hh; rfl

private theorem writes_land_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∀ w ∈ summary.writes, summary.WriteEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv w := by
  have F := extract_pre_facts hL hM hpre
  intro w hw cid t hg
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw
  refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
  cases hit
  set env := threadEnv L cid t
  have hbase := eval_t0_t1_t5_t6 (rv := rv) (env := env) F hg rfl rfl rfl rfl
    (by simp [env, threadEnv, launchEnv, F.hload_8, F.h8_eq])
    (by simp [env, threadEnv, launchEnv, F.hload_24, F.h24_eq])
  set idx := cid.x * 128 + t
  have hidx_lt_N : idx < sz.N := by
    have h1 := (holdsInRV_iff_evalIntRV hbase.2.1).mp hgd
    split_ifs at h1 with h
    · exact h
    · omega
  have hidx_31 : idx < 2 ^ 31 := idx_lt_2p31 F hg
  have hp16_e : evalIntRV rv env M₀ (.var (.param 16 .w64)) = some (paramInt L 16 .w64) := by
    simp [env, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_16]
  have hcvt : evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t0) = some (idx : ℤ) :=
    evalIntRV_cvt_s32_64 hbase.1 (by omega) (by exact_mod_cast hidx_31)
  have hmul : evalIntRV rv env M₀ (.app2 (.mulWide ⟨.s, .w32⟩) t0 (.const 4)) = some ((idx : ℤ) * 4) := by
    rw [evalIntRV_mulWide (by decide) hbase.1 (evalIntRV_const _ _ _ 4), Option.some.injEq]
    simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Width.dbl, Nat.reduceSub, Int.reducePow,
      show ¬((2147483648 : ℤ) ≤ (idx : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (4 : ℤ)) by decide]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have haddr : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 16 .w64))
      (.app2 (.mulWide ⟨.s, .w32⟩) t0 (.const 4))) =
      some ((paramInt L 16 .w64 + (idx : ℤ) * 4) % 2 ^ 64) := by
    rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w64⟩) hp16_e hmul rfl, Option.some.injEq]
    have hidx_small : toSigned .w64 ((idx : ℤ) * 4) = (idx : ℤ) * 4 := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((9223372036854775808 : ℤ) ≤ (idx : ℤ) * 4) by omega, ↓reduceIte]
    simp only [ITy.read, ↓reduceIte, hidx_small, Width.bits]
    exact toSigned_w64_add_emod _ _
  dsimp only [MemSpec.of, memSpec, CuBlocksToBatchKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [(idx : ℤ)], ?_, (paramInt L 16 .w64 + (idx : ℤ) * 4) % 2 ^ 64, haddr, by decide, by decide, Or.inl ?_⟩
  · change ViewElem.indicesAtRV { view := 0, indices := [.app1 (.cvt true .w32 false .w64 .w64) t0] } rv env M₀ = some [(idx : ℤ)]
    simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, Option.bind_eq_bind, hcvt, Option.bind_some,
      Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append]
  · intro k hk
    have hk0 : k = 0 := by dsimp only at hk; omega
    subst hk0
    simp only [bumpLast, add_zero]
    refine ⟨⟨⟨by omega, by exact_mod_cast hidx_lt_N⟩, trivial⟩, fun e he => ?_⟩
    rcases e with ⟨en, ⟨⟩⟩
    change [(en.val : ℤ)] = [(idx : ℤ)] at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    refine ⟨paramInt L 16 .w64 + (idx : ℤ) * 4, .int .w32 true, .w32, ?_, rfl, rfl, by simp, Or.inl trivial⟩
    change Spec.Lowering.eval binding params L M₀
      (Layout.Expr.var "mBlocksToBatchIdx" + (en.val : Layout.Expr) * (Layout.Expr.var "mBlocksToBatchIdx.stride").get (Layout.Expr.lit 0)) = _
    rw [he]
    exact eval_mBlocksToBatchIdx_addr F.hint_16 idx

private theorem read_events_land_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (hSafe : SafeRun L M₀ sz rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∀ r ∈ summary.reads, summary.ReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv r := by
  have F := extract_pre_facts hL hM hpre
  obtain ⟨_, _, hloop⟩ := hSafe
  intro r hr
  dsimp only [summary] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  intro cid t hg
  refine ⟨fun _ => rfl, fun iter hit hgd layout hlay => ?_⟩
  have hbase_th := eval_t0_t1_t5_t6 (rv := rv) (env := threadEnv L cid t) F hg rfl rfl rfl rfl
    (by simp [threadEnv, launchEnv, F.hload_8, F.h8_eq])
    (by simp [threadEnv, launchEnv, F.hload_24, F.h24_eq])
  set env := LoopSummary.envAt (some loop15) (threadEnv L cid t) iter
  have hbase := eval_t0_t1_t5_t6 (rv := rv) (env := env) F hg
    (by simp [env, LoopSummary.envAt, threadEnv])
    (by simp [env, LoopSummary.envAt, threadEnv])
    (by simp [env, LoopSummary.envAt, threadEnv])
    (by simp [env, LoopSummary.envAt, threadEnv])
    (by simp [env, LoopSummary.envAt, threadEnv, launchEnv, F.hload_8, F.h8_eq])
    (by simp [env, LoopSummary.envAt, threadEnv, launchEnv, F.hload_24, F.h24_eq])
  have ⟨hidx_lt_N, hB_ge1⟩ : cid.x * 128 + t < sz.N ∧ 1 ≤ sz.B := by
    have h1 := (holdsInRV_iff_evalIntRV hbase.2.2.2.1).mp hgd
    split_ifs at h1 with h
    · exact h
    · omega
  obtain ⟨k_trips, lo, hi, hk1, hk64, htrips, hlo0, hhi0, hlt, hterm, hcar, hstep⟩ :=
    hloop cid t hg hidx_lt_N hB_ge1
  obtain ⟨n_tr, hn_ev, hiter_lt_n⟩ := hit
  have ht15_ev : evalIntRV rv (threadEnv L cid t) M₀ t15 = some (k_trips : ℤ) :=
    evalIntRV_tripsOf hbase_th.2.2.2.2 (by simp [evalIntRV, evalRunVal, withRunVal, threadEnv]) htrips
  rw [ht15_ev, Option.some.injEq] at hn_ev; subst hn_ev
  have hiter_lt : iter < k_trips := by exact_mod_cast hiter_lt_n
  have hinv := binsearch_inv F hlo0 hhi0 hlt hstep iter (by omega)
  obtain ⟨hlo_hi, hhi_B, _, _⟩ := hinv
  have hlt_j : lo iter < hi iter := hlt iter hiter_lt
  have hB_b := F.hB_bound
  have hsum_lt : hi iter + lo iter < 2 ^ 31 := by omega
  set mid := (hi iter + lo iter) / 2
  have hmid1_lt : mid + 1 < sz.B + 1 := by omega
  have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal, threadEnv]
  have hiter_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
    simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal]
  have hp0_e : evalIntRV rv env M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := by
    simp [env, LoopSummary.envAt, evalIntRV, evalRunVal, withRunVal, threadEnv, F.hload_0]
  have ht7 : evalIntRV rv env M₀ (.app2 (.carried 15 3 16) (.var .tid) (.var (.iter 0))) = some (hi iter : ℤ) :=
    evalIntRV_carried htid_e hiter_e (hcar iter hiter_lt).1
  have ht8 : evalIntRV rv env M₀ (.app2 (.carried 15 3 17) (.var .tid) (.var (.iter 0))) = some (lo iter : ℤ) :=
    evalIntRV_carried htid_e hiter_e (hcar iter hiter_lt).2
  have ⟨ht9, _, ht11, ht12, ht13, hmid_ev⟩ := eval_mid_nonneg ht7 ht8 hsum_lt
  set t9_term : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.carried 15 3 16) (.var .tid) (.var (.iter 0)))
    (.app2 (.carried 15 3 17) (.var .tid) (.var (.iter 0)))
  set t10_term : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) t9_term (.app2 (.shr ⟨.u, .w32⟩) t9_term (.const 31))
  set t11_term : SymTerm := .app2 (.shr ⟨.s, .w32⟩) t10_term (.const 1)
  set t12_term : SymTerm := .app2 (.setp .lt ⟨.s, .w32⟩) t9_term (.const 0)
  set t13_term : SymTerm := .app2 (.ibin .and ⟨.b, .w32⟩) t10_term (.const 4294967294)
  set t16_term : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) t11_term
  have ht16 : evalIntRV rv env M₀ t16_term = some (mid : ℤ) :=
    evalIntRV_cvt_s32_64 ht11 (by omega) (by omega)
  have hidx_elem : evalIntRV rv env M₀ (.app3 .selp (.app2 (.setp .eq ⟨.b, .w32⟩) t9_term t13_term)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) t16_term)
      (.app2 (.ibin .add ⟨.s, .w64⟩) t16_term (.app3 .selp t12_term (.const 0) (.const 1)))) =
      some ((mid + 1 : ℕ) : ℤ) := by
    have heq_ev := evalIntRV_setp (c := .eq) (t := ⟨.b, .w32⟩) ht9 ht13
    have hbr1 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) t16_term) = some ((mid + 1 : ℕ) : ℤ) := by
      rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w64⟩) (evalIntRV_const _ _ _ 1) ht16 rfl, Option.some.injEq]
      simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((9223372036854775808 : ℤ) ≤ (1 : ℤ)) by decide, show ¬((9223372036854775808 : ℤ) ≤ (mid : ℤ)) by omega]
      rw [show (1 : ℤ) + (mid : ℤ) = ((mid + 1 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hsel01 : evalIntRV rv env M₀ (.app3 .selp t12_term (.const 0) (.const 1)) = some 1 := by
      rw [evalIntRV_selp (a := .const 0) (va := 0) ht12 (fun h => by omega) (fun _ => evalIntRV_const _ _ _ 1)]; simp
    have hbr2 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t16_term (.app3 .selp t12_term (.const 0) (.const 1))) =
        some ((mid + 1 : ℕ) : ℤ) := by
      rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w64⟩) ht16 hsel01 rfl, Option.some.injEq]
      simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((9223372036854775808 : ℤ) ≤ (mid : ℤ)) by omega, show ¬((9223372036854775808 : ℤ) ≤ (1 : ℤ)) by decide]
      rw [show (mid : ℤ) + 1 = ((mid + 1 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [evalIntRV_selp heq_ev (fun _ => hbr1) (fun _ => hbr2)]
    simp
  set midT : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) t11_term
    (.app3 .selp (.app2 (.pbin .and) t12_term (.app2 (.setp .ne ⟨.b, .w32⟩) t9_term t13_term))
      (.const 4294967295) (.const 0))
  set mulR : SymTerm := .app2 (.mulWide ⟨.s, .w32⟩) midT (.const 4)
  set add1R : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 0 .w64)) mulR
  set add2R : SymTerm := .app2 (.ibin .add ⟨.b, .w64⟩) add1R (.const 4)
  have hmid_ev' : evalIntRV rv env M₀ midT = some (mid : ℤ) := hmid_ev
  have hmul : evalIntRV rv env M₀ mulR = some ((mid : ℤ) * 4) := by
    rw [evalIntRV_mulWide (by decide) hmid_ev' (evalIntRV_const _ _ _ 4), Option.some.injEq]
    simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Width.dbl, Nat.reduceSub, Int.reducePow,
      show ¬((2147483648 : ℤ) ≤ (mid : ℤ)) by omega, show ¬((2147483648 : ℤ) ≤ (4 : ℤ)) by decide]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hadd1 : evalIntRV rv env M₀ add1R = some ((paramInt L 0 .w64 + (mid : ℤ) * 4) % 2 ^ 64) := by
    rw [evalIntRV_ibin (op := .add) (t := ⟨.s, .w64⟩) hp0_e hmul rfl, Option.some.injEq]
    have hmid_small : toSigned .w64 ((mid : ℤ) * 4) = (mid : ℤ) * 4 := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow,
        show ¬((9223372036854775808 : ℤ) ≤ (mid : ℤ) * 4) by omega, ↓reduceIte]
    simp only [ITy.read, ↓reduceIte, hmid_small, Width.bits]
    exact toSigned_w64_add_emod _ _
  have haddr : evalIntRV rv env M₀ add2R = some ((paramInt L 0 .w64 + ((mid + 1 : ℕ) : ℤ) * 4) % 2 ^ 64) := by
    rw [evalIntRV_ibin (op := .add) (t := ⟨.b, .w64⟩) hadd1 (evalIntRV_const _ _ _ 4) rfl, Option.some.injEq]
    simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Int.reducePow]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
  dsimp only [MemSpec.of, memSpec, CuBlocksToBatchKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [((mid + 1 : ℕ) : ℤ)], ?_,
    (paramInt L 0 .w64 + ((mid + 1 : ℕ) : ℤ) * 4) % 2 ^ 64, haddr, by decide, ?_⟩
  · simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, Option.bind_eq_bind, hidx_elem, Option.bind_some,
      Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [bumpLast, add_zero]
    refine ⟨Or.inr ⟨⟨by omega, by exact_mod_cast hmid1_lt⟩, trivial⟩, fun e he => ?_⟩
    rcases e with ⟨eb, ⟨⟩⟩
    change [(eb.val : ℤ)] = [((mid + 1 : ℕ) : ℤ)] at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    refine ⟨paramInt L 0 .w64 + ((mid + 1 : ℕ) : ℤ) * 4, .int .w32 true, .w32, ?_, rfl, rfl, by simp, Or.inl trivial⟩
    change Spec.Lowering.eval binding params L M₀
      (Layout.Expr.var "mCuTotalBlocks" + (eb.val : Layout.Expr) * (Layout.Expr.var "mCuTotalBlocks.stride").get (Layout.Expr.lit 0)) = _
    rw [he]
    exact eval_mCuTotalBlocks_addr F.hint_0 (mid + 1)

private theorem write_noPadding_under :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (rv : RunVal 𝕜),
      SafeRun L M₀ sz rv → summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter →
      HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s i rv _ hL hM _ hpre _ layout hlay o ho cid t iter hg hit hgd idx hidx
  have F := extract_pre_facts hL hM hpre
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
  cases hit
  have hbase := eval_t0_t1_t5_t6 (rv := rv) (env := threadEnv L cid t) F hg rfl rfl rfl rfl
    (by simp [threadEnv, launchEnv, F.hload_8, F.h8_eq])
    (by simp [threadEnv, launchEnv, F.hload_24, F.h24_eq])
  have hidx_lt_N : cid.x * 128 + t < sz.N := by
    have h1 := (holdsInRV_iff_evalIntRV hbase.2.1).mp hgd
    split_ifs at h1 with h
    · exact h
    · omega
  have hidx_31 : cid.x * 128 + t < 2 ^ 31 := idx_lt_2p31 F hg
  have hcvt : evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 false .w64 .w64) t0) =
      some ((cid.x * 128 + t : ℕ) : ℤ) :=
    evalIntRV_cvt_s32_64 hbase.1 (by omega) (by exact_mod_cast hidx_31)
  change ViewElem.indicesAtRV { view := 0, indices := [.app1 (.cvt true .w32 false .w64 .w64) t0] }
    rv (threadEnv L cid t) M₀ = some idx at hidx
  simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, Option.bind_eq_bind, hcvt, Option.bind_some,
    Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append, Option.some.injEq] at hidx
  subst hidx
  dsimp only [MemSpec.of, memSpec, CuBlocksToBatchKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection ho with ho_eq; subst ho_eq
  refine ⟨0, by decide, ?_⟩
  simp only [bumpLast, add_zero, TensorLayout.withBuffer, TensorLayout.of, Spec.Shape.InShape]
  exact ⟨⟨by omega, by exact_mod_cast hidx_lt_N⟩, trivial⟩

private theorem elements_written_under :
    ∀ k : Nat, summary.isAtomicAccumView k = false →
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (rv : RunVal 𝕜),
      SafeRun L M₀ sz rv → summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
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
  intro k _ L M₀ sz s i rv _ hL hM _ hpre _ layout hlay view hview idx
  have F := extract_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, CuBlocksToBatchKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  cases k with
  | succ k' =>
    have hlen : k' + 1 < 1 := (List.getElem?_eq_some_iff.mp hview).1
    omega
  | zero =>
    injection hview with hv_eq; subst hv_eq
    rcases idx with ⟨en, ⟨⟩⟩
    set n := en.val
    have hn_lt : n < sz.N := en.isLt
    have hn_31 : n < 2 ^ 31 := lt_trans hn_lt F.hN_lt
    set cid : Dim3 := ⟨n / 128, 0, 0⟩
    set t : ℕ := n % 128
    have hg : InGrid L summary.ntid cid t := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [F.hgx]; dsimp [cid]; omega
      · rw [F.hgy]; dsimp [cid]; omega
      · rw [F.hgz]; dsimp [cid]; omega
      · dsimp [t, summary]; omega
    have hidx_eq : cid.x * 128 + t = n := by dsimp [cid, t]; omega
    dsimp only [summary]
    refine ⟨_, List.Mem.head _, rfl, cid, t, 0, ?_, hg, rfl, ?_, by simp [runPos], ?_⟩
    · -- writerAtRV
      set wenv := atIndices (launchEnv L) [(n : ℤ)]
      have ho0 : evalIntRV rv wenv M₀ (.var (.outIndex 0)) = some (n : ℤ) := by
        simp [wenv, evalIntRV, evalRunVal, withRunVal, atIndices]
      set t2_w : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 4)
      set t3_w : SymTerm := .app2 (.ibin .rem ⟨.u, .w64⟩) t2_w (.const 512)
      have ht2 : evalIntRV rv wenv M₀ t2_w = some ((n * 4 : ℕ) : ℤ) := by
        rw [evalIntRV_ibin (op := .mulLo) (t := ⟨.s, .w64⟩) ho0 (evalIntRV_const _ _ _ 4) rfl, Option.some.injEq]
        simp only [ITy.read, ↓reduceIte, toSigned, Width.bits, Nat.reduceSub, Int.reducePow,
          show ¬((9223372036854775808 : ℤ) ≤ (n : ℤ)) by omega, show ¬((9223372036854775808 : ℤ) ≤ (4 : ℤ)) by decide]
        rw [show (n : ℤ) * 4 = ((n * 4 : ℕ) : ℤ) by push_cast; ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hctaX : evalIntRV rv wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t2_w (.const 512)) =
          some ((n / 128 : ℕ) : ℤ) := by
        rw [evalIntRV_ibin (op := .div) (t := ⟨.u, .w64⟩) (r := ((n * 4 : ℕ) : ℤ).tdiv 512)
          ht2 (evalIntRV_const _ _ _ 512) (by simp [IBin.eval, ITy.read]), Option.some.injEq]
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Width.bits, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      have ht3 : evalIntRV rv wenv M₀ t3_w = some (((n % 128) * 4 : ℕ) : ℤ) := by
        rw [evalIntRV_ibin (op := .rem) (t := ⟨.u, .w64⟩) (r := ((n * 4 : ℕ) : ℤ).tmod 512)
          ht2 (evalIntRV_const _ _ _ 512) (by simp [IBin.eval, ITy.read]), Option.some.injEq]
        rw [Int.tmod_eq_emod_of_nonneg (by omega), Width.bits, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      have hth : evalIntRV rv wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t3_w (.const 4)) =
          some ((n % 128 : ℕ) : ℤ) := by
        rw [evalIntRV_ibin (op := .div) (t := ⟨.u, .w64⟩) (r := (((n % 128) * 4 : ℕ) : ℤ).tdiv 4)
          ht3 (evalIntRV_const _ _ _ 4) (by simp [IBin.eval, ITy.read]), Option.some.injEq]
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Width.bits, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      change WriteEventSummary.writerAtRV _ L M₀ rv [(n : ℤ)] = some (cid, t, 0)
      dsimp only [WriteEventSummary.writerAtRV, List.lookup]
      dsimp only [wenv] at hctaX hth
      simp only [show (Var.sreg SReg.ctaidX == Var.sreg SReg.ctaidX) = true from rfl,
        show (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidX) = false from rfl,
        show (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidX) = false from rfl,
        Option.bind_eq_bind, hctaX, hth, Option.map_some, Option.bind_some, Option.pure_def,
        Int.toNat_natCast]
      rfl
    · -- guard
      have hbase := eval_t0_t1_t5_t6 (rv := rv) (env := threadEnv L cid t) F hg rfl rfl rfl rfl
        (by simp [threadEnv, F.hload_8, F.h8_eq]) (by simp [threadEnv, F.hload_24, F.h24_eq])
      exact (holdsInRV_iff_evalIntRV hbase.2.1).mpr (by rw [hidx_eq]; simp [hn_lt])
    · -- indicesAtRV
      have hbase := eval_t0_t1_t5_t6 (rv := rv) (env := threadEnv L cid t) F hg rfl rfl rfl rfl
        (by simp [threadEnv, F.hload_8, F.h8_eq]) (by simp [threadEnv, F.hload_24, F.h24_eq])
      have hcvt : evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 false .w64 .w64) t0) = some (n : ℤ) :=
        evalIntRV_cvt_s32_64 (hidx_eq ▸ hbase.1) (by omega) (by exact_mod_cast hn_31)
      change (ViewElem.indicesAtRV { view := 0, indices := [.app1 (.cvt true .w32 false .w64 .w64) t0] }
        rv (threadEnv L cid t) M₀).map (bumpLast · (runPos [(n : ℤ)] 1)) = some [(n : ℤ)]
      simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, Option.bind_eq_bind, hcvt, Option.bind_some,
        Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append, Option.map_some, runPos, bumpLast]
      simp

theorem all_structural :
    summary.RunValAllStructuralUnder (memSpec (𝕜 := 𝕜)) (SafeRun (𝕜 := 𝕜)) where
  view_forms := view_forms
  output_places := summary.outputPlacesRV_of_noPadding (memSpec (𝕜 := 𝕜)) write_noPadding_under
  cuts_hold := fun L M₀ sz s i rv hSafe hL hM _ hpre _ =>
    cuts_hold_under hSafe hL hM hpre
  writes_land := fun L M₀ sz s i rv _ hL hM _ hpre _ =>
    writes_land_under hL hM hpre
  read_events_land := fun L M₀ sz s i rv hSafe hL hM _ hpre _ =>
    read_events_land_under hSafe hL hM hpre
  one_writer := summary.oneWriterRV_of_aligned_noPadding (memSpec (𝕜 := 𝕜))
    (fun _ => ⟨_, rfl⟩) write_noPadding_under (by
      intro w₁ hw₁ w₂ hw₂ _
      dsimp only [summary] at hw₁ hw₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
      subst hw₁; subst hw₂
      refine ⟨rfl, rfl, fun L M₀ sz s i rv _ hL hM _ hpre _ cid t iter idx hg hit hgd hidx => ?_⟩
      cases hit
      change ViewElem.indicesAtRV { view := 0, indices := [.app1 (.cvt true .w32 false .w64 .w64) t0] }
        rv (threadEnv L cid t) M₀ = some idx at hidx
      simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, Option.bind_eq_bind] at hidx
      cases hev : evalIntRV rv (threadEnv L cid t) M₀ (.app1 (.cvt true .w32 false .w64 .w64) t0) with
      | none => rw [hev] at hidx; cases hidx
      | some z =>
        rw [hev] at hidx
        simp only [Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
          List.nil_append, Option.some.injEq] at hidx
        subst hidx
        exact ⟨by simp, one_dvd _⟩)
  elements_written := elements_written_under

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms all_structural

end FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_c7f79fcb39.Structural
