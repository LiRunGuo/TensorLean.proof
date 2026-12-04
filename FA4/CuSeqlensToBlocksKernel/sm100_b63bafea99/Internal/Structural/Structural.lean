import FA4.CuSeqlensToBlocksKernel.sm100_b63bafea99.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for FA-4 `CuSeqlensToBlocksKernel`
(sm100, `sm100_b63bafea99`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuSeqlensToBlocksKernel_object_at__tensorptri32gmemo1_None_tensorptri32_gmem_o_1_None_None_None_cutlasscutecorestruct_object_at__0
open CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel
  (CuSeqlensToBlocksKernel_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_b63bafea99.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)
private def t1 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.const 2))
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 10)) (SymTerm.var (Var.tid))
private def t3 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.const 4294967295)) (t2)))
private def t4 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 4)
private def t5 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.const 1022)) (SymTerm.const 10))
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t5) (SymTerm.const 1)
private def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.const 1)
private def t8 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t5)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t6))) (SymTerm.const 4294967295))
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-4)) (t0)
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t9) (SymTerm.const 4096)
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t10) (SymTerm.const 4)
private def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (t4)

private def loop0 : LoopSummary :=
  { depth := 0, trips := t7, tripsHold := t8, site := 30, entry := t1 }

private theorem summary_eq : summary =
  { ntid := 1024
    params := [(8, Width.w32), (16, Width.w64), (0, Width.w64)]
    writes := [
  { site := 12
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0))
    addr := SymTerm.var (Var.param 0 (Width.w64))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t0) (SymTerm.const 0), SymTerm.const 1] },
  { site := 165
    guard := t3
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (t4)) (SymTerm.const 4)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t2))] }
    loop := some loop0
    atomic := false
    writerCta := []
    writerThread := t11
    writerInst := [(Var.iter 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t9) (SymTerm.const 4096))]
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t11) (SymTerm.const 1024), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t10) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t11) (SymTerm.const 4))] }
  ]
    reads := [
  { site := 37
    guard := t3
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t12) (SymTerm.const 4)
    bytes := 4
    loop := some loop0
    lift := .memory
    cells := [] },
  { site := 38
    guard := t3
    addr := t12
    bytes := 4
    loop := some loop0
    lift := .memory
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] } := rfl

private theorem summary_ntid : summary.ntid = 1024 := by rw [summary_eq]

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 2. `LaunchFits`, `ViewForms`, `CutsHold`, & `PreFacts` -/

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  let p1 : Param := params[1]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  have hp1 : p1 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.tail _ (List.Mem.head _)
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨"mCuBlocks.shape[0]", _, 8, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mCuSeqlens", _, 0, .pointer (.int .w32 true), p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"mCuBlocks", _, 0, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, CuSeqlensToBlocksKernel_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl
  cases hcl

theorem read_events_land : summary.ReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ r hr
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> trivial

private structure PreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hbase0  : 0 ≤ paramInt L 0 .w64
  hbase64 : paramInt L 0 .w64 < 2 ^ 64
  hload_0 : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hint_0  : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  hload_8 : MemRead.load L.param 8 .w32 = some (.int ((sz.B + 1 : ℕ) : ℤ))
  hB_lt   : sz.B + 1 < 2 ^ 31
  hgx     : L.nctaid.x = 1
  hgy     : L.nctaid.y = 1
  hgz     : L.nctaid.z = 1

private theorem h_mCuBlocks_shape_str :
    ((Layout.Expr.var "mCuBlocks.shape").get (Layout.Expr.lit 0)).toString = "mCuBlocks.shape[0]" := rfl

private theorem h_mCuBlocks_shape_val :
    binding "mCuBlocks.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuSeqlensToBlocksKernel_object_at__tensorptri32gmemo1_None_tensorptri32_gmem_o_1_None_None_None_cutlasscutecorestruct_object_at__0_param_0" 8 (.int .w32 true)) := rfl

private theorem h_mCuBlocks_stride_str :
    ((Layout.Expr.var "mCuBlocks.stride").get (Layout.Expr.lit 0)).toString = "mCuBlocks.stride[0]" := rfl

private theorem h_mCuBlocks_stride_val :
    binding "mCuBlocks.stride[0]" = some (.compileTime 1) := rfl

private theorem h_mCuSplitsBlocks_stride_str :
    ((Layout.Expr.var "mCuSplitsBlocks.stride").get (Layout.Expr.lit 0)).toString = "mCuSplitsBlocks.stride[0]" := rfl

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L sz := by
  have h8 := hL.intParam_facts (off := 8) (w := .w32) (by rw [summary_eq]; decide) (by rw [summary_eq]; decide)
  have h0 := hL.intParam_facts (off := 0) (w := .w64) (by rw [summary_eq]; decide) (by rw [summary_eq]; decide)
  obtain ⟨hload8, hint8, hp8_0, hp8_lt⟩ := h8
  obtain ⟨hload0, hint0, hp0_0, hp0_lt⟩ := h0
  simp only [Width.bits] at hp8_lt hp0_lt
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, CuSeqlensToBlocksKernel_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hB_in, _, _, hG_in⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h_mCuBlocks_shape_str, h_mCuBlocks_shape_val, hint8] at hB_in hG_in
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at hB_in
  have hp8_eq : paramInt L 8 .w32 = ((sz.B + 1 : ℕ) : ℤ) := by
    split_ifs at hB_in with hlt <;> omega
  have hB_lt : sz.B + 1 < 2 ^ 31 := by
    split_ifs at hB_in with hlt <;> omega
  rw [hp8_eq] at hload8
  exact ⟨hp0_0, hp0_lt, hload0, hint0, hload8, hB_lt, by omega, by omega, by omega⟩

/-! ## 3. Loop Trip Count & Guard Evaluation -/

private theorem eval_t1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L sz)
    (env : Var → Option (Val 𝕜))
    (hp8 : env (.param 8 .w32) = some (.int ((sz.B + 1 : ℕ) : ℤ))) :
    evalInt env M₀ t1 = some (if 1 ≤ sz.B then 1 else 0) := by
  have he8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.B + 1 : ℕ) : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hp8]
  have hlt := evalInt_setp_lt_s32 he8 (evalInt_const env M₀ 2)
  have hnot := evalInt_pnot hlt
  have hB := F.hB_lt
  rw [t1, hnot, toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
      toSigned_eq_self (by decide) (by simp [Width.bits])]
  congr 1; split_ifs <;> omega

private theorem eval_loop0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat} (F : PreFacts L sz) :
    let env := cutThreadEnv cuts L cid t
    evalInt env M₀ t1 = some (if 1 ≤ sz.B then 1 else 0) ∧
    (1 ≤ sz.B →
      evalInt env M₀ t5 = some (((sz.B + 1023) / 1024 : ℕ) : ℤ) ∧
      evalInt env M₀ t7 = some (((sz.B + 1023) / 1024 : ℕ) : ℤ) ∧
      HoldsIn env M₀ t8) := by
  intro env
  have hp8 : env (.param 8 .w32) = some (.int ((sz.B + 1 : ℕ) : ℤ)) := by
    simp [env, cutThreadEnv, withCutVal, threadEnv, F.hload_8]
  have ht1 := eval_t1 (M₀ := M₀) F env hp8
  refine ⟨ht1, fun hB1 => ?_⟩
  have hB := F.hB_lt
  have he8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.B + 1 : ℕ) : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hp8]
  have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 1022)) =
      some ((sz.B + 1023 : ℕ) : ℤ) := by
    rw [evalInt_add32 he8 (evalInt_const env M₀ 1022)]; congr 1; omega
  have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 1022)) (.const 10)) =
      some (((sz.B + 1023) / 1024 : ℕ) : ℤ) := by
    exact (evalInt_shr32_u (k := 10) (by decide) hadd).trans (by congr 1; omega)
  have ht5 : evalInt env M₀ t5 = some (((sz.B + 1023) / 1024 : ℕ) : ℤ) := by
    rw [t5, evalInt_cvt_u32_u64 hshr (by omega) (by omega)]
  have hq_pos : 1 ≤ (sz.B + 1023) / 1024 := by omega
  have hq_lt : (sz.B + 1023) / 1024 ≤ 2 ^ 21 := by omega
  have ht6 : evalInt env M₀ t6 = some ((((sz.B + 1023) / 1024 - 1 : ℕ) : ℤ)) := by
    rw [t6, evalInt_sub64 ht5 (evalInt_const env M₀ 1)]; congr 1; omega
  have ht7 : evalInt env M₀ t7 = some (((sz.B + 1023) / 1024 : ℕ) : ℤ) := by
    rw [t7, evalInt_add64 ht6 (evalInt_const env M₀ 1)]; congr 1; omega
  have h1le : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) t5) = some 1 := by
    rw [evalInt_setp_s (evalInt_const env M₀ 1) ht5,
        toSigned_eq_self (by decide) (by simp [Width.bits]),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega)]
    simp only [Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega
  have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t6 (.const 1)) = some 0 := by
    rw [evalInt_rem_s64 ht6 (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  have hreq : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t6 (.const 1)) (.const 0)) = some 1 := by
    rw [evalInt_setp_s hrem (evalInt_const env M₀ 0),
        toSigned_eq_self (by decide) (by simp [Width.bits])]
    rfl
  have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t6) =
      some ((((sz.B + 1023) / 1024 - 1 : ℕ) : ℤ)) := by
    rw [evalInt_mulLo64 (evalInt_const env M₀ 1) ht6]; congr 1; omega
  have hadd1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t6)) =
      some (((sz.B + 1023) / 1024 : ℕ) : ℤ) := by
    rw [evalInt_add64 (evalInt_const env M₀ 1) hmul]; congr 1; omega
  have hle_max : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t6))
      (.const 4294967295)) = some 1 := by
    rw [evalInt_setp_s hadd1 (evalInt_const env M₀ 4294967295),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (by decide) (by simp [Width.bits])]
    simp only [Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega
  have ht8 : HoldsIn env M₀ t8 := by
    rw [t8, holdsIn_pbin_and_iff (evalInt_pbin_and h1le hreq) hle_max]
    exact ⟨rfl, rfl⟩
  exact ⟨ht5, ht7, ht8⟩

private theorem eval_t2_t3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t iter : Nat} (F : PreFacts L sz)
    (ht : t < 1024) (hiter : iter < 2 ^ 21) :
    let env := cutIterEnv cuts L cid t (some loop0) iter
    evalInt env M₀ t2 = some ((iter * 1024 + t : ℕ) : ℤ) ∧
    evalInt env M₀ t3 = some (if 1 ≤ sz.B ∧ iter * 1024 + t < sz.B then 1 else 0) ∧
    evalInt env M₀ t4 = some (((iter * 1024 + t) * 4 : ℕ) : ℤ) := by
  intro env
  have hB := F.hB_lt
  have hiter_e : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, loop0, evalInt, SymTerm.evalVal]
  have htid_e : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [env, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
  have hp8 : env (.param 8 .w32) = some (.int ((sz.B + 1 : ℕ) : ℤ)) := by
    simp [env, cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, F.hload_8]
  have hmul1 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 1)) = some (iter : ℤ) := by
    rw [evalInt_mulLo32 hiter_e (evalInt_const env M₀ 1)]; congr 1; omega
  have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 1)) (.const 10)) =
      some ((iter * 1024 : ℕ) : ℤ) := by
    exact (evalInt_shl32 (k := 10) (by decide) hmul1).trans (by congr 1; omega)
  have ht2 : evalInt env M₀ t2 = some ((iter * 1024 + t : ℕ) : ℤ) := by
    rw [t2, evalInt_or32_b hshl htid_e (by omega) (by omega) (by omega) (by omega)]
    congr 1
    have hor := or_eq_add_of_dvd (a := iter * 1024) (b := t) 10 ⟨iter, by omega⟩ ht
    exact_mod_cast hor
  have ht1 := eval_t1 (M₀ := M₀) F env hp8
  have he8 : evalInt env M₀ (.var (.param 8 .w32)) = some ((sz.B + 1 : ℕ) : ℤ) := by
    simp [evalInt, SymTerm.evalVal, hp8]
  have hBsub : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 4294967295)) =
      some (sz.B : ℤ) := by
    rw [evalInt_add32 he8 (evalInt_const env M₀ 4294967295), Option.some.injEq]
    have hmod : ((sz.B + 1 : ℕ) : ℤ) + 4294967295 = (sz.B : ℤ) + 2 ^ 32 := by omega
    rw [hmod, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hle := evalInt_setp_s (c := .le) (w := .w32) hBsub ht2
  have hnot := evalInt_pnot hle
  have ht3 : evalInt env M₀ t3 = some (if 1 ≤ sz.B ∧ iter * 1024 + t < sz.B then 1 else 0) := by
    rw [t3, evalInt_pbin_and ht1 hnot,
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    split_ifs <;> omega
  have ht4 : evalInt env M₀ t4 = some (((iter * 1024 + t) * 4 : ℕ) : ℤ) := by
    rw [t4, evalInt_mulWide_s32 ht2 (evalInt_const env M₀ 4),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (by decide) (by simp [Width.bits]), Option.some.injEq]
    have h1 : (((iter * 1024 + t : ℕ) : ℤ) * 4) = (((iter * 1024 + t) * 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨ht2, ht3, ht4⟩

/-! ## 4. `WritesLand`, `OutputPlaces`, `OneWriter`, `PresentElementsWritten`, & `PresentAllStructural` -/

private theorem no_padding :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
      (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s i cuts hL _ _ hpre _ layout hlay o ho cid t iter hg hit hgd idx hidx
  have F := extract_pre_facts hL hpre
  rw [summary_ntid] at hg
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  dsimp only [MemSpec.of, memSpec, CuSeqlensToBlocksKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rcases hw with rfl | rfl
  · injection ho with ho_eq; subst ho_eq
    simp only [ViewElem.indicesAt, evalInt_const, List.mapM_cons, List.mapM_nil,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
    subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, trivial⟩
  · injection ho with ho_eq; subst ho_eq
    obtain ⟨_, hloop⟩ := eval_loop0 F (M₀ := M₀) (cuts := cuts) (cid := cid) (t := t)
    have hB1 : 1 ≤ sz.B := by
      by_contra h0
      have hB0 : sz.B = 0 := by omega
      have h1lt : iter < 2 ^ 21 := by
        obtain ⟨n, hn, hlt⟩ := hit
        have hB := F.hB_lt
        have hp8 : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int 1) := by
          simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8, hB0]
        have he8 : evalInt (cutThreadEnv cuts L cid t) M₀ (.var (.param 8 .w32)) = some 1 := by
          simp [evalInt, SymTerm.evalVal, hp8]
        have hadd : evalInt (cutThreadEnv cuts L cid t) M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 1022)) = some 1023 := by
          rw [evalInt_add32 he8 (evalInt_const _ _ 1022)]; rfl
        have hshr : evalInt (cutThreadEnv cuts L cid t) M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 1022)) (.const 10)) = some 0 := by
          exact (evalInt_shr32_u (k := 10) (by decide) hadd).trans rfl
        have ht5 : evalInt (cutThreadEnv cuts L cid t) M₀ t5 = some 0 := by
          rw [t5, evalInt_cvt_u32_u64 hshr (by decide) (by decide)]
        have ht6 : evalInt (cutThreadEnv cuts L cid t) M₀ t6 = some (2 ^ 64 - 1) := by
          rw [t6, evalInt_sub64 ht5 (evalInt_const _ _ 1)]; decide
        have ht7 : evalInt (cutThreadEnv cuts L cid t) M₀ t7 = some 0 := by
          rw [t7, evalInt_add64 ht6 (evalInt_const _ _ 1)]; decide
        dsimp only [loop0] at hn
        rw [ht7, Option.some.injEq] at hn; omega
      obtain ⟨_, ht3, _⟩ := eval_t2_t3 F (M₀ := M₀) (cuts := cuts) (cid := cid) hg.2.2.2 h1lt
      rw [holdsIn_iff_evalInt ht3] at hgd; split_ifs at hgd <;> omega
    obtain ⟨_, ht7, _⟩ := hloop hB1
    obtain ⟨n, hn, hiter_lt⟩ := hit
    dsimp only [loop0] at hn
    rw [ht7, Option.some.injEq] at hn; subst hn
    have hB := F.hB_lt
    have hiter_bound : iter < 2 ^ 21 := by omega
    obtain ⟨ht2, ht3, _⟩ := eval_t2_t3 F (M₀ := M₀) (cuts := cuts) (cid := cid) hg.2.2.2 hiter_bound
    rw [holdsIn_iff_evalInt ht3] at hgd
    have hlt_B : iter * 1024 + t < sz.B := by split_ifs at hgd <;> omega
    have hcvt := evalInt_cvt_s32_s64_of_lt ht2 (by omega) (by omega)
    have hidx_e : evalInt (cutIterEnv cuts L cid t (some loop0) iter) M₀
        (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app1 (.cvt true .w32 false .w64 .w64) t2)) =
        some ((1 + (iter * 1024 + t) : ℕ) : ℤ) := by
      rw [evalInt_add64 (evalInt_const _ _ 1) hcvt]; congr 1; omega
    simp only [ViewElem.indicesAt, hidx_e, List.mapM_cons, List.mapM_nil,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
    subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, trivial⟩

theorem writes_land : summary.WritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL _ _ hpre _ w hw
  have F := extract_pre_facts hL hpre
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · -- Write 0: site 12 (mCuBlocks[0])
    intro cid t hg
    rw [summary_ntid] at hg
    refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
    dsimp only [LoopSummary.InIteration] at hit; subst hit
    dsimp only [MemSpec.of, memSpec, CuSeqlensToBlocksKernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have haddr : evalInt (cutIterEnv cuts L cid t none 0) M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := by
      simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_0]
    refine ⟨_, rfl, _, rfl, [0], rfl, paramInt L 0 .w64, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk; dsimp only at hk; have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨⟨⟨by omega, by omega⟩, trivial⟩, fun e he => ?_⟩
    rcases e with ⟨ek, ⟨⟩⟩
    change [(ek.val : ℤ)] = [0] at he
    have hek : ek.val = 0 := by simpa using he
    refine ⟨paramInt L 0 .w64, .int .w32 true, .w32, ?_, rfl, rfl, ?_, Or.inl rfl⟩
    · dsimp only [memSpec, MemSpec.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        h_mCuBlocks_stride_str, h_mCuBlocks_stride_val, F.hint_0, hek]
      rfl
    · simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact (Int.emod_eq_of_lt F.hbase0 F.hbase64).symm
  · -- Write 1: site 165 (mCuBlocks[1 + iter*1024 + t])
    intro cid t hg
    rw [summary_ntid] at hg
    obtain ⟨ht1, hloop⟩ := eval_loop0 F (M₀ := M₀) (cuts := cuts) (cid := cid) (t := t)
    refine ⟨fun hentry => ?_, fun iter hit hgd layout hlay => ?_⟩
    · dsimp only [loop0] at hentry ⊢
      rw [holdsIn_iff_evalInt ht1] at hentry
      have hB1 : 1 ≤ sz.B := by split_ifs at hentry <;> omega
      exact (hloop hB1).2.2
    · dsimp only [MemSpec.of, memSpec, CuSeqlensToBlocksKernel_spec] at hlay
      injection hlay with hlay_eq; subst hlay_eq
      have hB := F.hB_lt
      have hB1 : 1 ≤ sz.B := by
        by_contra h0
        have hB0 : sz.B = 0 := by omega
        obtain ⟨n, hn, hlt⟩ := hit
        have hp8 : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int 1) := by
          simp [cutThreadEnv, withCutVal, threadEnv, F.hload_8, hB0]
        have he8 : evalInt (cutThreadEnv cuts L cid t) M₀ (.var (.param 8 .w32)) = some 1 := by
          simp [evalInt, SymTerm.evalVal, hp8]
        have hadd : evalInt (cutThreadEnv cuts L cid t) M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 1022)) = some 1023 := by
          rw [evalInt_add32 he8 (evalInt_const _ _ 1022)]; rfl
        have hshr : evalInt (cutThreadEnv cuts L cid t) M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 1022)) (.const 10)) = some 0 := by
          exact (evalInt_shr32_u (k := 10) (by decide) hadd).trans rfl
        have ht5 : evalInt (cutThreadEnv cuts L cid t) M₀ t5 = some 0 := by
          rw [t5, evalInt_cvt_u32_u64 hshr (by decide) (by decide)]
        have ht6 : evalInt (cutThreadEnv cuts L cid t) M₀ t6 = some (2 ^ 64 - 1) := by
          rw [t6, evalInt_sub64 ht5 (evalInt_const _ _ 1)]; decide
        have ht7 : evalInt (cutThreadEnv cuts L cid t) M₀ t7 = some 0 := by
          rw [t7, evalInt_add64 ht6 (evalInt_const _ _ 1)]; decide
        dsimp only [loop0] at hn
        rw [ht7, Option.some.injEq] at hn; omega
      obtain ⟨_, ht7, _⟩ := hloop hB1
      obtain ⟨n, hn, hiter_lt⟩ := hit
      dsimp only [loop0] at hn
      rw [ht7, Option.some.injEq] at hn; subst hn
      have hiter_bound : iter < 2 ^ 21 := by omega
      obtain ⟨ht2, ht3, ht4⟩ := eval_t2_t3 F (M₀ := M₀) (cuts := cuts) (cid := cid) hg.2.2.2 hiter_bound
      dsimp only at hgd
      rw [holdsIn_iff_evalInt ht3] at hgd
      have hlt_B : iter * 1024 + t < sz.B := by split_ifs at hgd <;> omega
      have hcvt := evalInt_cvt_s32_s64_of_lt ht2 (by omega) (by omega)
      have hidx_e : evalInt (cutIterEnv cuts L cid t (some loop0) iter) M₀
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app1 (.cvt true .w32 false .w64 .w64) t2)) =
          some ((1 + (iter * 1024 + t) : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const _ _ 1) hcvt]; congr 1; omega
      have hp0 : evalInt (cutIterEnv cuts L cid t (some loop0) iter) M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := by
        simp [cutIterEnv, LoopSummary.envAt, loop0, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal, F.hload_0]
      have haddr1 := evalInt_add64 (bas := .s) hp0 ht4
      have haddr2 := evalInt_add64 (bas := .b) haddr1 (evalInt_const _ _ 4)
      have haddr : evalInt (cutIterEnv cuts L cid t (some loop0) iter) M₀
          (.app2 (.ibin .add ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 0 .w64)) t4) (.const 4)) =
          some ((paramInt L 0 .w64 + ((1 + (iter * 1024 + t) : ℕ) : ℤ) * 4) % 2 ^ 64) := by
        rw [haddr2]; congr 1
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        congr 1; push_cast; ring
      refine ⟨_, rfl, _, rfl, [((1 + (iter * 1024 + t) : ℕ) : ℤ)], by simp [ViewElem.indicesAt, hidx_e],
        _, haddr, by decide, by decide, Or.inl ?_⟩
      intro k hk
      dsimp only at hk
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨⟨⟨by omega, by omega⟩, trivial⟩, fun e he => ?_⟩
      rcases e with ⟨ek, ⟨⟩⟩
      change [(ek.val : ℤ)] = [((1 + (iter * 1024 + t) : ℕ) : ℤ)] at he
      have hek : ek.val = 1 + (iter * 1024 + t) := by
        simp only [List.cons.injEq, Nat.cast_inj, and_true] at he; exact he
      refine ⟨paramInt L 0 .w64 + (ek.val : ℤ) * 4, .int .w32 true, .w32, ?_, rfl, rfl, ?_, Or.inl rfl⟩
      · dsimp only [memSpec, MemSpec.of]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          h_mCuBlocks_stride_str, h_mCuBlocks_stride_val, F.hint_0]
        rfl
      · simp only [Nat.cast_zero, zero_mul, sub_zero, hek]

theorem output_places : summary.OutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.outputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

theorem one_writer : summary.OneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.oneWriter_of_elems_noPadding (memSpec (𝕜 := 𝕜)) (fun _ => ⟨_, rfl⟩) ?_ no_padding
  intro n₁ n₂ h₁ h₂ _
  have hlen : summary.writes.length = 2 := by rw [summary_eq]; rfl
  have hn1 : n₁ < 2 := hlen ▸ h₁
  have hn2 : n₂ < 2 := hlen ▸ h₂
  have hsp : ∀ n (hn : n < summary.writes.length), summary.writes[n].span = 1 ∧ summary.writes[n].bytes = 4 := by
    intro n hn
    have : n < 2 := hlen ▸ hn
    interval_cases n <;> simp [summary_eq]
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k₁ hk₁ k₂ hk₂ he
  have hs1 := (hsp n₁ h₁).1
  have hs2 := (hsp n₂ h₂).1
  have hb1 := (hsp n₁ h₁).2
  have hb2 := (hsp n₂ h₂).2
  have hk10 : k₁ = 0 := by omega
  have hk20 : k₂ = 0 := by omega
  subst hk10 hk20
  have hbump : ∀ xs : List ℤ, bumpLast xs 0 = xs := fun xs => by
    induction xs with
    | nil => rfl
    | cons a l ih => cases l with | nil => simp [bumpLast] | cons b t => simp [bumpLast, ih]
  rw [hbump, hbump] at he
  exact ⟨he.symm, by omega, by omega⟩

theorem elements_written_0 : summary.ElementsWrittenOn (memSpec (𝕜 := 𝕜)) 0 := by
  intro L M₀ sz s i cuts hL _ _ hpre _ layout hlay view hview idx
  have F := extract_pre_facts hL hpre
  have hgx := F.hgx; have hgy := F.hgy; have hgz := F.hgz
  dsimp only [MemSpec.of, memSpec, CuSeqlensToBlocksKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hview with hv_eq; subst hv_eq
  rcases idx with ⟨ek, ⟨⟩⟩
  have hek_lt : ek.val < sz.B + 1 := ek.isLt
  have hB := F.hB_lt
  rw [summary_eq]
  by_cases hk0 : ek.val = 0
  · refine ⟨_, List.mem_cons_self, rfl, ⟨0, 0, 0⟩, 0, 0, ?_, ?_, ?_, ?_, by simp [runPos], ?_⟩
    · simp [WriteEventSummary.writerAt, evalInt_const]
    · exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by decide⟩
    · trivial
    · have htid0 : evalInt (cutIterEnv cuts L ⟨0, 0, 0⟩ 0 none 0) M₀ (.var .tid) = some 0 := by
        simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, evalInt, SymTerm.evalVal]
      have hne := evalInt_setp_b (c := .ne) (w := .w32) htid0 (evalInt_const _ _ 0)
      have hnot := evalInt_pnot hne
      rw [holdsIn_iff_evalInt hnot]
      decide
    · change Option.map (fun x => bumpLast x (runPos [(ek.val : ℤ)] 1))
          (ViewElem.indicesAt { view := 0, indices := [.const 0] }
            (cutIterEnv cuts L ⟨0, 0, 0⟩ 0 none 0) M₀) = some [(ek.val : ℤ)]
      simp [ViewElem.indicesAt, evalInt_const, runPos, bumpLast, hk0]
  · have hB1 : 1 ≤ sz.B := by omega
    set j := ek.val - 1
    have hj_lt : j < sz.B := by omega
    let iter := j / 1024
    let t := j % 1024
    have ht_lt : t < 1024 := Nat.mod_lt _ (by decide)
    have hiter_lt : iter < (sz.B + 1023) / 1024 := by omega
    have hiter_21 : iter < 2 ^ 21 := by omega
    have hjt : iter * 1024 + t = j := by omega
    refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, ⟨0, 0, 0⟩, t, iter, ?_, ?_, ?_, ?_, by simp [runPos], ?_⟩
    · -- writerAt
      set wenv := withCutVal cuts (atIndices (launchEnv L) [(ek.val : ℤ)])
      have ho0 : evalInt wenv M₀ (.var (.outIndex 0)) = some (ek.val : ℤ) := by
        simp [wenv, withCutVal, atIndices, evalInt, SymTerm.evalVal]
      have ht0 : evalInt wenv M₀ t0 = some ((ek.val * 4 : ℕ) : ℤ) := by
        rw [t0, evalInt_mulLo64 ho0 (evalInt_const _ _ 4)]; congr 1; omega
      have ht9 : evalInt wenv M₀ t9 = some ((j * 4 : ℕ) : ℤ) := by
        rw [t9, evalInt_add64 (evalInt_const _ _ (-4)) ht0]; congr 1; omega
      have ht10 : evalInt wenv M₀ t10 = some ((t * 4 : ℕ) : ℤ) := by
        rw [t10, evalInt_rem_u64 ht9 (by omega) (by decide) (by decide)]; congr 1; omega
      have ht11 : evalInt wenv M₀ t11 = some (t : ℤ) := by
        rw [t11, evalInt_div_u64 ht10 (by omega) (by omega) (by decide)]; congr 1; omega
      have hdiv : evalInt wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t9 (.const 4096)) = some (iter : ℤ) := by
        rw [evalInt_div_u64 ht9 (by omega) (by omega) (by decide)]; congr 1; omega
      change WriteEventSummary.writerAt _ L M₀ cuts [(ek.val : ℤ)] = _
      simp only [WriteEventSummary.writerAt, List.lookup, BEq.beq, loop0]
      change (do
        let iter' ← (evalInt wenv M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t9 (.const 4096))).map Int.toNat
        pure (({ x := 0, y := 0, z := 0 } : Dim3), (← evalInt wenv M₀ t11).toNat, iter')) =
        some (({ x := 0, y := 0, z := 0 } : Dim3), t, iter)
      rw [hdiv, ht11]; rfl
    · exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ht_lt⟩
    · -- InIteration
      obtain ⟨_, hloop⟩ := eval_loop0 F (M₀ := M₀) (cuts := cuts) (cid := ⟨0, 0, 0⟩) (t := t)
      obtain ⟨_, ht7, _⟩ := hloop hB1
      exact ⟨_, ht7, by exact_mod_cast hiter_lt⟩
    · -- guard
      obtain ⟨_, ht3, _⟩ := eval_t2_t3 F (M₀ := M₀) (cuts := cuts) (cid := ⟨0, 0, 0⟩) ht_lt hiter_21
      dsimp only
      rw [holdsIn_iff_evalInt ht3]
      split_ifs <;> omega
    · -- indicesAt
      obtain ⟨ht2, _, _⟩ := eval_t2_t3 F (M₀ := M₀) (cuts := cuts) (cid := ⟨0, 0, 0⟩) ht_lt hiter_21
      have hcvt := evalInt_cvt_s32_s64_of_lt ht2 (by omega) (by omega)
      have hidx_e : evalInt (cutIterEnv cuts L ⟨0, 0, 0⟩ t (some loop0) iter) M₀
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app1 (.cvt true .w32 false .w64 .w64) t2)) =
          some (ek.val : ℤ) := by
        rw [evalInt_add64 (evalInt_const _ _ 1) hcvt]; congr 1; omega
      change Option.map (fun x => bumpLast x (runPos [(ek.val : ℤ)] 1))
          (ViewElem.indicesAt _ (cutIterEnv cuts L ⟨0, 0, 0⟩ t (some loop0) iter) M₀) = some [(ek.val : ℤ)]
      simp [ViewElem.indicesAt, hidx_e, runPos, bumpLast]

theorem elements_written : summary.PresentElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k hk L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx habs hcell
  dsimp only [MemSpec.of, memSpec, CuSeqlensToBlocksKernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  match k with
  | 0 =>
    exact elements_written_0 L M₀ sz s i cuts hL hM hS hpre hcuts _ rfl view hview idx
  | 1 =>
    -- Output 1 (`mCuSplitsBlocks`) is an unpassed optional output (`mCuSplitsBlocks = .compileTime 0`), so no `CellAt`.
    injection hview with hv_eq; subst hv_eq
    rcases idx with ⟨ek, ⟨⟩⟩
    obtain ⟨p, wt, f_lay, hf_lay, target, heval, _⟩ := hcell
    dsimp only [MemSpec.of, memSpec] at heval
    injection hf_lay with hf_eq; subst hf_eq
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h_mCuSplitsBlocks_stride_str] at heval
  | k + 2 =>
    simp only [List.getElem?_cons_succ, List.getElem?_nil] at hview
    cases hview

theorem all_structural : summary.PresentAllStructural (memSpec (𝕜 := 𝕜)) :=
  StructuralSummary.PresentAllStructural.of_goals (memSpec (𝕜 := 𝕜)) summary
    view_forms output_places cuts_hold writes_land read_events_land one_writer elements_written

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms output_places
#print axioms elements_written_0
#print axioms elements_written
#print axioms all_structural

end FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_b63bafea99.Structural
