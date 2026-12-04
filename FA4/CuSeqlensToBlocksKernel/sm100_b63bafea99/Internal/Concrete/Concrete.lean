import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel.CuSeqlensToBlocksKernel.sm100.CuSeqlensToBlocksKernel
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-4
`CuSeqlensToBlocksKernel` (`sm100`, `sm100_b63bafea99`), connecting the compiled PTX directly
(`stmt_of% ptx` → `fpExecStmt` with loop invariant hint → `SGridStep*`) to
`(memSpec).frame L M₀ (CellFnMem.of g.global)` and `AsyncOpAllowed` (every global store lands
inside `OutputCell` `mCuBlocks[n]` for `n < sz.B + 1`).

100% release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT/cvc5,
zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.GridBridge
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuSeqlensToBlocksKernel_object_at__tensorptri32gmemo1_None_tensorptri32_gmem_o_1_None_None_None_cutlasscutecorestruct_object_at__0
open CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel (CuSeqlensToBlocksKernel_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_b63bafea99.Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `CuSeqlensToBlocksKernel` (`sm100`, `sm100_b63bafea99`). -/
def body : Stmt :=
  stmt_of% ptx "kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuSeqlensToBlocksKernel_object_at__tensorptri32gmemo1_None_tensorptri32_gmem_o_1_None_None_None_cutlasscutecorestruct_object_at__0"

/-! ## 1. Single-`rfl` Concrete PTX Footprint Certificate -/

private def loopHints : List FpLoopHint :=
  [{ site := 30, iterVar := 0, invModified := [((tyCode B32, 175), .var (.iter 0))] }]

private def expectedPc0 : SymTerm :=
  SymTerm.app1 .pnot
    (SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 0))

private def expectedAddr0 : SymTerm :=
  SymTerm.var (.param 0 .w64)

private def expectedEntryPc : SymTerm :=
  SymTerm.app1 .pnot
    (SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 2))

private def idxTerm : SymTerm :=
  SymTerm.app2 (.ibin .or ⟨.b, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.iter 0)) (.const 10))
    (.var (.sreg .tidX))

private def expectedBodyPc0 : SymTerm :=
  SymTerm.app1 .pnot
    (SymTerm.app2 (.setp .le ⟨.s, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 4294967295))
      idxTerm)

private def expectedBodyAddr : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.b, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.var (.param 0 .w64))
      (.app2 (.mulWide ⟨.s, .w32⟩) idxTerm (.const 4)))
    (.const 4)

private def expectedLoopCond : SymTerm :=
  SymTerm.app2 (.setp .ne ⟨.b, .w32⟩)
    (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 0)) (.const 1))
    (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 1022))
      (.const 10))

private def expectedR175Body : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 0)) (.const 1)

private def checkFp : Option FpExecOut → Bool
  | some out =>
    (match out.ops with
     | [.memStore _ [g0] a0 .w32 1] => symTermEq g0 expectedPc0 && symTermEq a0 expectedAddr0
     | _ => false) &&
    (match out.loops with
     | [.mk _ 0 [epc] eregs [((kTy, kIdx), tInv)] bregs cond false
           [.memStore _ [bg0, bg1] ba0 .w32 1] []] =>
       kTy == tyCode B32 &&
       kIdx == 175 &&
       symTermEq tInv (.var (.iter 0)) &&
       symTermEq epc expectedEntryPc &&
       symTermEq (eregs.get B32 175) (.const 0) &&
       symTermEq (bregs.get B32 175) expectedR175Body &&
       symTermEq cond expectedLoopCond &&
       symTermEq bg0 expectedBodyPc0 &&
       symTermEq bg1 expectedEntryPc &&
       symTermEq ba0 expectedBodyAddr
     | _ => false)
  | none => false

set_option maxHeartbeats 4000000 in
/-- Kernel-verified single-`rfl` footprint extraction over `body` (`stmt_of% ptx`):
outside the loop, thread 0 writes `mCuBlocks[0]`; inside the loop (`%r175 = iter 0`),
the sole global store writes `mCuBlocks[1 + ((iter 0 << 10) | tid.x)]` guarded by
`¬(param[8] < 2)` and `¬(param[8] - 1 ≤ (iter 0 << 10) | tid.x)`. -/
private theorem checkFp_eq :
    checkFp (fpExecStmt (stmtAsyncDsts body) loopHints [] [] body) = true := by
  rfl

/-! ## 2. Spec Precondition Extraction & Output Cell Bridge -/

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Every output cell of `CuSeqlensToBlocksKernel_spec` lowered at `(L, M₀)`. -/
def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ b w

private theorem h_mCuBlocks_shape_str :
    ((Layout.Expr.var "mCuBlocks.shape").get (Layout.Expr.lit 0)).toString = "mCuBlocks.shape[0]" := rfl
private theorem h_mCuBlocks_shape_val :
    binding "mCuBlocks.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuSeqlensToBlocksKernel_object_at__tensorptri32gmemo1_None_tensorptri32_gmem_o_1_None_None_None_cutlasscutecorestruct_object_at__0_param_0" 8 (.int .w32 true)) := rfl
private theorem h_mCuBlocks_stride_str :
    ((Layout.Expr.var "mCuBlocks.stride").get (Layout.Expr.lit 0)).toString = "mCuBlocks.stride[0]" := rfl
private theorem h_mCuBlocks_stride_val :
    binding "mCuBlocks.stride[0]" = some (.compileTime 1) := rfl

private theorem eval_mCuBlocks_addr {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (h0 : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)) (n : ℕ) :
    Spec.Lowering.eval binding params L M₀
      (Layout.Expr.var "mCuBlocks" + (n : Layout.Expr) * (Layout.Expr.var "mCuBlocks.stride").get (Layout.Expr.lit 0)) =
      some (.pointer (paramInt L 0 .w64 + (n : ℤ) * 4) (.int .w32 true)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h_mCuBlocks_stride_str, h_mCuBlocks_stride_val, h0]
  rfl

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hntid  : L.ntid = some ⟨1024, 1, 1⟩
  hload0 : L.param.load 0 .w64 = some (.int (paramInt L 0 .w64))
  hint0  : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  h0_0   : 0 ≤ paramInt L 0 .w64
  h0_lt  : paramInt L 0 .w64 < 2 ^ 64
  hload8 : L.param.load 8 .w32 = some (.int (paramInt L 8 .w32))
  h8_eq  : paramInt L 8 .w32 = ((sz.B + 1 : ℕ) : ℤ)
  hB_lt  : sz.B + 1 < 2 ^ 31

private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  obtain ⟨hntid, _, _, _, hps⟩ := hL
  have hp0 := hps "mCuBlocks"
    "kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuSeqlensToBlocksKernel_object_at__tensorptri32gmemo1_None_tensorptri32_gmem_o_1_None_None_None_cutlasscutecorestruct_object_at__0_param_0"
    0 (.pointer (.int .w32 true)) rfl (params[0]'(by decide)) (List.getElem_mem _) rfl .w64 rfl
  have hp8 := hps "mCuBlocks.shape[0]"
    "kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuSeqlensToBlocksKernel_object_at__tensorptri32gmemo1_None_tensorptri32_gmem_o_1_None_None_None_cutlasscutecorestruct_object_at__0_param_0"
    8 (.int .w32 true) rfl (params[0]'(by decide)) (List.getElem_mem _) rfl .w32 rfl
  have hp0 : ParamFits L 0 .w64 ∧ 0 ≤ paramInt L 0 .w64 ∧ paramInt L 0 .w64 < 2 ^ Width.w64.bits := by
    rcases hp0 with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 0 .w64 = some (.int _z) := _hc; have _hload : MemRead.load L.param 0 .w64 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 0 .w64 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 0 .w64 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  have hp8 : ParamFits L 8 .w32 ∧ 0 ≤ paramInt L 8 .w32 ∧ paramInt L 8 .w32 < 2 ^ Width.w32.bits := by
    rcases hp8 with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 8 .w32 = some (.int _z) := _hc; have _hload : MemRead.load L.param 8 .w32 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 8 .w32 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 8 .w32 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  obtain ⟨hpf0, h0_0, h0_lt⟩ := hp0
  obtain ⟨hpf8, h8_0, h8_lt⟩ := hp8
  have hload0 : L.param.load 0 .w64 = some (.int (paramInt L 0 .w64)) := by
    cases h : L.param.load 0 .w64 with
    | none => simp [ParamFits, MemRead.intAt?, h] at hpf0
    | some v =>
      cases v with
      | int z =>
        have hi : MemRead.intAt? L.param 0 .w64 = some z := by simp [MemRead.intAt?, h]
        simp [paramInt, hi]
      | num _ _ | pair _ _ => simp [ParamFits, MemRead.intAt?, h] at hpf0
  have hint0 : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64) := by
    simp [MemRead.intAt?, hload0]
  have hload8 : L.param.load 8 .w32 = some (.int (paramInt L 8 .w32)) := by
    cases h : L.param.load 8 .w32 with
    | none => simp [ParamFits, MemRead.intAt?, h] at hpf8
    | some v =>
      cases v with
      | int z =>
        have hi : MemRead.intAt? L.param 8 .w32 = some z := by simp [MemRead.intAt?, h]
        simp [paramInt, hi]
      | num _ _ | pair _ _ => simp [ParamFits, MemRead.intAt?, h] at hpf8
  have hint8 : MemRead.intAt? L.param 8 .w32 = some (paramInt L 8 .w32) := by
    simp [MemRead.intAt?, hload8]
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, CuSeqlensToBlocksKernel_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hB_in, _, _, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h_mCuBlocks_shape_str, h_mCuBlocks_shape_val, hint8] at hB_in
  have h8_signed : signedBits .w32 (paramInt L 8 .w32) = ((sz.B + 1 : ℕ) : ℤ) := by omega
  have h8_eq : paramInt L 8 .w32 = ((sz.B + 1 : ℕ) : ℤ) ∧ sz.B + 1 < 2 ^ 31 := by
    have hnn : 0 ≤ signedBits .w32 (paramInt L 8 .w32) := by omega
    have ⟨hlt, hs⟩ := (signedBits_nonneg_iff_of_fits h8_0 h8_lt).mp hnn
    exact ⟨by omega, by simp [Width.bits] at hlt; omega⟩
  exact ⟨hntid, hload0, hint0, h0_0, h0_lt, hload8, h8_eq.1, h8_eq.2⟩

private theorem outputCell_of_idx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hint0 : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64))
    {k : ℕ} (hk : k < sz.B + 1) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 0 .w64 + (k : ℤ) * 4) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, CuSeqlensToBlocksKernel_spec]
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨⟨k, hk⟩, ()⟩, .int .w32 true, ?_, rfl⟩
  exact eval_mCuBlocks_addr (M₀ := M₀) hint0 k

private lemma nat_shl10_or_eq (k tx : ℕ) (htx : tx < 1024) :
    (k * 1024) ||| tx = k * 1024 + tx := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, show k * 1024 = 2 ^ 10 * k by ring, Nat.testBit_two_pow_mul_add _ htx]
  by_cases hj : j < 10
  · have hc0 : (2 ^ 10 * k).testBit j = false := by
      have := Nat.testBit_two_pow_mul_add k (b := 0) (by decide : 0 < 2 ^ 10) j
      simpa [hj] using this
    simp only [hj, ↓reduceIte, hc0, Bool.false_or]
  · have ht0 : tx.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le htx ((show 1024 = 2 ^ 10 from rfl) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ j)))
    have hcj : (2 ^ 10 * k).testBit j = k.testBit (j - 10) := by
      have := Nat.testBit_two_pow_mul_add k (b := 0) (by decide : 0 < 2 ^ 10) j
      simpa [hj] using this
    simp only [hj, ↓reduceIte, ht0, hcj, Bool.or_false]

private theorem idxTerm_eval {k tx : ℕ} (hk : k < 2 ^ 21) (htx : tx < 1024)
    {env : Var → Option ℤ}
    (hEnvK : env (.iter 0) = some (k : ℤ))
    (hEnvTx : env (.sreg .tidX) = some (tx : ℤ)) :
    idxTerm.eval env = some ((k * 1024 + tx : ℕ) : ℤ) := by
  have h1 : (k : ℤ) * 1024 < 2 ^ 32 := by omega
  have h2 : (k : ℤ) * 1024 + tx < 2 ^ 32 := by omega
  have hmod1 : (k : ℤ) * 1024 % (2 ^ 32 : ℤ) = (k : ℤ) * 1024 :=
    Int.emod_eq_of_lt (by omega) h1
  have hmod2 : (tx : ℤ) % (2 ^ 32 : ℤ) = (tx : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have htonat1 : ((k : ℤ) * 1024).toNat = k * 1024 := by omega
  have hor := nat_shl10_or_eq k tx htx
  simp only [idxTerm, SymTerm.eval, hEnvK, hEnvTx, Option.bind_eq_bind, Option.bind_some,
    Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, Option.map_some,
    show (Basic.b = Basic.s) = False from by decide, ↓reduceIte,
    show min (10 : ℤ).toNat 32 = 10 from rfl, show (2 ^ 10 : ℤ) = 1024 from rfl,
    hmod1, hmod2, htonat1, Int.toNat_natCast, Option.some.injEq]
  rw [hor]
  exact Int.emod_eq_of_lt (by omega) (by push_cast; omega)

private theorem toSigned_w64_cases (z : ℤ) (hz0 : 0 ≤ z) (hz64 : z < 2 ^ 64) :
    toSigned .w64 z = z ∨ toSigned .w64 z = z - 2 ^ 64 := by
  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega

private theorem add_mod64_of_bounds {a b : ℤ} (ha0 : 0 ≤ a) (ha64 : a < 2 ^ 64)
    (hb0 : 0 ≤ b) (hb63 : b < 2 ^ 63) (hsum : a + b < 2 ^ 64) :
    (toSigned .w64 a + toSigned .w64 b) % (2 ^ 64 : ℤ) = a + b := by
  have hsb : toSigned .w64 b = b := by unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  rw [hsb]
  rcases toSigned_w64_cases a ha0 ha64 with ha | ha
  · rw [ha]; exact Int.emod_eq_of_lt (by omega) hsum
  · rw [ha]
    have hsub : a - 2 ^ 64 + b = (a + b) + (-1) * 2 ^ 64 := by ring
    rw [hsub, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) hsum

/-- End-to-end concrete multi-CTA `SGridStep*` frame and global-write footprint soundness theorem
for FlashAttention-4 `CuSeqlensToBlocksKernel` (`sm100`, `sm100_b63bafea99`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 1024 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hNoPair : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w ∨
               OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 1024}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputCellOf L M₀) (fun _ _ => True) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp'
  have F₀ := extract_concrete_pre hL hpre₀
  cases hfp : fpExecStmt (stmtAsyncDsts body) loopHints [] [] body with
  | none =>
    have hchk := checkFp_eq
    rw [hfp] at hchk; simp [checkFp] at hchk
  | some out =>
    have hchk := checkFp_eq
    rw [hfp] at hchk
    simp only [checkFp, Bool.and_eq_true] at hchk
    obtain ⟨hops_chk, hloops_chk⟩ := hchk
    -- Unpack `out.ops = [memStore _ [expectedPc0] expectedAddr0 .w32 1]`
    cases hops : out.ops with
    | nil => simp [hops] at hops_chk
    | cons op0 restOps =>
      cases restOps with
      | cons _ _ => simp [hops] at hops_chk
      | nil =>
        cases op0 with
        | store _ _ _ _ _ => simp [hops] at hops_chk
        | load _ _ _ _ => simp [hops] at hops_chk
        | memStore site0 pc0 addr0 w0 cnt0 =>
          cases pc0 with
          | nil => simp [hops] at hops_chk
          | cons g0 pc0Rest =>
            cases pc0Rest with
            | cons _ _ => simp [hops] at hops_chk
            | nil =>
              cases w0 <;> simp [hops] at hops_chk
              cases cnt0 with
              | zero => simp at hops_chk
              | succ cnt0' =>
                cases cnt0' with
                | succ _ => simp at hops_chk
                | zero =>
                  simp only [Bool.and_eq_true] at hops_chk
                  have hg0 : g0 = expectedPc0 := (symTermEq_iff g0 expectedPc0).mp hops_chk.1
                  have ha0 : addr0 = expectedAddr0 := (symTermEq_iff addr0 expectedAddr0).mp hops_chk.2
                  subst hg0; subst ha0
                  -- Unpack `out.loops = [vc0]`
                  cases hloops : out.loops with
                  | nil => simp [hloops] at hloops_chk
                  | cons vc0 restLoops =>
                    cases restLoops with
                    | cons _ _ => simp [hloops] at hloops_chk
                    | nil =>
                      cases vc0 with
                      | mk lsite liv lepc leregs linv lbregs lcond lbex lbops lsls =>
                        cases liv with
                        | succ _ => simp [hloops] at hloops_chk
                        | zero =>
                          cases lepc with
                          | nil => simp [hloops] at hloops_chk
                          | cons epc0 epcRest =>
                            cases epcRest with
                            | cons _ _ => simp [hloops] at hloops_chk
                            | nil =>
                              cases linv with
                              | nil => simp [hloops] at hloops_chk
                              | cons kv0 kvRest =>
                                cases kvRest with
                                | cons _ _ => simp [hloops] at hloops_chk
                                | nil =>
                                  rcases kv0 with ⟨⟨kTy, kIdx⟩, tInv⟩
                                  cases lbex with
                                  | true => simp [hloops] at hloops_chk
                                  | false =>
                                    cases lbops with
                                    | nil => simp [hloops] at hloops_chk
                                    | cons bop0 bopRest =>
                                      cases bopRest with
                                      | cons _ _ => simp [hloops] at hloops_chk
                                      | nil =>
                                        cases lsls with
                                        | cons _ _ => simp [hloops] at hloops_chk
                                        | nil =>
                                          cases bop0 with
                                          | store _ _ _ _ _ => simp [hloops] at hloops_chk
                                          | load _ _ _ _ => simp [hloops] at hloops_chk
                                          | memStore bsite bpc baddr bw bcnt =>
                                            cases bpc with
                                            | nil => simp [hloops] at hloops_chk
                                            | cons bg0 bpc1 =>
                                              cases bpc1 with
                                              | nil => simp [hloops] at hloops_chk
                                              | cons bg1 bpc2 =>
                                                cases bpc2 with
                                                | cons _ _ => simp [hloops] at hloops_chk
                                                | nil =>
                                                  cases bw <;> simp [hloops] at hloops_chk
                                                  cases bcnt with
                                                  | zero => simp at hloops_chk
                                                  | succ bcnt' =>
                                                    cases bcnt' with
                                                    | succ _ => simp at hloops_chk
                                                    | zero =>
                                                      simp only [hloops, Bool.and_eq_true, beq_iff_eq] at hloops_chk
                                                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hkTy, hk175⟩, htInv⟩, hepc0⟩, her175⟩, hbr175⟩, hlcond⟩, hbg0⟩, hbg1⟩, hba0⟩ := hloops_chk
                                                      subst hk175
                                                      have htInv_eq : tInv = .var (.iter 0) := (symTermEq_iff _ _).mp htInv
                                                      have hepc0_eq : epc0 = expectedEntryPc := (symTermEq_iff _ _).mp hepc0
                                                      have her175_eq : leregs.get B32 175 = .const 0 := (symTermEq_iff _ _).mp her175
                                                      have hbr175_eq : lbregs.get B32 175 = expectedR175Body := (symTermEq_iff _ _).mp hbr175
                                                      have hlcond_eq : lcond = expectedLoopCond := (symTermEq_iff _ _).mp hlcond
                                                      have hbg0_eq : bg0 = expectedBodyPc0 := (symTermEq_iff _ _).mp hbg0
                                                      have hbg1_eq : bg1 = expectedEntryPc := (symTermEq_iff _ _).mp hbg1
                                                      have hba0_eq : baddr = expectedBodyAddr := (symTermEq_iff _ _).mp hba0
                                                      subst hkTy; subst htInv_eq; subst hepc0_eq; subst hlcond_eq
                                                      subst hbg0_eq; subst hbg1_eq; subst hba0_eq
                                                      -- Apply `sgrid_footprint_of_fpExec_noPairStraddle`
                                                      have hmain := sgrid_footprint_of_fpExec_noPairStraddle
                                                        (body := body) (hints := loopHints) (out := out)
                                                        (L := L) (regs := regs) (M₀ := M₀)
                                                        (AW := OutputCellOf L M₀) (AR := fun _ _ => True)
                                                        hfp ?_ hm8 ?_ hsteps
                                                      · refine ⟨fun a hfar_mem => ?_, hmain.2⟩
                                                        change g.global.rd a = M₀.rd a
                                                        have hfar_aw : ∀ b w, OutputCellOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
                                                          intro b w haw
                                                          have h := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) w (Or.inl (haw sz₀ s₀ i₀ hpre₀))
                                                          dsimp only [Addr] at *
                                                          rcases h with h | h
                                                          · right; exact_mod_cast h
                                                          · left; exact_mod_cast h
                                                        exact hmain.1 a hfar_aw (hNoPair a hfar_mem)
                                                      · intro c tid
                                                        let tx : ℕ := tid.val
                                                        have htx_lt : tx < 1024 := tid.isLt
                                                        let env : Var → Option ℤ := fun
                                                          | .sreg .tidX => some (tx : ℤ)
                                                          | .param 0 .w64 => some (paramInt L 0 .w64)
                                                          | .param 8 .w32 => some (paramInt L 8 .w32)
                                                          | _ => none
                                                        have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
                                                        have hcta_ntid : (L.cta c.val).ntid = some ⟨1024, 1, 1⟩ := by
                                                          unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid]
                                                        have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
                                                          unfold Launch.cta; simp [hcluster, Dim3.size]
                                                        have hEnvOk : FpEnvOk (L.cta c.val) tid.val env := {
                                                          noInit := fun _ _ => rfl
                                                          sreg32 := fun sr _ v hv z hz => by
                                                            cases sr <;> simp [env] at hz
                                                            subst hz
                                                            simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
                                                              Dim3.size] at hv
                                                            rw [Nat.mod_eq_of_lt htx_lt] at hv
                                                            subst hv; exact ⟨rfl, by omega⟩
                                                          sreg64 := fun sr hw _ _ _ hz => by
                                                            cases sr <;> simp [env, SReg.width] at hw hz
                                                          param := fun off w v hv z hz => by
                                                            rw [hcta_param] at hv
                                                            cases w <;> simp [env] at hz
                                                            · by_cases h8 : off = 8
                                                              · subst h8; simp at hz; subst hz
                                                                rw [F₀.hload8] at hv; injection hv with hv; subst hv
                                                                have hB := F₀.hB_lt
                                                                have h8e := F₀.h8_eq
                                                                have hmod8 : paramInt L 8 .w32 % (2 ^ 32 : ℤ) = paramInt L 8 .w32 :=
                                                                  Int.emod_eq_of_lt (by omega) (by omega)
                                                                refine ⟨by simp [Val.bits?, Width.bits, hmod8],
                                                                  by simp [Val.Fits, Width.bits]; omega⟩
                                                              · simp [h8] at hz
                                                            · by_cases h0 : off = 0
                                                              · subst h0; simp at hz; subst hz
                                                                rw [F₀.hload0] at hv; injection hv with hv; subst hv
                                                                have h0_0 := F₀.h0_0
                                                                have h0_lt := F₀.h0_lt
                                                                refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt h0_0 h0_lt],
                                                                  by simp [Val.Fits, Width.bits]; exact ⟨h0_0, h0_lt⟩⟩
                                                              · simp [h0] at hz
                                                        }
                                                        refine ⟨env, hEnvOk, ?_, ?_⟩
                                                        · -- Top-level store (site 12): mCuBlocks[0]
                                                          intro op hop
                                                          rw [hops, List.mem_singleton] at hop; subst hop
                                                          intro _
                                                          refine ⟨by decide, paramInt L 0 .w64, rfl, ?_⟩
                                                          intro j hj
                                                          have hj0 : j = 0 := by omega
                                                          subst hj0
                                                          simp only [Nat.zero_mul, add_zero]
                                                          intro sz' s' i' hpre'
                                                          have F' := extract_concrete_pre hL hpre'
                                                          have htoNat : ((paramInt L 0 .w64).toNat : ℤ) = paramInt L 0 .w64 :=
                                                            Int.toNat_of_nonneg F₀.h0_0
                                                          rw [htoNat]
                                                          simpa using outputCell_of_idx (sz := sz') F'.hint0 (k := 0) (by omega)
                                                        · -- Loop VC (site 30): mCuBlocks[1 + (iter * 1024 + tx)]
                                                          intro vc hvc
                                                          rw [hloops, List.mem_singleton] at hvc; subst hvc
                                                          unfold SymLoopVC.Valid
                                                          intro hEntryPc
                                                          have hEntry0 : expectedEntryPc.eval env ≠ some 0 :=
                                                            hEntryPc expectedEntryPc List.mem_cons_self
                                                          have hB1 : 1 ≤ sz₀.B := by
                                                            by_contra hlt1
                                                            apply hEntry0
                                                            have h8e := F₀.h8_eq
                                                            have hB := F₀.hB_lt
                                                            have hts8 : toSigned .w32 (paramInt L 8 .w32) = ((sz₀.B + 1 : ℕ) : ℤ) := by
                                                              unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                            have hts2 : toSigned .w32 (2 : ℤ) = 2 := by decide
                                                            simp only [expectedEntryPc, SymTerm.eval,
                                                              show env (.param 8 .w32) = some (paramInt L 8 .w32) from rfl,
                                                              Option.bind_eq_bind, Option.bind_some, Fn2.eval, hts8, hts2, Fn1.eval]
                                                            have hlt : Cmp.lt.eval ((sz₀.B : ℤ) + 1) 2 = true := by
                                                              simp [Cmp.eval]; omega
                                                            simp [hlt, Fn1.eval]
                                                          -- Loop invariant: `k < (sz₀.B + 1023) / 1024`
                                                          refine ⟨fun k => k < (sz₀.B + 1023) / 1024, ?_, ?_, ?_⟩
                                                          · omega
                                                          · -- Entry condition for `invModified = [((tyCode B32, 175), .var (.iter 0))]`
                                                            intro τ i tI hlk z hz
                                                            simp only [List.lookup] at hlk
                                                            cases hkey : ((tyCode τ, i) == (tyCode B32, 175))
                                                            · simp [hkey] at hlk
                                                            · simp only [hkey, Option.some.injEq] at hlk; subst hlk
                                                              simp only [beq_iff_eq, Prod.mk.injEq] at hkey
                                                              obtain ⟨hτ, hi⟩ := hkey
                                                              have hτ_eq : τ = B32 := by
                                                                cases τ with
                                                                | pred => simp [tyCode] at hτ
                                                                | bits w => cases w <;> simp [tyCode] at hτ ⊢
                                                              subst hτ_eq; subst hi
                                                              simp only [SymTerm.eval, updEnv, beq_self_eq_true, ↓reduceIte,
                                                                Option.some.injEq] at hz
                                                              subst hz
                                                              rw [her175_eq]; rfl
                                                          · -- Inductive step: body ops & back-edge
                                                            intro k hk
                                                            dsimp only
                                                            set envK := updEnv env (.iter 0) (some (k : ℤ))
                                                            have hB := F₀.hB_lt
                                                            have hk21 : k < 2 ^ 21 := by omega
                                                            have hEnvK_iter : envK (.iter 0) = some (k : ℤ) := by
                                                              simp [envK, updEnv]
                                                            have hEnvK_tx : envK (.sreg .tidX) = some (tx : ℤ) := by
                                                              simp [envK, updEnv, env]
                                                            have hEnvK_p0 : envK (.param 0 .w64) = some (paramInt L 0 .w64) := by
                                                              simp [envK, updEnv, env]
                                                            have hEnvK_p8 : envK (.param 8 .w32) = some (paramInt L 8 .w32) := by
                                                              simp [envK, updEnv, env]
                                                            refine ⟨?_, (fun _ h => by cases h), ?_⟩
                                                            · -- Body op (site 165): mCuBlocks[1 + (k * 1024 + tx)]
                                                              intro op hop
                                                              rw [List.mem_singleton] at hop; subst hop
                                                              intro hBodyPc
                                                              have hpc0 : expectedBodyPc0.eval envK ≠ some 0 :=
                                                                hBodyPc expectedBodyPc0 List.mem_cons_self
                                                              have hidx := idxTerm_eval hk21 htx_lt hEnvK_iter hEnvK_tx
                                                              have hidx_lt31 : k * 1024 + tx < 2 ^ 31 := by omega
                                                              have hlt_B : k * 1024 + tx < sz₀.B := by
                                                                by_contra hge
                                                                apply hpc0
                                                                have h8e := F₀.h8_eq
                                                                have hts8 : toSigned .w32 (paramInt L 8 .w32) = ((sz₀.B + 1 : ℕ) : ℤ) := by
                                                                  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                                have hts_m1 : toSigned .w32 (4294967295 : ℤ) = -1 := by decide
                                                                have haddB : (((sz₀.B + 1 : ℕ) : ℤ) + -1) % (2 ^ 32 : ℤ) = (sz₀.B : ℤ) := by
                                                                  have : ((sz₀.B + 1 : ℕ) : ℤ) + -1 = (sz₀.B : ℤ) := by omega
                                                                  rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
                                                                have htsB : toSigned .w32 (sz₀.B : ℤ) = (sz₀.B : ℤ) := by
                                                                  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                                have htsI : toSigned .w32 ((k * 1024 + tx : ℕ) : ℤ) = ((k * 1024 + tx : ℕ) : ℤ) := by
                                                                  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                                simp only [expectedBodyPc0, SymTerm.eval, hEnvK_p8, hidx,
                                                                  Option.bind_eq_bind, Option.bind_some, Fn2.eval, IBin.eval, ITy.read,
                                                                  Width.bits, Option.map_some, ↓reduceIte,
                                                                  hts8, hts_m1, haddB, htsB, htsI, Fn1.eval]
                                                                have hle : Cmp.le.eval (sz₀.B : ℤ) ((k : ℤ) * 1024 + (tx : ℤ)) = true := by
                                                                  simp [Cmp.eval]; omega
                                                                simp [hle, Fn1.eval]
                                                              -- Obtain 64-bit no-overflow bound from `ValidMem` on `OutputCell` `1 + (k * 1024 + tx) < sz₀.B + 1`
                                                              have hcell₀ := outputCell_of_idx (sz := sz₀) (M₀ := M₀) F₀.hint0 (k := 1 + (k * 1024 + tx)) (by omega)
                                                              obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
                                                              have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                                                              have hbounds := hvm.2 view hview fl hfl e _ target .w32 hev htw
                                                              have h64_hi : paramInt L 0 .w64 + ((1 + (k * 1024 + tx) : ℕ) : ℤ) * 4 < 2 ^ 64 := by
                                                                have := hbounds.2; simp only [Width.bytes] at this; omega
                                                              have h64_mid_hi : paramInt L 0 .w64 + ((k * 1024 + tx : ℕ) : ℤ) * 4 < 2 ^ 64 := by omega
                                                              have haddr_ev : expectedBodyAddr.eval envK =
                                                                  some (paramInt L 0 .w64 + ((1 + (k * 1024 + tx) : ℕ) : ℤ) * 4) := by
                                                                have htsI : toSigned .w32 ((k * 1024 + tx : ℕ) : ℤ) = ((k * 1024 + tx : ℕ) : ℤ) := by
                                                                  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                                have hts4 : toSigned .w32 (4 : ℤ) = 4 := by decide
                                                                have hmulMod : ((k * 1024 + tx : ℕ) : ℤ) * 4 % (2 ^ 64 : ℤ) =
                                                                    ((k * 1024 + tx : ℕ) : ℤ) * 4 :=
                                                                  Int.emod_eq_of_lt (by omega) (by omega)
                                                                have hadd1 := add_mod64_of_bounds F₀.h0_0 F₀.h0_lt (by omega) (by omega) h64_mid_hi
                                                                simp only [expectedBodyAddr, SymTerm.eval, hEnvK_p0, hidx,
                                                                  Option.bind_eq_bind, Option.bind_some, Fn2.eval, IBin.eval, ITy.read,
                                                                  Width.bits, Option.map_some,
                                                                  show (Width.w32 = Width.w64) = False from by decide,
                                                                  show (Basic.b = Basic.s) = False from by decide,
                                                                  htsI, hts4, hmulMod, ↓reduceIte, hadd1, Option.some.injEq]
                                                                have hfin : (paramInt L 0 .w64 + ((k * 1024 + tx : ℕ) : ℤ) * 4 + 4) =
                                                                    paramInt L 0 .w64 + ((1 + (k * 1024 + tx) : ℕ) : ℤ) * 4 := by
                                                                  push_cast; ring
                                                                rw [hfin, Int.emod_eq_of_lt (by have := F₀.h0_0; omega) h64_hi]
                                                              refine ⟨by decide, paramInt L 0 .w64 + ((1 + (k * 1024 + tx) : ℕ) : ℤ) * 4, haddr_ev, ?_⟩
                                                              intro j hj
                                                              have hj0 : j = 0 := by omega
                                                              subst hj0
                                                              simp only [Nat.zero_mul, add_zero]
                                                              intro sz' s' i' hpre'
                                                              have F' := extract_concrete_pre hL hpre'
                                                              have hBeq : sz'.B = sz₀.B := by
                                                                have := F'.h8_eq.symm.trans F₀.h8_eq; omega
                                                              have htoNat : ((paramInt L 0 .w64 + ((1 + (k * 1024 + tx) : ℕ) : ℤ) * 4).toNat : ℤ) =
                                                                  paramInt L 0 .w64 + ((1 + (k * 1024 + tx) : ℕ) : ℤ) * 4 :=
                                                                Int.toNat_of_nonneg (by have := F₀.h0_0; omega)
                                                              rw [htoNat]
                                                              exact outputCell_of_idx F'.hint0 (by omega)
                                                            · -- Back-edge (`cond ≠ some 0 → Inv (k + 1) ∧ r175_body = k + 1`)
                                                              intro _ hcond
                                                              have haddK1 : expectedR175Body.eval envK = some (((k + 1 : ℕ) : ℤ)) := by
                                                                have htsK : toSigned .w32 (k : ℤ) = (k : ℤ) := by
                                                                  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                                have hts1 : toSigned .w32 (1 : ℤ) = 1 := by decide
                                                                simp only [expectedR175Body, SymTerm.eval, hEnvK_iter,
                                                                  Option.bind_eq_bind, Option.bind_some, Fn2.eval, IBin.eval, ITy.read,
                                                                  Width.bits, Option.map_some, ↓reduceIte, htsK, hts1, Option.some.injEq]
                                                                have : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
                                                                rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
                                                              have htrip : (SymTerm.app2 (.shr ⟨.u, .w32⟩)
                                                                  (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 1022))
                                                                  (.const 10)).eval envK =
                                                                  some (((sz₀.B + 1023) / 1024 : ℕ) : ℤ) := by
                                                                have h8e := F₀.h8_eq
                                                                have hts8 : toSigned .w32 (paramInt L 8 .w32) = ((sz₀.B + 1 : ℕ) : ℤ) := by
                                                                  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                                                                have hts1022 : toSigned .w32 (1022 : ℤ) = 1022 := by decide
                                                                have hsumMod : (((sz₀.B + 1 : ℕ) : ℤ) + 1022) % (2 ^ 32 : ℤ) = ((sz₀.B + 1023 : ℕ) : ℤ) := by
                                                                  have : ((sz₀.B + 1 : ℕ) : ℤ) + 1022 = ((sz₀.B + 1023 : ℕ) : ℤ) := by omega
                                                                  rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
                                                                simp only [SymTerm.eval, hEnvK_p8, Option.bind_eq_bind, Option.bind_some,
                                                                  Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
                                                                  show (Basic.u = Basic.s) = False from by decide,
                                                                  hts8, hts1022, hsumMod, ↓reduceIte,
                                                                  show min (10 : ℤ).toNat 32 = 10 from rfl, Option.some.injEq]
                                                                have hdiv : ((sz₀.B + 1023 : ℕ) : ℤ) / 2 ^ 10 = (((sz₀.B + 1023) / 1024 : ℕ) : ℤ) := by omega
                                                                rw [hdiv, Int.emod_eq_of_lt (by omega) (by omega)]
                                                              have hk1_lt : k + 1 < (sz₀.B + 1023) / 1024 := by
                                                                by_contra hge
                                                                apply hcond
                                                                have heq : k + 1 = (sz₀.B + 1023) / 1024 := by omega
                                                                simp only [expectedLoopCond, SymTerm.eval, Option.bind_eq_bind]
                                                                change (expectedR175Body.eval envK).bind (fun a =>
                                                                  ((SymTerm.app2 (.shr ⟨.u, .w32⟩)
                                                                    (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 1022))
                                                                    (.const 10)).eval envK).bind (Fn2.eval (.setp .ne ⟨.b, .w32⟩) a)) = some 0
                                                                rw [haddK1, htrip]
                                                                simp [heq, Fn2.eval, ITy.read, Cmp.eval]
                                                              refine ⟨hk1_lt, fun τ i tI hlk z hz => ?_⟩
                                                              simp only [List.lookup] at hlk
                                                              cases hkey : ((tyCode τ, i) == (tyCode B32, 175))
                                                              · simp [hkey] at hlk
                                                              · simp only [hkey, Option.some.injEq] at hlk; subst hlk
                                                                simp only [beq_iff_eq, Prod.mk.injEq] at hkey
                                                                obtain ⟨hτ, hi⟩ := hkey
                                                                have hτ_eq : τ = B32 := by
                                                                  cases τ with
                                                                  | pred => simp [tyCode] at hτ
                                                                  | bits w => cases w <;> simp [tyCode] at hτ ⊢
                                                                subst hτ_eq; subst hi
                                                                simp only [SymTerm.eval, updEnv, beq_self_eq_true, ↓reduceIte,
                                                                  Option.some.injEq] at hz
                                                                subst hz
                                                                rw [hbr175_eq]; exact haddK1
                                                      · refine ⟨2 ^ 64 + 16, ?_, ?_⟩
                                                        · intro b w haw
                                                          obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := haw sz₀ s₀ i₀ hpre₀
                                                          have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                                                          have hlt := hvm.2 view hview fl hfl e (b : ℤ) target w hev htw
                                                          left
                                                          have hle : (b : Nat) + w.bytes ≤ 2 ^ 64 := by exact_mod_cast hlt.2
                                                          exact Nat.le_trans hle (by decide)
                                                        · intro b w d haw _ _ _
                                                          obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := haw sz₀ s₀ i₀ hpre₀
                                                          have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                                                          have hlt := hvm.2 view hview fl hfl e (b : ℤ) target w hev htw
                                                          have hle : (b : Nat) + w.bytes ≤ 2 ^ 64 := by exact_mod_cast hlt.2
                                                          exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hle (by decide))

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_b63bafea99.Concrete
