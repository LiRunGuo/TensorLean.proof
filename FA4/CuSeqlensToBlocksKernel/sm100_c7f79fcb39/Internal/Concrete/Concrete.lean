import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel.CuBlocksToBatchKernel.sm100.CuBlocksToBatchKernel
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-4
`CuBlocksToBatchKernel` (`sm100`, `sm100_c7f79fcb39`), connecting the compiled PTX directly
(`stmt_of% ptx` → `fpExecStmt` → `SGridStep*`) to `(memSpec).frame L M₀ (CellFnMem.of g.global)`
and `AsyncOpAllowed` (every global store lands inside `OutputCell` `mBlocksToBatchIdx[n]`).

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
open kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuBlocksToBatchKernel_object_at__tensorptri32gmemo1_tensorptri32gmemo1_0
open CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel (CuBlocksToBatchKernel_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_c7f79fcb39.Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `CuBlocksToBatchKernel` (`sm100`, `sm100_c7f79fcb39`). -/
def body : Stmt :=
  stmt_of% ptx "kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuBlocksToBatchKernel_object_at__tensorptri32gmemo1_tensorptri32gmemo1_0"

/-! ## 1. Single-`rfl` Concrete PTX Footprint Certificate -/

private def tidxTerm : SymTerm :=
  SymTerm.app2 (.ibin .or ⟨.b, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7))
    (.var (.sreg .tidX))

private def expectedPc : SymTerm :=
  SymTerm.app1 .pnot
    (SymTerm.app2 (.setp .le ⟨.s, .w32⟩) (.var (.param 24 .w32)) tidxTerm)

private def expectedAddr : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
    (.var (.param 16 .w64))
    (.app2 (.mulWide ⟨.s, .w32⟩) tidxTerm (.const 4))

private def checkFp : Option FpExecOut → Bool
  | some out =>
    out.loops.isEmpty &&
    match out.ops with
    | [.memStore _ [g] addr .w32 1] => symTermEq g expectedPc && symTermEq addr expectedAddr
    | _ => false
  | none => false

set_option maxHeartbeats 4000000 in
/-- Kernel-verified single-`rfl` footprint extraction over `body` (`stmt_of% ptx`):
the binary-search loop performs zero global stores, and the sole global store in the entire
kernel writes 4 bytes at `param[16] + ((ctaid.x << 7) | tid.x) * 4` guarded by
`¬(param[24] ≤ ((ctaid.x << 7) | tid.x))`. -/
private theorem checkFp_eq :
    checkFp (fpExecStmt (stmtAsyncDsts body) [] [] [] body) = true := by
  rfl

/-! ## 2. Spec Precondition Extraction & Output Cell Bridge -/

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Every output cell of `CuBlocksToBatchKernel_spec` lowered at `(L, M₀)`. -/
def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ b w

private theorem h_b2b_shape_str :
    ((Layout.Expr.var "mBlocksToBatchIdx.shape").get (Layout.Expr.lit 0)).toString = "mBlocksToBatchIdx.shape[0]" := rfl
private theorem h_b2b_shape_val :
    binding "mBlocksToBatchIdx.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuBlocksToBatchKernel_object_at__tensorptri32gmemo1_tensorptri32gmemo1_0_param_1" 8 (.int .w32 true)) := rfl
private theorem h_b2b_stride_str :
    ((Layout.Expr.var "mBlocksToBatchIdx.stride").get (Layout.Expr.lit 0)).toString = "mBlocksToBatchIdx.stride[0]" := rfl
private theorem h_b2b_stride_val :
    binding "mBlocksToBatchIdx.stride[0]" = some (.compileTime 1) := rfl

private theorem eval_mBlocksToBatchIdx_addr {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (h16 : MemRead.intAt? L.param 16 .w64 = some (paramInt L 16 .w64)) (n : ℕ) :
    Spec.Lowering.eval binding params L M₀
      (Layout.Expr.var "mBlocksToBatchIdx" + (n : Layout.Expr) * (Layout.Expr.var "mBlocksToBatchIdx.stride").get (Layout.Expr.lit 0)) =
      some (.pointer (paramInt L 16 .w64 + (n : ℤ) * 4) (.int .w32 true)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h_b2b_stride_str, h_b2b_stride_val, h16]
  rfl

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hntid   : L.ntid = some ⟨128, 1, 1⟩
  hload16 : L.param.load 16 .w64 = some (.int (paramInt L 16 .w64))
  hint16  : MemRead.intAt? L.param 16 .w64 = some (paramInt L 16 .w64)
  h16_0   : 0 ≤ paramInt L 16 .w64
  h16_lt  : paramInt L 16 .w64 < 2 ^ 64
  hload24 : L.param.load 24 .w32 = some (.int (paramInt L 24 .w32))
  h24_eq  : paramInt L 24 .w32 = (sz.N : ℤ)
  hN_lt   : sz.N < 2 ^ 31
  hgx     : L.nctaid.x = (sz.N + 127) / 128

private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  obtain ⟨hntid, _, _, _, hps⟩ := hL
  have hp16 := hps "mBlocksToBatchIdx"
    "kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuBlocksToBatchKernel_object_at__tensorptri32gmemo1_tensorptri32gmemo1_0_param_1"
    0 (.pointer (.int .w32 true)) rfl (params[1]'(by decide)) (List.getElem_mem _) rfl .w64 rfl
  have hp24 := hps "mBlocksToBatchIdx.shape[0]"
    "kernel_cutlass_kernel_flash_attncutecu_blocks_kernelCuBlocksToBatchKernel_object_at__tensorptri32gmemo1_tensorptri32gmemo1_0_param_1"
    8 (.int .w32 true) rfl (params[1]'(by decide)) (List.getElem_mem _) rfl .w32 rfl
  have hp16 : ParamFits L 16 .w64 ∧ 0 ≤ paramInt L 16 .w64 ∧ paramInt L 16 .w64 < 2 ^ Width.w64.bits := by
    rcases hp16 with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 16 .w64 = some (.int _z) := _hc; have _hload : MemRead.load L.param 16 .w64 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 16 .w64 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 16 .w64 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  have hp24 : ParamFits L 24 .w32 ∧ 0 ≤ paramInt L 24 .w32 ∧ paramInt L 24 .w32 < 2 ^ Width.w32.bits := by
    rcases hp24 with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 24 .w32 = some (.int _z) := _hc; have _hload : MemRead.load L.param 24 .w32 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 24 .w32 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 24 .w32 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  obtain ⟨hpf16, h16_0, h16_lt⟩ := hp16
  obtain ⟨hpf24, h24_0, h24_lt⟩ := hp24
  have hload16 : L.param.load 16 .w64 = some (.int (paramInt L 16 .w64)) := by
    cases h : L.param.load 16 .w64 with
    | none => simp [ParamFits, MemRead.intAt?, h] at hpf16
    | some v =>
      cases v with
      | int z =>
        have hi : MemRead.intAt? L.param 16 .w64 = some z := by simp [MemRead.intAt?, h]
        simp [paramInt, hi]
      | num _ _ | pair _ _ => simp [ParamFits, MemRead.intAt?, h] at hpf16
  have hint16 : MemRead.intAt? L.param 16 .w64 = some (paramInt L 16 .w64) := by
    simp [MemRead.intAt?, hload16]
  have hload24 : L.param.load 24 .w32 = some (.int (paramInt L 24 .w32)) := by
    cases h : L.param.load 24 .w32 with
    | none => simp [ParamFits, MemRead.intAt?, h] at hpf24
    | some v =>
      cases v with
      | int z =>
        have hi : MemRead.intAt? L.param 24 .w32 = some z := by simp [MemRead.intAt?, h]
        simp [paramInt, hi]
      | num _ _ | pair _ _ => simp [ParamFits, MemRead.intAt?, h] at hpf24
  have hint24 : MemRead.intAt? L.param 24 .w32 = some (paramInt L 24 .w32) := by
    simp [MemRead.intAt?, hload24]
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, CuBlocksToBatchKernel_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, hN_in, hG_in⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h_b2b_shape_str, h_b2b_shape_val, hint24] at hN_in hG_in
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
  exact ⟨hntid, hload16, hint16, h16_0, h16_lt, hload24, h24_eq.1, h24_eq.2, hgx⟩

private theorem outputCell_of_idx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hint16 : MemRead.intAt? L.param 16 .w64 = some (paramInt L 16 .w64))
    {k : ℕ} (hk : k < sz.N) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 16 .w64 + (k : ℤ) * 4) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, CuBlocksToBatchKernel_spec]
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨⟨k, hk⟩, ()⟩, .int .w32 true, ?_, rfl⟩
  exact eval_mBlocksToBatchIdx_addr (M₀ := M₀) hint16 k

private lemma nat_shl7_or_eq (cx tx : ℕ) (htx : tx < 128) :
    (cx * 128) ||| tx = cx * 128 + tx := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, show cx * 128 = 2 ^ 7 * cx by ring, Nat.testBit_two_pow_mul_add _ htx]
  by_cases hj : j < 7
  · have hc0 : (2 ^ 7 * cx).testBit j = false := by
      have := Nat.testBit_two_pow_mul_add cx (b := 0) (by decide : 0 < 2 ^ 7) j
      simpa [hj] using this
    simp only [hj, ↓reduceIte, hc0, Bool.false_or]
  · have ht0 : tx.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le htx ((show 128 = 2 ^ 7 from rfl) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j)))
    have hcj : (2 ^ 7 * cx).testBit j = cx.testBit (j - 7) := by
      have := Nat.testBit_two_pow_mul_add cx (b := 0) (by decide : 0 < 2 ^ 7) j
      simpa [hj] using this
    simp only [hj, ↓reduceIte, ht0, hcj, Bool.or_false]

private theorem tidx_eval {cx tx : ℕ} (hcx : cx < 2 ^ 24) (htx : tx < 128)
    {env : Var → Option ℤ}
    (hEnvCx : env (.sreg .ctaidX) = some (cx : ℤ))
    (hEnvTx : env (.sreg .tidX) = some (tx : ℤ)) :
    tidxTerm.eval env = some ((cx * 128 + tx : ℕ) : ℤ) := by
  have h1 : (cx : ℤ) * 128 < 2 ^ 32 := by omega
  have h2 : (cx : ℤ) * 128 + tx < 2 ^ 32 := by omega
  have hmod1 : (cx : ℤ) * 128 % (2 ^ 32 : ℤ) = (cx : ℤ) * 128 :=
    Int.emod_eq_of_lt (by omega) h1
  have hmod2 : ((tx : ℤ)) % (2 ^ 32 : ℤ) = (tx : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have htonat1 : ((cx : ℤ) * 128).toNat = cx * 128 := by omega
  have hor := nat_shl7_or_eq cx tx htx
  simp only [tidxTerm, SymTerm.eval, hEnvCx, hEnvTx, Option.bind_eq_bind, Option.bind_some,
    Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, Option.map_some,
    show (Basic.b = Basic.s) = False from by decide, ↓reduceIte,
    show min (7 : ℤ).toNat 32 = 7 from rfl, show (2 ^ 7 : ℤ) = 128 from rfl,
    hmod1, hmod2, htonat1, Int.toNat_natCast, Option.some.injEq]
  rw [hor]
  exact Int.emod_eq_of_lt (by omega) (by push_cast; omega)

/-- End-to-end concrete multi-CTA `SGridStep*` frame and global-write footprint soundness theorem
for FlashAttention-4 `CuBlocksToBatchKernel` (`sm100`, `sm100_c7f79fcb39`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 128 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hNoPair : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w ∨
               OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 128}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputCellOf L M₀) (fun _ _ => True) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp'
  have F₀ := extract_concrete_pre hL hpre₀
  cases hfp : fpExecStmt (stmtAsyncDsts body) [] [] [] body with
  | none =>
    have hchk := checkFp_eq
    rw [hfp] at hchk; simp [checkFp] at hchk
  | some out =>
    have hchk := checkFp_eq
    rw [hfp] at hchk
    simp only [checkFp, Bool.and_eq_true, List.isEmpty_iff] at hchk
    obtain ⟨hloops_nil, hops_chk⟩ := hchk
    cases hops : out.ops with
    | nil => simp [hops] at hops_chk
    | cons op0 rest =>
      cases rest with
      | cons _ _ => simp [hops] at hops_chk
      | nil =>
        cases op0 with
        | store _ _ _ _ _ => simp [hops] at hops_chk
        | load _ _ _ _ => simp [hops] at hops_chk
        | memStore site0 pc0 addr0 w0 cnt0 =>
          cases pc0 with
          | nil => simp [hops] at hops_chk
          | cons g0 pcRest =>
            cases pcRest with
            | cons _ _ => simp [hops] at hops_chk
            | nil =>
              cases w0 <;> simp [hops] at hops_chk
              cases cnt0 with
              | zero => simp at hops_chk
              | succ cnt1 =>
                cases cnt1 with
                | succ _ => simp at hops_chk
                | zero =>
                  simp only [Bool.and_eq_true] at hops_chk
                  have hg0 : g0 = expectedPc := (symTermEq_iff g0 expectedPc).mp hops_chk.1
                  have haddr0 : addr0 = expectedAddr := (symTermEq_iff addr0 expectedAddr).mp hops_chk.2
                  subst hg0; subst haddr0
                  have hmain := sgrid_footprint_of_fpExec_noPairStraddle
                    (body := body) (hints := []) (out := out)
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
                    let cx : ℕ := (L.nctaid.pos c.val).x
                    let tx : ℕ := tid.val
                    have hcx_lt : cx < L.nctaid.x := (dim3_pos_lt c.isLt).1
                    have hcx_24 : cx < 2 ^ 24 := by
                      have hN := F₀.hN_lt
                      have hgx := F₀.hgx
                      omega
                    have htx_lt : tx < 128 := tid.isLt
                    let env : Var → Option ℤ := fun
                      | .sreg .ctaidX => some (cx : ℤ)
                      | .sreg .tidX => some (tx : ℤ)
                      | .param 16 .w64 => some (paramInt L 16 .w64)
                      | .param 24 .w32 => some (paramInt L 24 .w32)
                      | _ => none
                    have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
                    have hcta_ntid : (L.cta c.val).ntid = some ⟨128, 1, 1⟩ := by
                      unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid]
                    have hcta_ctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
                      unfold Launch.cta; simp [hcluster, Dim3.size]
                    have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
                      unfold Launch.cta; simp [hcluster, Dim3.size]
                    have hEnvOk : FpEnvOk (L.cta c.val) tid.val env := {
                      noInit := fun _ _ => rfl
                      sreg32 := fun sr _ v hv z hz => by
                        cases sr <;> simp [env] at hz
                        · subst hz
                          simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
                            Dim3.size] at hv
                          rw [Nat.mod_eq_of_lt htx_lt] at hv
                          subst hv; exact ⟨rfl, by omega⟩
                        · subst hz
                          simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
                            Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                          subst hv; exact ⟨rfl, by omega⟩
                      sreg64 := fun sr hw _ _ _ hz => by
                        cases sr <;> simp [env, SReg.width] at hw hz
                      param := fun off w v hv z hz => by
                        rw [hcta_param] at hv
                        cases w <;> simp [env] at hz
                        · by_cases h24 : off = 24
                          · subst h24; simp at hz; subst hz
                            rw [F₀.hload24] at hv; injection hv with hv; subst hv
                            have hN := F₀.hN_lt
                            have h24e := F₀.h24_eq
                            have hmod24 : paramInt L 24 .w32 % (2 ^ 32 : ℤ) = paramInt L 24 .w32 :=
                              Int.emod_eq_of_lt (by omega) (by omega)
                            refine ⟨by simp [Val.bits?, Width.bits, hmod24],
                              by simp [Val.Fits, Width.bits]; omega⟩
                          · simp [h24] at hz
                        · by_cases h16 : off = 16
                          · subst h16; simp at hz; subst hz
                            rw [F₀.hload16] at hv; injection hv with hv; subst hv
                            have h16_0 := F₀.h16_0
                            have h16_lt := F₀.h16_lt
                            refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt h16_0 h16_lt],
                              by simp [Val.Fits, Width.bits]; exact ⟨h16_0, h16_lt⟩⟩
                          · simp [h16] at hz
                    }
                    refine ⟨env, hEnvOk, ?_, fun vc hvc => by rw [hloops_nil] at hvc; cases hvc⟩
                    intro op hop
                    rw [hops, List.mem_singleton] at hop; subst hop
                    intro hpc
                    have hpc0 : expectedPc.eval env ≠ some 0 := hpc expectedPc List.mem_cons_self
                    have htidx := tidx_eval hcx_24 htx_lt (env := env) rfl rfl
                    have hidx_lt31 : cx * 128 + tx < 2 ^ 31 := by
                      have hN := F₀.hN_lt; have hgx := F₀.hgx; omega
                    have hlt_N : cx * 128 + tx < sz₀.N := by
                      by_contra hge
                      apply hpc0
                      have h24e := F₀.h24_eq
                      have hN := F₀.hN_lt
                      have htsN : toSigned .w32 (paramInt L 24 .w32) = (sz₀.N : ℤ) := by
                        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                      have htsI : toSigned .w32 ((cx * 128 + tx : ℕ) : ℤ) = ((cx * 128 + tx : ℕ) : ℤ) := by
                        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                      simp only [expectedPc, SymTerm.eval, htidx, Option.bind_eq_bind, Option.bind_some,
                        show env (.param 24 .w32) = some (paramInt L 24 .w32) from rfl,
                        Fn2.eval, htsN, htsI, Fn1.eval]
                      have hle : Cmp.le.eval (sz₀.N : ℤ) ((cx : ℤ) * 128 + (tx : ℤ)) = true := by
                        simp [Cmp.eval]; omega
                      simp [hle, Fn1.eval]
                    -- Obtain 64-bit no-overflow bound from `ValidMem` on `OutputCell` `cx * 128 + tx < sz₀.N`
                    have hcell₀ := outputCell_of_idx (M₀ := M₀) F₀.hint16 hlt_N
                    obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
                    have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                    have hbounds := hvm.2 view hview fl hfl e _ target .w32 hev htw
                    have h64_lo : 0 ≤ paramInt L 16 .w64 + ((cx * 128 + tx : ℕ) : ℤ) * 4 := by
                      have := F₀.h16_0; omega
                    have h64_hi : paramInt L 16 .w64 + ((cx * 128 + tx : ℕ) : ℤ) * 4 < 2 ^ 64 := by
                      have := hbounds.2; simp only [Width.bytes] at this; omega
                    have haddr_ev : expectedAddr.eval env =
                        some (paramInt L 16 .w64 + ((cx * 128 + tx : ℕ) : ℤ) * 4) := by
                      have htsI : toSigned .w32 ((cx * 128 + tx : ℕ) : ℤ) = ((cx * 128 + tx : ℕ) : ℤ) := by
                        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                      have hts4 : toSigned .w32 (4 : ℤ) = 4 := by decide
                      have hts16 : toSigned .w64 (paramInt L 16 .w64) = paramInt L 16 .w64 ∨
                          toSigned .w64 (paramInt L 16 .w64) = paramInt L 16 .w64 - 2 ^ 64 := by
                        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                      have htsMul : toSigned .w64 (((cx * 128 + tx : ℕ) : ℤ) * 4 % 2 ^ 64) =
                          ((cx * 128 + tx : ℕ) : ℤ) * 4 := by
                        rw [Int.emod_eq_of_lt (by omega) (by omega)]
                        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                      simp only [expectedAddr, SymTerm.eval, htidx, Option.bind_eq_bind, Option.bind_some,
                        show env (.param 16 .w64) = some (paramInt L 16 .w64) from rfl,
                        Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
                        show (Width.w32 = Width.w64) = False from by decide,
                        htsI, hts4, htsMul, ↓reduceIte, Option.some.injEq]
                      rcases hts16 with h | h
                      · rw [h]; exact Int.emod_eq_of_lt h64_lo h64_hi
                      · rw [h]
                        have hsub : paramInt L 16 .w64 - 2 ^ 64 + ((cx * 128 + tx : ℕ) : ℤ) * 4 =
                            (paramInt L 16 .w64 + ((cx * 128 + tx : ℕ) : ℤ) * 4) + (-1) * 2 ^ 64 := by ring
                        rw [hsub, Int.add_mul_emod_self_right]
                        exact Int.emod_eq_of_lt h64_lo h64_hi
                    refine ⟨by decide, paramInt L 16 .w64 + ((cx * 128 + tx : ℕ) : ℤ) * 4, haddr_ev, ?_⟩
                    intro j hj
                    have hj0 : j = 0 := by omega
                    subst hj0
                    simp only [Nat.zero_mul, add_zero]
                    intro sz' s' i' hpre'
                    have F' := extract_concrete_pre hL hpre'
                    have hNeq : sz'.N = sz₀.N := by
                      have := F'.h24_eq.symm.trans F₀.h24_eq; omega
                    have htoNat : ((paramInt L 16 .w64 + ((cx * 128 + tx : ℕ) : ℤ) * 4).toNat : ℤ) =
                        paramInt L 16 .w64 + ((cx * 128 + tx : ℕ) : ℤ) * 4 :=
                      Int.toNat_of_nonneg h64_lo
                    rw [htoNat]
                    exact outputCell_of_idx F'.hint16 (hNeq ▸ hlt_N)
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

end FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_c7f79fcb39.Concrete
