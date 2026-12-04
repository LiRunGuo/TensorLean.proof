import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess.DSinkReduceKernel.sm100.DSinkReduceKernel
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-4
`DSinkReduceKernel` (`sm100`, `sm100_458f0253a8`), connecting the compiled PTX directly
(`stmt_of% ptx` → `fpExecStmt` → `SGridStep*`) to `(memSpec).frame L M₀ (CellFnMem.of g.global)`
and `AsyncOpAllowed` (every global store lands inside `OutputCell` `mDSink[h]`).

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
open kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0
open CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess (DSinkReduceKernel_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `DSinkReduceKernel` (`sm100`, `sm100_458f0253a8`). -/
def body : Stmt :=
  stmt_of% ptx "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0"

/-! ## 1. Single-`rfl` Concrete PTX Footprint Certificate -/

private def expectedPc : SymTerm :=
  SymTerm.app1 .pnot
    (SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 0))

private def expectedAddr : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
    (.var (.param 64 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidX)))
      (.const 1))

private def checkFp : Option FpExecOut → Bool
  | some out =>
    out.loops.isEmpty &&
    match out.ops with
    | [.memStore _ [g] addr .w16 1] => symTermEq g expectedPc && symTermEq addr expectedAddr
    | _ => false
  | none => false

set_option maxHeartbeats 4000000 in
/-- Kernel-verified single-`rfl` footprint extraction over `body` (`stmt_of% ptx`):
the reduction loop performs zero global stores, and the sole global store in the entire
kernel writes 2 bytes (`bf16`) at `param[64] + (cvt.u64.u32 ctaid.x << 1)` guarded by `tid.x = 0`. -/
private theorem checkFp_eq :
    checkFp (fpExecStmt (stmtAsyncDsts body) [] [] [] body) = true := by
  rfl

/-! ## 2. Spec Precondition Extraction & Output Cell Bridge -/

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Every output cell of `DSinkReduceKernel_spec` lowered at `(L, M₀)`. -/
def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ b w

private theorem h_sink_s0_str :
    ((Layout.Expr.var "mLearnableSink.shape").get (Layout.Expr.lit 0)).toString = "mLearnableSink.shape[0]" := rfl
private theorem h_sink_s0_val :
    binding "mLearnableSink.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0_param_2" 8 (.int .w32 true)) := rfl
private theorem h_dsink_st0_str :
    ((Layout.Expr.var "mDSink.stride").get (Layout.Expr.lit 0)).toString = "mDSink.stride[0]" := rfl
private theorem h_dsink_st0_val :
    binding "mDSink.stride[0]" = some (.compileTime 1) := rfl

private theorem eval_mDSink_addr {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (h64 : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)) (h : ℕ) :
    Spec.Lowering.eval binding params L M₀
      (Layout.Expr.var "mDSink" + (h : Layout.Expr) * (Layout.Expr.var "mDSink.stride").get (Layout.Expr.lit 0)) =
      some (.pointer (paramInt L 64 .w64 + (h : ℤ) * 2) (.float .bf16)) := by
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h_dsink_st0_str, h_dsink_st0_val, h64]
  rfl

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hntid   : L.ntid = some ⟨256, 1, 1⟩
  hload64 : L.param.load 64 .w64 = some (.int (paramInt L 64 .w64))
  hint64  : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  h64_0   : 0 ≤ paramInt L 64 .w64
  h64_lt  : paramInt L 64 .w64 < 2 ^ 64
  hH_lt   : sz.H < 2 ^ 31
  hgx     : L.nctaid.x = sz.H

private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  obtain ⟨hntid, hgx_lt, _, _, hps⟩ := hL
  have hp64 := hps "mDSink"
    "kernel_cutlass_kernel_flash_attncuteflash_bwd_postprocessDSinkReduceKernel_object_at__tensorptrf32gmemalign16oi641_tensorptrf32gmemalign16oi641_tensorptrbf16gmemalign4o1_tensorptrbf16gmem_0_param_3"
    0 (.pointer (.float .bf16)) rfl (params[3]'(by decide)) (List.getElem_mem _) rfl .w64 rfl
  have hp64 : ParamFits L 64 .w64 ∧ 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ Width.w64.bits := by
    rcases hp64 with ⟨_z, _hc, _h0, _h1⟩
    have _hc : MemRead.cellAt? L.param 64 .w64 = some (.int _z) := _hc; have _hload : MemRead.load L.param 64 .w64 = some (.int _z) := by unfold MemRead.load; rw [_hc]; rfl
    have _hint : MemRead.intAt? L.param 64 .w64 = some _z := by simp [MemRead.intAt?, _hload]
    have _hp : paramInt L 64 .w64 = _z := by simp [paramInt, Mem.intAt?, _hint]
    exact ⟨by simp [ParamFits, _hint], by rw [_hp]; exact _h0, by rw [_hp]; exact _h1⟩
  obtain ⟨hpf64, h64_0, h64_lt⟩ := hp64
  have hload64 : L.param.load 64 .w64 = some (.int (paramInt L 64 .w64)) := by
    cases h : L.param.load 64 .w64 with
    | none => simp [ParamFits, MemRead.intAt?, h] at hpf64
    | some v =>
      cases v with
      | int z =>
        have hi : MemRead.intAt? L.param 64 .w64 = some z := by simp [MemRead.intAt?, h]
        simp [paramInt, hi]
      | num _ _ | pair _ _ => simp [ParamFits, MemRead.intAt?, h] at hpf64
  have hint64 : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64) := by
    simp [MemRead.intAt?, hload64]
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, DSinkReduceKernel_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hH_in, _, _, hG_in⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h_sink_s0_str, h_sink_s0_val] at hH_in hG_in
  have hgx : L.nctaid.x = sz.H := by
    cases h56 : MemRead.intAt? L.param 56 .w32 with
    | none => simp [h56] at hH_in
    | some z56 =>
      simp only [h56] at hH_in hG_in
      simp at hH_in hG_in
      omega
  exact ⟨hntid, hload64, hint64, h64_0, h64_lt, by omega, hgx⟩

private theorem outputCell_of_idx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hint64 : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64))
    {k : ℕ} (hk : k < sz.H) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 64 .w64 + (k : ℤ) * 2) .w16 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, DSinkReduceKernel_spec]
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨⟨k, hk⟩, ()⟩, .float .bf16, ?_, rfl⟩
  exact eval_mDSink_addr (M₀ := M₀) hint64 k

/-- End-to-end concrete multi-CTA `SGridStep*` frame and global-write footprint soundness theorem
for FlashAttention-4 `DSinkReduceKernel` (`sm100`, `sm100_458f0253a8`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 256 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hNoPair : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w ∨
               OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 256}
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
                    have hcx_lt : cx < sz₀.H := F₀.hgx ▸ (dim3_pos_lt c.isLt).1
                    have hcx_31 : cx < 2 ^ 31 := lt_trans hcx_lt F₀.hH_lt
                    have htx_lt : tx < 256 := tid.isLt
                    let env : Var → Option ℤ := fun
                      | .sreg .ctaidX => some (cx : ℤ)
                      | .sreg .tidX => some (tx : ℤ)
                      | .param 64 .w64 => some (paramInt L 64 .w64)
                      | _ => none
                    have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
                    have hcta_ntid : (L.cta c.val).ntid = some ⟨256, 1, 1⟩ := by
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
                        by_cases h64 : off = 64
                        · subst h64; simp at hz; subst hz
                          rw [F₀.hload64] at hv; injection hv with hv; subst hv
                          have h64_0 := F₀.h64_0
                          have h64_lt := F₀.h64_lt
                          refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt h64_0 h64_lt],
                            by simp [Val.Fits, Width.bits]; exact ⟨h64_0, h64_lt⟩⟩
                        · simp [h64] at hz
                    }
                    refine ⟨env, hEnvOk, ?_, fun vc hvc => by rw [hloops_nil] at hvc; cases hvc⟩
                    intro op hop
                    rw [hops, List.mem_singleton] at hop; subst hop
                    intro _hpc
                    -- Obtain 64-bit no-overflow bound from `ValidMem` on `OutputCell` `cx < sz₀.H`
                    have hcell₀ := outputCell_of_idx (M₀ := M₀) F₀.hint64 hcx_lt
                    obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
                    have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
                    have hbounds := hvm.2 view hview fl hfl e _ target .w16 hev htw
                    have h64_lo : 0 ≤ paramInt L 64 .w64 + (cx : ℤ) * 2 := by
                      have := F₀.h64_0; omega
                    have h64_hi : paramInt L 64 .w64 + (cx : ℤ) * 2 < 2 ^ 64 := by
                      have := hbounds.2; simp only [Width.bytes] at this; omega
                    have haddr_ev : expectedAddr.eval env =
                        some (paramInt L 64 .w64 + (cx : ℤ) * 2) := by
                      have hmod_cx32 : (cx : ℤ) % 2 ^ 32 = (cx : ℤ) :=
                        Int.emod_eq_of_lt (by omega) (by omega)
                      have hmod_cx64 : (cx : ℤ) % 2 ^ 64 = (cx : ℤ) :=
                        Int.emod_eq_of_lt (by omega) (by omega)
                      have hmod_shl : (cx : ℤ) * 2 % 2 ^ 64 = (cx : ℤ) * 2 :=
                        Int.emod_eq_of_lt (by omega) (by omega)
                      have htsShl : toSigned .w64 ((cx : ℤ) * 2) = (cx : ℤ) * 2 := by
                        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                      have hts64 : toSigned .w64 (paramInt L 64 .w64) = paramInt L 64 .w64 ∨
                          toSigned .w64 (paramInt L 64 .w64) = paramInt L 64 .w64 - 2 ^ 64 := by
                        unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
                      simp only [expectedAddr, SymTerm.eval, Option.bind_eq_bind, Option.bind_some,
                        show env (.sreg .ctaidX) = some (cx : ℤ) from rfl,
                        show env (.param 64 .w64) = some (paramInt L 64 .w64) from rfl,
                        Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, Option.map_some,
                        show min (1 : ℤ).toNat 64 = 1 from rfl, show (2 ^ 1 : ℤ) = 2 from rfl,
                        show (Basic.b = Basic.s) = False from by decide,
                        Bool.false_eq_true, false_and, ↓reduceIte,
                        hmod_cx32, hmod_cx64, hmod_shl, htsShl, Option.some.injEq]
                      rcases hts64 with h | h
                      · rw [h]; exact Int.emod_eq_of_lt h64_lo h64_hi
                      · rw [h]
                        have hsub : paramInt L 64 .w64 - 2 ^ 64 + (cx : ℤ) * 2 =
                            (paramInt L 64 .w64 + (cx : ℤ) * 2) + (-1) * 2 ^ 64 := by ring
                        rw [hsub, Int.add_mul_emod_self_right]
                        exact Int.emod_eq_of_lt h64_lo h64_hi
                    refine ⟨by decide, paramInt L 64 .w64 + (cx : ℤ) * 2, haddr_ev, ?_⟩
                    intro j hj
                    have hj0 : j = 0 := by omega
                    subst hj0
                    simp only [Nat.zero_mul, add_zero]
                    intro sz' s' i' hpre'
                    have F' := extract_concrete_pre hL hpre'
                    have hHeq : sz'.H = sz₀.H := F'.hgx.symm.trans F₀.hgx
                    have htoNat : ((paramInt L 64 .w64 + (cx : ℤ) * 2).toNat : ℤ) =
                        paramInt L 64 .w64 + (cx : ℤ) * 2 :=
                      Int.toNat_of_nonneg h64_lo
                    rw [htoNat]
                    exact outputCell_of_idx F'.hint64 (hHeq ▸ hcx_lt)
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

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.Concrete
