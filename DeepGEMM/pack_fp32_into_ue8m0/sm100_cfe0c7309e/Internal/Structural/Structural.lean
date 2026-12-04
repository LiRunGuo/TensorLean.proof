import DeepGEMM.pack_fp32_into_ue8m0.sm100_cfe0c7309e.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof and formal upstream bug disproofs
for DeepGEMM `pack_fp32_into_ue8m0` (`sm100_cfe0c7309e`, `smxx_layout.cuh:195`):

- **Layer 1 (Unconditional)**: `cuts_hold`, `writes_land_packed`, `one_writer_packed`, and
  `elements_written_packed` hold for ALL valid launches of `memSpec` (output word addressing uses
  64-bit `mulWide_u32` and never overflows).
- **Layer 2 (Exact Safe Domain)**: Under `SafeFromIssue490` (`(sz.SFK : ℤ) * (sz.MN : ℤ) ≤ 2^32`,
  i.e. 32-bit `mulLo_s32` in `smxx_layout.cuh:257` does not wrap), `read_events_land_under_safe490`
  holds across all 16 global reads (sites 47, 75, 103, 132), and all 128-bit `ld.global.nc.v4.u32`
  loads are 16-byte aligned (`vector_aligned_under_aligned_spec`).
- **Layer 3 (Formal Concrete Counterexample Disproofs)**:
  1. `not_read_events_land_issue490`: Concrete valid launch (`SFK = 453, MN = 9523212`) satisfying
     `LaunchFits`, `MemIntFits`, `Specialized`, and `LoweredSpec.pre`, proving
     `¬ summary.ReadEventsLand (memSpec (𝕜 := ℝ))` due to 32-bit integer overflow in
     `smxx_layout.cuh:257` (DeepGEMM Issue #490): CTA `(0, 7, 0)`, thread `32` reads
     `sf[452, 0]` from `sf + 38098112` instead of `sf + 17217967296`.
  2. `not_vector_aligned_issue518`: Concrete valid 4-byte-aligned FP32 slice launch
     (`SFK = 4, MN = 4, sf = 4100`, `4100 % 16 = 4 ≠ 0`) proving `¬ VectorAligned16UnalignedHost`
     on site 47 (`ld.global.nc.v4.u32`), witnessing DeepGEMM Issue #518. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN9deep_gemm20pack_fp32_into_ue8m0ILj1ELj512ELj128ELj16ELb1ELb0EEEvPfPjS2_jjjjj
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout
  (pack_fp32_into_ue8m0_spec pack_fp32_into_ue8m0_In pack_fp32_into_ue8m0_Out IsUE8M0)

namespace DeepGEMM.pack_fp32_into_ue8m0.sm100_cfe0c7309e.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t1 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4)
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 32)
private def t3 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)
private def t4 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t0) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 32 (Width.w32))) (t1)) (SymTerm.const 16)))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t2) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 24 (Width.w32))) (t3)) (SymTerm.const 128)) (SymTerm.const 2))))
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (t0)
private def t6 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t3)
private def t7 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t2)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.param 24 (Width.w32))) (t5)) (t6)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t7) (SymTerm.const 4))
private def t9 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t5)
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 128)
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t7) (SymTerm.const 4)
private def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t10) (t11)
private def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t10)) (t11)
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t10)) (t11)
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t10)) (t11)
private def t32 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t5) (SymTerm.const 2)
private def t33 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t32) (SymTerm.var (Var.param 28 (Width.w32)))))
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t2) (SymTerm.const 16))
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.var (Var.param 24 (Width.w32)))
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t35)) (t6)) (SymTerm.const 2))
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 64)
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t0)) (SymTerm.const 4)
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t37) (t38)
private def t40 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 1)) (SymTerm.var (Var.param 28 (Width.w32)))))
private def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t35) (SymTerm.var (Var.param 24 (Width.w32)))
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t41)) (t6)) (SymTerm.const 2))
private def t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t37)) (t38)
private def t44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 2)) (SymTerm.var (Var.param 28 (Width.w32)))))
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.var (Var.param 24 (Width.w32)))
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t45)) (t6)) (SymTerm.const 2))
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t37)) (t38)
private def t48 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 3)) (SymTerm.var (Var.param 28 (Width.w32)))))
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t45) (SymTerm.var (Var.param 24 (Width.w32))))) (t6)) (SymTerm.const 2))
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t37)) (t38)

private theorem summary_ntid : summary.ntid = 512 := rfl
private theorem summary_params_eq : summary.params = [(32, Width.w32), (24, Width.w32), (28, Width.w32), (0, Width.w64), (8, Width.w64)] := rfl
private theorem summary_cutLines_eq : summary.cutLines = [] := rfl
private theorem summary_cutFacts_eq : summary.cutFacts = [] := rfl

private theorem summary_reads_eq : summary.reads = [
  { site := 47, guard := t33, addr := t36, bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t39, t12] }) 1, cells := [] },
  { site := 47, guard := t33, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t36 (.const 4), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t39, t20] }) 1, cells := [] },
  { site := 47, guard := t33, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t36 (.const 8), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t39, t24] }) 1, cells := [] },
  { site := 47, guard := t33, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t36 (.const 12), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t39, t28] }) 1, cells := [] },
  { site := 75, guard := t40, addr := t42, bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t43, t12] }) 1, cells := [] },
  { site := 75, guard := t40, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t42 (.const 4), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t43, t20] }) 1, cells := [] },
  { site := 75, guard := t40, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t42 (.const 8), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t43, t24] }) 1, cells := [] },
  { site := 75, guard := t40, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t42 (.const 12), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t43, t28] }) 1, cells := [] },
  { site := 103, guard := t44, addr := t46, bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t47, t12] }) 1, cells := [] },
  { site := 103, guard := t44, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t46 (.const 4), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t47, t20] }) 1, cells := [] },
  { site := 103, guard := t44, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t46 (.const 8), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t47, t24] }) 1, cells := [] },
  { site := 103, guard := t44, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t46 (.const 12), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t47, t28] }) 1, cells := [] },
  { site := 132, guard := t48, addr := t49, bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t50, t12] }) 1, cells := [] },
  { site := 132, guard := t48, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t49 (.const 4), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t50, t20] }) 1, cells := [] },
  { site := 132, guard := t48, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t49 (.const 8), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t50, t24] }) 1, cells := [] },
  { site := 132, guard := t48, addr := .app2 (.ibin .add ⟨.b, .w64⟩) t49 (.const 12), bytes := 4, loop := none, lift := .elems ({ view := 0, indices := [t50, t28] }) 1, cells := [] }
] := rfl

private theorem summary_writes_len : summary.writes.length = 4 := rfl

private theorem summary_writes_fields :
    (∀ j : Fin 4,
      let w := summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)
      w.site = 179 ∧ w.guard = t4 ∧ w.bytes = 4 ∧ w.span = 1 ∧ w.loop = none ∧ w.elem.view = 0) ∧
    (summary.writes[0]'(by rw [summary_writes_len]; decide)).addr = t8 ∧
    (summary.writes[1]'(by rw [summary_writes_len]; decide)).addr = .app2 (.ibin .add ⟨.b, .w64⟩) t8 (.const 4) ∧
    (summary.writes[2]'(by rw [summary_writes_len]; decide)).addr = .app2 (.ibin .add ⟨.b, .w64⟩) t8 (.const 8) ∧
    (summary.writes[3]'(by rw [summary_writes_len]; decide)).addr = .app2 (.ibin .add ⟨.b, .w64⟩) t8 (.const 12) ∧
    (summary.writes[0]'(by rw [summary_writes_len]; decide)).elem = { view := 0, indices := [t9, t12] } ∧
    (summary.writes[1]'(by rw [summary_writes_len]; decide)).elem = { view := 0, indices := [t9, t20] } ∧
    (summary.writes[2]'(by rw [summary_writes_len]; decide)).elem = { view := 0, indices := [t9, t24] } ∧
    (summary.writes[3]'(by rw [summary_writes_len]; decide)).elem = { view := 0, indices := [t9, t28] } := by
  refine ⟨fun j => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  fin_cases j <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem load_of_paramFits {L : Launch ℝ} {off : Nat} {w : Width}
    (h : ParamFits L off w) : L.param.load off w = some (.int (paramInt L off w)) := by
  rcases Option.isSome_iff_exists.mp h with ⟨z, hz⟩
  have hl := load_of_intAt? hz
  have hp : paramInt L off w = z := by simp [paramInt, Mem.intAt?, hz]
  rwa [hp]

private structure EnvAgrees (L : Launch ℝ) (cid : Dim3) (t : Nat) (env : Var → Option (Val ℝ)) where
  hcx    : env (.sreg .ctaidX) = some (.int cid.x)
  hcy    : env (.sreg .ctaidY) = some (.int cid.y)
  htid   : env .tid = some (.int t)
  hparam : ∀ off w, env (.param off w) = L.param.load off w

private theorem EnvAgrees.ctaidX {L : Launch ℝ} {M : Mem ℝ} {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)}
    (he : EnvAgrees L cid t env) : evalInt env M (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.hcx]

private theorem EnvAgrees.ctaidY {L : Launch ℝ} {M : Mem ℝ} {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)}
    (he : EnvAgrees L cid t env) : evalInt env M (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.hcy]

private theorem EnvAgrees.tid {L : Launch ℝ} {M : Mem ℝ} {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)}
    (he : EnvAgrees L cid t env) : evalInt env M (.var .tid) = some (t : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.htid]

private theorem evalInt_env_param {L : Launch ℝ} {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)}
    (he : EnvAgrees L cid t env) (M : Mem ℝ) {off : Nat} {w : Width} {z : ℤ}
    (h : L.param.load off w = some (.int z)) :
    evalInt env M (.var (.param off w)) = some z := by
  simp [evalInt, SymTerm.evalVal, he.hparam, h]

private theorem envAgrees_cutIterEnv (cuts : CutVal) (L : Launch ℝ) (cid : Dim3) (t : Nat) (iter : Nat) :
    EnvAgrees L cid t (cutIterEnv cuts L cid t none iter) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem indicesAt_2_eq {env : Var → Option (Val ℝ)} {M : Mem ℝ} {v : Nat}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    ViewElem.indicesAt { view := v, indices := [a, b] } env M = some [x, y] := by
  simp [ViewElem.indicesAt, Option.bind_eq_bind, ha, hb]

/-! ## 2. Launch Precondition Extraction & Core `SymTerm` Evaluation -/

/-- Host layout facts shared by both aligned (`memSpec`) and unaligned-slice (`#518`) launches. -/
private structure CorePreFacts (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) where
  hntid_eq  : L.ntid = some ⟨512, 1, 1⟩
  hny_lt    : L.nctaid.y < 65536
  hload_sf  : L.param.load 0 .w64 = some (.int (paramInt L 0 .w64))
  hsf_0     : 0 ≤ paramInt L 0 .w64
  hsf_lt    : paramInt L 0 .w64 < 2 ^ 64
  hload_out : L.param.load 8 .w64 = some (.int (paramInt L 8 .w64))
  hout_0    : 0 ≤ paramInt L 8 .w64
  hout_lt   : paramInt L 8 .w64 < 2 ^ 64
  hload_mn  : L.param.load 24 .w32 = some (.int (paramInt L 24 .w32))
  hmn_eq    : paramInt L 24 .w32 = (sz.MN : ℤ)
  hmn_mod4  : sz.MN % 4 = 0
  hmn_lt    : sz.MN < 2147483648
  hload_sfk : L.param.load 28 .w32 = some (.int (paramInt L 28 .w32))
  hsfk_eq   : paramInt L 28 .w32 = (sz.SFK : ℤ)
  hsfk_lt   : sz.SFK < 2147483648
  hload_psk : L.param.load 32 .w32 = some (.int (paramInt L 32 .w32))
  hpsk_eq   : paramInt L 32 .w32 = (((sz.SFK + 3) / 4 : ℕ) : ℤ)
  hgx_eq    : L.nctaid.x = (sz.MN + 127) / 128
  hgy_eq    : L.nctaid.y = ((sz.SFK + 3) / 4 + 15) / 16
  hgz_eq    : L.nctaid.z = 1

private structure PreFacts (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) extends CorePreFacts L M₀ sz where
  hsf_align  : paramInt L 0 .w64 % 16 = 0
  hout_align : paramInt L 8 .w64 % 16 = 0

private theorem extract_pre {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  have hp_mem : ∀ p ∈ summary.params, ParamFits L p.1 p.2 ∧ 0 ≤ paramInt L p.1 p.2 ∧ paramInt L p.1 p.2 < 2 ^ p.2.bits := by
    intro p hp
    rcases hL.2.2.2.2.2 p hp with h | ⟨hni, _⟩
    · exact h
    · rw [summary_params_eq] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hni (by decide)
  have hp0  := hp_mem (0, .w64) (by rw [summary_params_eq]; simp)
  have hp8  := hp_mem (8, .w64) (by rw [summary_params_eq]; simp)
  have hp24 := hp_mem (24, .w32) (by rw [summary_params_eq]; simp)
  have hp28 := hp_mem (28, .w32) (by rw [summary_params_eq]; simp)
  have hp32 := hp_mem (32, .w32) (by rw [summary_params_eq]; simp)
  have hload_sf  := load_of_paramFits hp0.1
  have hload_out := load_of_paramFits hp8.1
  have hload_mn  := load_of_paramFits hp24.1
  have hload_sfk := load_of_paramFits hp28.1
  have hload_psk := load_of_paramFits hp32.1
  have hint_sf  : L.param.intAt? 0  .w64 = some (paramInt L 0  .w64) := by simp [Mem.intAt?, MemRead.intAt?, hload_sf]
  have hint_out : L.param.intAt? 8  .w64 = some (paramInt L 8  .w64) := by simp [Mem.intAt?, MemRead.intAt?, hload_out]
  have hint_mn  : L.param.intAt? 24 .w32 = some (paramInt L 24 .w32) := by simp [Mem.intAt?, MemRead.intAt?, hload_mn]
  have hint_sfk : L.param.intAt? 28 .w32 = some (paramInt L 28 .w32) := by simp [Mem.intAt?, MemRead.intAt?, hload_sfk]
  have hint_psk : L.param.intAt? 32 .w32 = some (paramInt L 32 .w32) := by simp [Mem.intAt?, MemRead.intAt?, hload_psk]
  have hmn_mod4 : sz.MN % 4 = 0 := hpre.1.1
  have hitems := hpre.2
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, pack_fp32_into_ue8m0_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hitems
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hitems
  obtain ⟨_, hsfk_item, hmn_item, hpsk_item, hbounds, hgrid_item, _⟩ := hitems
  have hsfk_eq : paramInt L 28 .w32 = (sz.SFK : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_sfk] at hsfk_item
    exact hsfk_item
  have hmn_eq : paramInt L 24 .w32 = (sz.MN : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn] at hmn_item
    exact hmn_item
  have hpsk_eq : paramInt L 32 .w32 = (((sz.SFK + 3) / 4 : ℕ) : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_psk, hint_sfk] at hpsk_item
    rw [hsfk_eq] at hpsk_item
    have hnn : (0 : ℤ) ≤ (sz.SFK : ℤ) + 3 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn] at hpsk_item
    omega
  have hb : paramInt L 0 .w64 % 16 = 0 ∧ paramInt L 8 .w64 % 16 = 0 ∧ sz.MN < 2147483648 ∧ sz.SFK < 2147483648 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hint_sf, hint_out, hint_mn, hint_sfk] at hbounds
    rw [hmn_eq, hsfk_eq] at hbounds
    exact ⟨Int.emod_eq_zero_of_dvd hbounds.1, Int.emod_eq_zero_of_dvd hbounds.2.1,
      by omega, by omega⟩
  have hgrid : L.nctaid.x = (sz.MN + 127) / 128 ∧ L.nctaid.y = ((sz.SFK + 3) / 4 + 15) / 16 ∧ L.nctaid.z = 1 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn, hint_psk] at hgrid_item
    rw [hmn_eq, hpsk_eq] at hgrid_item
    have h1 : ((sz.MN : ℤ) + 128 - 1).tdiv 128 = (((sz.MN + 127) / 128 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    have h2 : ((((sz.SFK + 3) / 4 : ℕ) : ℤ) + 16 - 1).tdiv 16 = ((((sz.SFK + 3) / 4 + 15) / 16 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [h1, h2] at hgrid_item
    omega
  exact ⟨⟨hL.1, hL.2.2.2.1, hload_sf, hp0.2.1, hp0.2.2, hload_out, hp8.2.1, hp8.2.2,
    hload_mn, hmn_eq, hmn_mod4, hb.2.2.1, hload_sfk, hsfk_eq, hb.2.2.2, hload_psk, hpsk_eq,
    hgrid.1, hgrid.2.1, hgrid.2.2⟩, hb.1, hb.2.1⟩

private structure CoreEval {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val ℝ)} (F : CorePreFacts L M₀ sz) (he : EnvAgrees L cid t env)
    (hgrid : InGrid L 512 cid t) where
  ht0  : evalInt env M₀ t0  = some ((t / 32 : ℕ) : ℤ)
  ht1  : evalInt env M₀ t1  = some ((cid.y * 16 : ℕ) : ℤ)
  ht2  : evalInt env M₀ t2  = some ((t % 32 : ℕ) : ℤ)
  ht3  : evalInt env M₀ t3  = some ((cid.x * 128 : ℕ) : ℤ)
  ht4  : HoldsIn env M₀ t4 ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN)
  ht5  : evalInt env M₀ t5  = some ((cid.y * 16 + t / 32 : ℕ) : ℤ)
  ht8  : evalInt env M₀ t8  = some ((paramInt L 8 .w64 + ((cid.y * 16 + t / 32) * sz.MN + cid.x * 128 + (t % 32) * 4 : ℕ) * 4) % 2 ^ 64)
  ht9  : evalInt env M₀ t9  = some ((cid.y * 16 + t / 32 : ℕ) : ℤ)
  ht12 : evalInt env M₀ t12 = some ((cid.x * 128 + (t % 32) * 4 : ℕ) : ℤ)
  ht20 : evalInt env M₀ t20 = some ((cid.x * 128 + (t % 32) * 4 + 1 : ℕ) : ℤ)
  ht24 : evalInt env M₀ t24 = some ((cid.x * 128 + (t % 32) * 4 + 2 : ℕ) : ℤ)
  ht28 : evalInt env M₀ t28 = some ((cid.x * 128 + (t % 32) * 4 + 3 : ℕ) : ℤ)
  ht32 : evalInt env M₀ t32 = some ((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ)
  ht33 : HoldsIn env M₀ t33 ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) < sz.SFK)
  ht40 : HoldsIn env M₀ t40 ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) + 1 < sz.SFK)
  ht44 : HoldsIn env M₀ t44 ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) + 2 < sz.SFK)
  ht48 : HoldsIn env M₀ t48 ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) + 3 < sz.SFK)
  ht36 : evalInt env M₀ t36 = some ((paramInt L 0 .w64 + ((t % 32) * 4 : ℕ) * 4 + ((((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64)
  ht42 : evalInt env M₀ t42 = some ((paramInt L 0 .w64 + ((t % 32) * 4 : ℕ) * 4 + ((((4 * (cid.y * 16 + t / 32) + 1 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64)
  ht46 : evalInt env M₀ t46 = some ((paramInt L 0 .w64 + ((t % 32) * 4 : ℕ) * 4 + ((((4 * (cid.y * 16 + t / 32) + 2 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64)
  ht49 : evalInt env M₀ t49 = some ((paramInt L 0 .w64 + ((t % 32) * 4 : ℕ) * 4 + ((((4 * (cid.y * 16 + t / 32) + 3 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64)
  ht39 : evalInt env M₀ t39 = some ((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ)
  ht43 : evalInt env M₀ t43 = some ((4 * (cid.y * 16 + t / 32) + 1 : ℕ) : ℤ)
  ht47 : evalInt env M₀ t47 = some ((4 * (cid.y * 16 + t / 32) + 2 : ℕ) : ℤ)
  ht50 : evalInt env M₀ t50 = some ((4 * (cid.y * 16 + t / 32) + 3 : ℕ) : ℤ)

private theorem eval_core {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val ℝ)} (F : CorePreFacts L M₀ sz) (he : EnvAgrees L cid t env)
    (hgrid : InGrid L 512 cid t) : CoreEval F he hgrid := by
  have hcx_lt : cid.x < (sz.MN + 127) / 128 := F.hgx_eq ▸ hgrid.1
  have hcy_lt_g : cid.y < ((sz.SFK + 3) / 4 + 15) / 16 := F.hgy_eq ▸ hgrid.2.1
  have hcy_lt : cid.y < 65536 := lt_trans hgrid.2.1 F.hny_lt
  have ht_lt : t < 512 := hgrid.2.2.2
  have hcx_b : cid.x * 128 < sz.MN := by omega
  have hcy_b : cid.y * 16 < (sz.SFK + 3) / 4 := by omega
  have hmn_lt := F.hmn_lt
  have hsfk_lt := F.hsfk_lt
  have hmn_mod4 := F.hmn_mod4
  set psk := (sz.SFK + 3) / 4
  have hcx_v  : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := he.ctaidX
  have hcy_v  : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := he.ctaidY
  have htid_v : evalInt env M₀ (.var .tid) = some (t : ℤ) := he.tid
  have hsf_v  : evalInt env M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) := evalInt_env_param he M₀ F.hload_sf
  have hout_v : evalInt env M₀ (.var (.param 8 .w64)) = some (paramInt L 8 .w64) := evalInt_env_param he M₀ F.hload_out
  have hmn_v  : evalInt env M₀ (.var (.param 24 .w32)) = some (sz.MN : ℤ) := by rw [evalInt_env_param he M₀ F.hload_mn, F.hmn_eq]
  have hsfk_v : evalInt env M₀ (.var (.param 28 .w32)) = some (sz.SFK : ℤ) := by rw [evalInt_env_param he M₀ F.hload_sfk, F.hsfk_eq]
  have hpsk_v : evalInt env M₀ (.var (.param 32 .w32)) = some (psk : ℤ) := by rw [evalInt_env_param he M₀ F.hload_psk, F.hpsk_eq]
  have ht0 : evalInt env M₀ t0 = some ((t / 32 : ℕ) : ℤ) := by
    unfold t0; rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, evalInt_shr32_u (by decide) htid_v]; congr 1; omega
  have ht1 : evalInt env M₀ t1 = some ((cid.y * 16 : ℕ) : ℤ) := by
    unfold t1; rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) hcy_v]; congr 1; push_cast; omega
  have ht2 : evalInt env M₀ t2 = some ((t % 32 : ℕ) : ℤ) := by
    unfold t2; simpa using evalInt_rem_u32 htid_v (by omega) (by decide) (by decide)
  have ht3 : evalInt env M₀ t3 = some ((cid.x * 128 : ℕ) : ℤ) := by
    unfold t3; rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) hcx_v]; congr 1; push_cast; omega
  have ht4_ev : evalInt env M₀ t4 =
      some (if cid.y * 16 + t / 32 < psk ∧ cid.x * 128 + (t % 32) * 4 < sz.MN then 1 else 0) := by
    unfold t4
    have hsub1 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 32 .w32)) t1) = some (((psk - cid.y * 16 : ℕ) : ℤ)) := by
      rw [evalInt_sub32 hpsk_v ht1]; congr 1; omega
    have hmin1 : evalInt env M₀ (.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 32 .w32)) t1) (.const 16)) =
        some (min ((psk - cid.y * 16 : ℕ) : ℤ) 16) := by
      rw [evalInt_min_u32 hsub1 (evalInt_const env M₀ 16), Int.emod_eq_of_lt (by omega) (by omega)]
    have hge1 := evalInt_setp_u (c := .ge) (w := .w32) ht0 hmin1
    have hp1 := evalInt_pnot hge1
    have hsub2 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 24 .w32)) t3) = some (((sz.MN - cid.x * 128 : ℕ) : ℤ)) := by
      rw [evalInt_sub32 hmn_v ht3]; congr 1; omega
    have hmin2 : evalInt env M₀ (.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 24 .w32)) t3) (.const 128)) =
        some (min ((sz.MN - cid.x * 128 : ℕ) : ℤ) 128) := by
      rw [evalInt_min_u32 hsub2 (evalInt_const env M₀ 128), Int.emod_eq_of_lt (by omega) (by omega)]
    have hshr2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 24 .w32)) t3) (.const 128)) (.const 2)) =
        some (min ((sz.MN - cid.x * 128 : ℕ) : ℤ) 128 / 4) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, evalInt_shr32_u (by decide) hmin2]
      congr 1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; norm_num
    have hge2 := evalInt_setp_u (c := .ge) (w := .w32) ht2 hshr2
    have hp2 := evalInt_pnot hge2
    rw [evalInt_pbin_and hp1 hp2]
    congr 1
    have h1 : (Cmp.ge.eval ((t / 32 : ℕ) : ℤ) (min ((psk - cid.y * 16 : ℕ) : ℤ) 16) = true) ↔
        ¬ (cid.y * 16 + t / 32 < psk) := by simp only [Cmp.eval, decide_eq_true_eq]; omega
    have h2 : (Cmp.ge.eval ((t % 32 : ℕ) : ℤ) (min ((sz.MN - cid.x * 128 : ℕ) : ℤ) 128 / 4) = true) ↔
        ¬ (cid.x * 128 + (t % 32) * 4 < sz.MN) := by simp only [Cmp.eval, decide_eq_true_eq]; omega
    by_cases hA : cid.y * 16 + t / 32 < psk <;> by_cases hB : cid.x * 128 + (t % 32) * 4 < sz.MN <;>
      (simp only [h1, h2, hA, hB]; decide)
  have ht4 : HoldsIn env M₀ t4 ↔ (cid.y * 16 + t / 32 < psk ∧ cid.x * 128 + (t % 32) * 4 < sz.MN) := by
    rw [holdsIn_iff_evalInt ht4_ev]; split_ifs <;> omega
  have ht5 : evalInt env M₀ t5 = some ((cid.y * 16 + t / 32 : ℕ) : ℤ) := by
    unfold t5; rw [evalInt_add32 ht1 ht0]; congr 1; push_cast; omega
  have ht6 : evalInt env M₀ t6 = some ((cid.x * 128 : ℕ) : ℤ) := evalInt_cvt_u32_u64 ht3 (by omega) (by omega)
  have ht7 : evalInt env M₀ t7 = some ((t % 32 : ℕ) : ℤ) := evalInt_cvt_u32_u64 ht2 (by omega) (by omega)
  have ht8 : evalInt env M₀ t8 = some ((paramInt L 8 .w64 + ((cid.y * 16 + t / 32) * sz.MN + cid.x * 128 + (t % 32) * 4 : ℕ) * 4) % 2 ^ 64) := by
    unfold t8
    have hmw := evalInt_mulWide_u32 hmn_v ht5 (by omega) (by omega) (by omega) (by omega)
    have ha1 := evalInt_add64 (bas := .s) hmw ht6
    have hsh1 := evalInt_shl64 (bas := .b) (k := 2) (by decide) ha1
    have ha2 := evalInt_add64 (bas := .s) hout_v hsh1
    have hsh2 := evalInt_shl64 (bas := .b) (k := 4) (by decide) ht7
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, evalInt_add64 (bas := .s) ha2 hsh2]
    congr 1
    have hstep1 : (((sz.MN : ℤ) * ((cid.y * 16 + t / 32 : ℕ) : ℤ) + ((cid.x * 128 : ℕ) : ℤ)) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64 =
        (((sz.MN : ℤ) * ((cid.y * 16 + t / 32 : ℕ) : ℤ) + ((cid.x * 128 : ℕ) : ℤ)) * 4) % 2 ^ 64 := by
      rw [mul_emod_left]; norm_num
    rw [hstep1]
    have hstep2 : (paramInt L 8 .w64 + (((sz.MN : ℤ) * ((cid.y * 16 + t / 32 : ℕ) : ℤ) + ((cid.x * 128 : ℕ) : ℤ)) * 4) % 2 ^ 64) % 2 ^ 64 =
        (paramInt L 8 .w64 + ((sz.MN : ℤ) * ((cid.y * 16 + t / 32 : ℕ) : ℤ) + ((cid.x * 128 : ℕ) : ℤ)) * 4) % 2 ^ 64 := by
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    rw [hstep2]
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  have ht9 : evalInt env M₀ t9 = some ((cid.y * 16 + t / 32 : ℕ) : ℤ) := evalInt_cvt_u32_u64 ht5 (by omega) (by omega)
  have ht10 : evalInt env M₀ t10 = some ((cid.x * 128 : ℕ) : ℤ) := by
    unfold t10; rw [evalInt_mulLo64 hcx_v (evalInt_const env M₀ 128)]; congr 1; push_cast; omega
  have ht11 : evalInt env M₀ t11 = some (((t % 32) * 4 : ℕ) : ℤ) := by
    unfold t11; rw [evalInt_mulLo64 ht7 (evalInt_const env M₀ 4)]; congr 1; push_cast; omega
  have ht12 : evalInt env M₀ t12 = some ((cid.x * 128 + (t % 32) * 4 : ℕ) : ℤ) := by
    unfold t12; rw [evalInt_add64 ht10 ht11]; congr 1; push_cast; omega
  have ht20 : evalInt env M₀ t20 = some ((cid.x * 128 + (t % 32) * 4 + 1 : ℕ) : ℤ) := by
    unfold t20
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 1) ht10
    rw [evalInt_add64 ha ht11]; congr 1
    have hm : (1 + ((cid.x * 128 : ℕ) : ℤ)) % 2 ^ 64 = 1 + ((cid.x * 128 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  have ht24 : evalInt env M₀ t24 = some ((cid.x * 128 + (t % 32) * 4 + 2 : ℕ) : ℤ) := by
    unfold t24
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 2) ht10
    rw [evalInt_add64 ha ht11]; congr 1
    have hm : (2 + ((cid.x * 128 : ℕ) : ℤ)) % 2 ^ 64 = 2 + ((cid.x * 128 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  have ht28 : evalInt env M₀ t28 = some ((cid.x * 128 + (t % 32) * 4 + 3 : ℕ) : ℤ) := by
    unfold t28
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 3) ht10
    rw [evalInt_add64 ha ht11]; congr 1
    have hm : (3 + ((cid.x * 128 : ℕ) : ℤ)) % 2 ^ 64 = 3 + ((cid.x * 128 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  have ht32 : evalInt env M₀ t32 = some ((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) := by
    unfold t32; rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) ht5]; congr 1; push_cast; omega
  have mk_guard_r : ∀ (r : Nat) (hr : r < 4) (kTerm : SymTerm),
      evalInt env M₀ kTerm = some ((4 * (cid.y * 16 + t / 32) + r : ℕ) : ℤ) →
      (HoldsIn env M₀ (.app2 (.pbin .and) t4 (.app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) kTerm (.var (.param 28 .w32))))) ↔
        (cid.y * 16 + t / 32 < psk ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) + r < sz.SFK)) := by
    intro r hr kTerm hk_ev
    have hge := evalInt_setp_u (c := .ge) (w := .w32) hk_ev hsfk_v
    have hpn := evalInt_pnot hge
    have hand := evalInt_pbin_and ht4_ev hpn
    rw [holdsIn_iff_evalInt hand]
    have hB_iff : (Cmp.ge.eval ((4 * (cid.y * 16 + t / 32) + r : ℕ) : ℤ) (sz.SFK : ℤ) = true) ↔
        ¬ (4 * (cid.y * 16 + t / 32) + r < sz.SFK) := by simp only [Cmp.eval, decide_eq_true_eq]; omega
    by_cases hA1 : cid.y * 16 + t / 32 < psk <;>
      by_cases hA2 : cid.x * 128 + (t % 32) * 4 < sz.MN <;>
      by_cases hB : 4 * (cid.y * 16 + t / 32) + r < sz.SFK <;>
      (simp only [hB_iff, hA1, hA2, hB]; decide)
  have ht33 : HoldsIn env M₀ t33 ↔ _ := mk_guard_r 0 (by decide) t32 (by simpa using ht32)
  have ht40 : HoldsIn env M₀ t40 ↔ _ := mk_guard_r 1 (by decide) (.app2 (.ibin .add ⟨.s, .w32⟩) t32 (.const 1)) (by
    rw [evalInt_add32 ht32 (evalInt_const env M₀ 1)]; congr 1; push_cast; omega)
  have ht44 : HoldsIn env M₀ t44 ↔ _ := mk_guard_r 2 (by decide) (.app2 (.ibin .add ⟨.s, .w32⟩) t32 (.const 2)) (by
    rw [evalInt_add32 ht32 (evalInt_const env M₀ 2)]; congr 1; push_cast; omega)
  have ht48 : HoldsIn env M₀ t48 ↔ _ := mk_guard_r 3 (by decide) (.app2 (.ibin .add ⟨.s, .w32⟩) t32 (.const 3)) (by
    rw [evalInt_add32 ht32 (evalInt_const env M₀ 3)]; congr 1; push_cast; omega)
  have ht34 : evalInt env M₀ t34 = some ((paramInt L 0 .w64 + ((t % 32) * 4 : ℕ) * 4) % 2 ^ 64) := by
    unfold t34
    have hmw := evalInt_mulWide_u32 ht2 (evalInt_const env M₀ 16) (by omega) (by omega) (by decide) (by decide)
    rw [evalInt_add64 hsf_v hmw]; congr 1; congr 1; push_cast; ring
  have ht35 : evalInt env M₀ t35 = some ((((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32) := by
    unfold t35
    exact evalInt_mulLo32 ht32 hmn_v
  have ht41 : evalInt env M₀ t41 = some ((((4 * (cid.y * 16 + t / 32) + 1 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32) := by
    unfold t41
    rw [evalInt_add32 ht35 hmn_v]
    congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  have ht45 : evalInt env M₀ t45 = some ((((4 * (cid.y * 16 + t / 32) + 2 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32) := by
    unfold t45
    rw [evalInt_add32 ht41 hmn_v]
    congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  have ht45_p : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t45 (.var (.param 24 .w32))) =
      some ((((4 * (cid.y * 16 + t / 32) + 3 : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32) := by
    rw [evalInt_add32 ht45 hmn_v]
    congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  have mk_raddr : ∀ (mulTerm : SymTerm) (v : ℤ),
      evalInt env M₀ mulTerm = some (v % 2 ^ 32) →
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t34 (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) mulTerm) t6) (.const 2))) =
        some ((paramInt L 0 .w64 + ((t % 32) * 4 : ℕ) * 4 + (v % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64) := by
    intro mulTerm v hm_ev
    have hc := evalInt_cvt_u32_u64 hm_ev (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
    have ha := evalInt_add64 (bas := .s) hc ht6
    have hsh := evalInt_shl64 (bas := .b) (k := 2) (by decide) ha
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, evalInt_add64 (bas := .s) ht34 hsh]
    congr 1
    have h1 : ((v % 2 ^ 32 + ((cid.x * 128 : ℕ) : ℤ)) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64 =
        ((v % 2 ^ 32 + ((cid.x * 128 : ℕ) : ℤ)) * 4) % 2 ^ 64 := by
      rw [mul_emod_left]; norm_num
    rw [h1, ← Int.add_emod]; rfl
  have ht36 := mk_raddr t35 _ ht35
  have ht42 := mk_raddr t41 _ ht41
  have ht46 := mk_raddr t45 _ ht45
  have ht49 := mk_raddr _ _ ht45_p
  have ht37 : evalInt env M₀ t37 = some ((cid.y * 64 : ℕ) : ℤ) := by
    unfold t37; rw [evalInt_mulLo64 hcy_v (evalInt_const env M₀ 64)]; congr 1; push_cast; omega
  have ht38 : evalInt env M₀ t38 = some (((t / 32) * 4 : ℕ) : ℤ) := by
    unfold t38
    have hc := evalInt_cvt_u32_u64 ht0 (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 4)]; congr 1; push_cast; omega
  have ht39 : evalInt env M₀ t39 = some ((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) := by
    unfold t39; rw [evalInt_add64 ht37 ht38]; congr 1; push_cast; omega
  have ht43 : evalInt env M₀ t43 = some ((4 * (cid.y * 16 + t / 32) + 1 : ℕ) : ℤ) := by
    unfold t43
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 1) ht37
    rw [evalInt_add64 ha ht38]; congr 1
    have hm : (1 + ((cid.y * 64 : ℕ) : ℤ)) % 2 ^ 64 = 1 + ((cid.y * 64 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  have ht47 : evalInt env M₀ t47 = some ((4 * (cid.y * 16 + t / 32) + 2 : ℕ) : ℤ) := by
    unfold t47
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 2) ht37
    rw [evalInt_add64 ha ht38]; congr 1
    have hm : (2 + ((cid.y * 64 : ℕ) : ℤ)) % 2 ^ 64 = 2 + ((cid.y * 64 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  have ht50 : evalInt env M₀ t50 = some ((4 * (cid.y * 16 + t / 32) + 3 : ℕ) : ℤ) := by
    unfold t50
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 3) ht37
    rw [evalInt_add64 ha ht38]; congr 1
    have hm : (3 + ((cid.y * 64 : ℕ) : ℤ)) % 2 ^ 64 = 3 + ((cid.y * 64 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  exact ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht8, ht9, ht12, ht20, ht24, ht28, ht32, ht33, ht40, ht44, ht48,
    ht36, ht42, ht46, ht49, ht39, ht43, ht47, ht50⟩

private theorem eval_input_sf_addr {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    (F : CorePreFacts L M₀ sz) :
    ∀ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout →
    ∃ (view : TensorLayout _), layout.inputs[0]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ k m : ℤ, view.shape.InShape [k, m] ↔ (0 ≤ k ∧ k < sz.SFK) ∧ (0 ≤ m ∧ m < sz.MN)) ∧
      (∀ (e : view.shape.Index) (k m : ℤ), e.toInts = [k, m] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 0 .w64 + (k * (sz.MN : ℤ) + m) * 4) (.float .fp32))) := by
  intro layout hlay
  dsimp only [MemSpec.of, memSpec, pack_fp32_into_ue8m0_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro k m
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.InShape, exists_prop, and_true]
  · intro e k m he
    rcases e with ⟨⟨k', hk⟩, ⟨m', hm⟩, ⟨⟩⟩
    simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    have hsf_i : L.param.intAt? 0 .w64 = some (paramInt L 0 .w64) := by simp [Mem.intAt?, MemRead.intAt?, F.hload_sf]
    have hmn_i : L.param.intAt? 24 .w32 = some (paramInt L 24 .w32) := by simp [Mem.intAt?, MemRead.intAt?, F.hload_mn]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hsf_i, hmn_i, F.hmn_eq]

/-! ## 3. Layer 1 — Unconditional Cuts & Packed Output Properties -/

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := ℝ)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_cutLines_eq] at hcl; cases hcl

/-- Unconditional landing of all 4 packed `uint32` output word stores (site 179) onto the spec's
packed cell address `out + (pk * MN + m) * 4` (`0 ≤ pk < (SFK+3)/4`, `0 ≤ m < MN`). -/
theorem writes_land_packed :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ (j : Fin 4) (cid : Dim3) (t : Nat), InGrid L summary.ntid cid t →
        let w := summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)
        HoldsIn (cutIterEnv cuts L cid t none 0) M₀ w.guard →
        ∃ (pk m : Nat), pk < (sz.SFK + 3) / 4 ∧ m < sz.MN ∧
          w.elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ = some [(pk : ℤ), (m : ℤ)] ∧
          evalInt (cutIterEnv cuts L cid t none 0) M₀ w.addr =
            some ((paramInt L 8 .w64 + (pk * sz.MN + m : ℕ) * 4) % 2 ^ 64) := by
  intro L M₀ sz s i cuts hL _ _ hpre j cid t hgrid w hgd
  have F := extract_pre hL hpre
  have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t 0
  have C := eval_core F.toCorePreFacts he hgrid512
  obtain ⟨hf, ha0, ha1, ha2, ha3, he0, he1, he2, he3⟩ := summary_writes_fields
  have hgd4 : HoldsIn env M₀ t4 := by dsimp only [w] at hgd; rw [(hf j).2.1] at hgd; exact hgd
  obtain ⟨hpk_lt, hm0_lt⟩ := C.ht4.mp hgd4
  have hmn_mod4 := F.hmn_mod4
  refine ⟨cid.y * 16 + t / 32, cid.x * 128 + (t % 32) * 4 + j.val, hpk_lt, by omega, ?_, ?_⟩
  · dsimp only [w]
    fin_cases j
    · rw [he0]; simpa using indicesAt_2_eq (v := 0) C.ht9 C.ht12
    · rw [he1]; exact indicesAt_2_eq (v := 0) C.ht9 C.ht20
    · rw [he2]; exact indicesAt_2_eq (v := 0) C.ht9 C.ht24
    · rw [he3]; exact indicesAt_2_eq (v := 0) C.ht9 C.ht28
  · dsimp only [w]
    fin_cases j
    · rw [ha0, C.ht8]; congr 1; congr 1; push_cast; ring
    · rw [ha1, evalInt_add64 C.ht8 (evalInt_const env M₀ 4)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
    · rw [ha2, evalInt_add64 C.ht8 (evalInt_const env M₀ 8)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
    · rw [ha3, evalInt_add64 C.ht8 (evalInt_const env M₀ 12)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring

/-- Unconditional uniqueness (`OneWriter`) across all 4 packed output stores (site 179). -/
theorem one_writer_packed :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ (j1 j2 : Fin 4) (cid1 cid2 : Dim3) (t1 t2 : Nat),
        InGrid L summary.ntid cid1 t1 → InGrid L summary.ntid cid2 t2 →
        let w1 := summary.writes[j1.val]'(by rw [summary_writes_len]; exact j1.isLt)
        let w2 := summary.writes[j2.val]'(by rw [summary_writes_len]; exact j2.isLt)
        HoldsIn (cutIterEnv cuts L cid1 t1 none 0) M₀ w1.guard →
        HoldsIn (cutIterEnv cuts L cid2 t2 none 0) M₀ w2.guard →
        ∀ idx1 idx2,
          w1.elem.indicesAt (cutIterEnv cuts L cid1 t1 none 0) M₀ = some idx1 →
          w2.elem.indicesAt (cutIterEnv cuts L cid2 t2 none 0) M₀ = some idx2 →
          idx1 = idx2 →
          j1 = j2 ∧ cid1 = cid2 ∧ t1 = t2 := by
  intro L M₀ sz s i cuts hL hM hSpec hpre j1 j2 cid1 cid2 t1 t2 hg1 hg2 w1 w2 hgd1 hgd2 idx1 idx2 hi1 hi2 heq
  have F := extract_pre hL hpre
  have hg1' : InGrid L 512 cid1 t1 := by rwa [summary_ntid] at hg1
  have hg2' : InGrid L 512 cid2 t2 := by rwa [summary_ntid] at hg2
  obtain ⟨_, _, _, _, _, he0, he1, he2, he3⟩ := summary_writes_fields
  have get_idx : ∀ (j : Fin 4) (cid : Dim3) (t : Nat) (hg : InGrid L 512 cid t) (idx : List ℤ),
      (summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)).elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ = some idx →
      idx = [((cid.y * 16 + t / 32 : ℕ) : ℤ), ((cid.x * 128 + (t % 32) * 4 + j.val : ℕ) : ℤ)] := by
    intro j cid t hg idx hidx
    have C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid t 0) hg
    fin_cases j
    · rw [he0, indicesAt_2_eq (v := 0) C.ht9 C.ht12] at hidx; injection hidx with hidx; simpa using hidx.symm
    · rw [he1, indicesAt_2_eq (v := 0) C.ht9 C.ht20] at hidx; injection hidx with hidx; exact hidx.symm
    · rw [he2, indicesAt_2_eq (v := 0) C.ht9 C.ht24] at hidx; injection hidx with hidx; exact hidx.symm
    · rw [he3, indicesAt_2_eq (v := 0) C.ht9 C.ht28] at hidx; injection hidx with hidx; exact hidx.symm
  have e1 := get_idx j1 cid1 t1 hg1' idx1 hi1
  have e2 := get_idx j2 cid2 t2 hg2' idx2 hi2
  rw [e1, e2] at heq
  simp only [List.cons.injEq, and_true, Nat.cast_inj] at heq
  obtain ⟨hpk, hm⟩ := heq
  have ht1_lt : t1 < 512 := hg1'.2.2.2
  have ht2_lt : t2 < 512 := hg2'.2.2.2
  have hj1_lt : j1.val < 4 := j1.isLt
  have hj2_lt : j2.val < 4 := j2.isLt
  have hcz1 : cid1.z = 0 := by have := F.hgz_eq ▸ hg1'.2.2.1; omega
  have hcz2 : cid2.z = 0 := by have := F.hgz_eq ▸ hg2'.2.2.1; omega
  have hj_eq : j1 = j2 := Fin.ext (by omega)
  have hcid_eq : cid1 = cid2 := by cases cid1; cases cid2; simp_all; omega
  have ht_eq : t1 = t2 := by omega
  exact ⟨hj_eq, hcid_eq, ht_eq⟩

/-- Unconditional surjectivity (`ElementsWritten`) onto every packed `uint32` output word
`(pk, m)` (`pk < (SFK+3)/4, m < MN`) covering every output element `output.out[k, m]`. -/
theorem elements_written_packed :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ (k m : Nat), k < sz.SFK → m < sz.MN →
        ∃ (j : Fin 4) (cid : Dim3) (t : Nat),
          let w := summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)
          InGrid L summary.ntid cid t ∧
          HoldsIn (cutIterEnv cuts L cid t none 0) M₀ w.guard ∧
          w.elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ = some [((k / 4 : ℕ) : ℤ), (m : ℤ)] ∧
          evalInt (cutIterEnv cuts L cid t none 0) M₀ w.addr =
            some ((paramInt L 8 .w64 + ((k / 4) * sz.MN + m : ℕ) * 4) % 2 ^ 64) := by
  intro L M₀ sz s i cuts hL _ _ hpre k m hk hm
  have F := extract_pre hL hpre
  let pk := k / 4
  have hpk_lt : pk < (sz.SFK + 3) / 4 := by omega
  let cid : Dim3 := ⟨m / 128, pk / 16, 0⟩
  let t : Nat := (pk % 16) * 32 + (m % 128) / 4
  let j : Fin 4 := ⟨m % 4, Nat.mod_lt m (by decide)⟩
  have hgrid512 : InGrid L 512 cid t :=
    ⟨by rw [F.hgx_eq]; dsimp only [cid]; omega,
     by rw [F.hgy_eq]; dsimp only [cid, pk]; omega,
     by rw [F.hgz_eq]; exact Nat.zero_lt_one,
     by dsimp only [t]; omega⟩
  have hgrid : InGrid L summary.ntid cid t := by rwa [summary_ntid]
  have C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid t 0) hgrid512
  obtain ⟨hf, ha0, ha1, ha2, ha3, he0, he1, he2, he3⟩ := summary_writes_fields
  have hpk_eq : cid.y * 16 + t / 32 = pk := by dsimp only [cid, t]; omega
  have hm0_eq : cid.x * 128 + (t % 32) * 4 = (m / 4) * 4 := by dsimp only [cid, t]; omega
  have hm_eq : cid.x * 128 + (t % 32) * 4 + j.val = m := by dsimp only [cid, t, j]; omega
  have hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (summary.writes[j.val]'(by rw [summary_writes_len]; exact j.isLt)).guard := by
    rw [(hf j).2.1]; exact C.ht4.mpr ⟨by omega, by omega⟩
  have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  refine ⟨j, cid, t, hgrid, hgd, ?_, ?_⟩
  · rcases hm4 with h0 | h1 | h2 | h3
    · have hj : j = 0 := Fin.ext h0
      rw [hj]; dsimp only [Fin.val_zero]; rw [he0, indicesAt_2_eq (v := 0) C.ht9 C.ht12]
      congr 1; simp only [List.cons.injEq, and_true]; exact ⟨by dsimp only [pk] at hpk_eq; omega, by omega⟩
    · have hj : j = 1 := Fin.ext h1
      rw [hj]; dsimp only [Fin.val_one]; rw [he1, indicesAt_2_eq (v := 0) C.ht9 C.ht20]
      congr 1; simp only [List.cons.injEq, and_true]; exact ⟨by dsimp only [pk] at hpk_eq; omega, by omega⟩
    · have hj : j = 2 := Fin.ext h2
      rw [hj]; dsimp only [Fin.val_two]; rw [he2, indicesAt_2_eq (v := 0) C.ht9 C.ht24]
      congr 1; simp only [List.cons.injEq, and_true]; exact ⟨by dsimp only [pk] at hpk_eq; omega, by omega⟩
    · have hj : j = 3 := Fin.ext h3
      rw [hj]; change (summary.writes[3]'(by rw [summary_writes_len]; decide)).elem.indicesAt _ _ = _
      rw [he3, indicesAt_2_eq (v := 0) C.ht9 C.ht28]
      congr 1; simp only [List.cons.injEq, and_true]; exact ⟨by dsimp only [pk] at hpk_eq; omega, by omega⟩
  · rcases hm4 with h0 | h1 | h2 | h3
    · have hj : j = 0 := Fin.ext h0
      rw [hj]; dsimp only [Fin.val_zero]; rw [ha0, C.ht8]
      congr 1; congr 1; rw [hpk_eq]; dsimp only [pk]; push_cast; omega
    · have hj : j = 1 := Fin.ext h1
      rw [hj]; dsimp only [Fin.val_one]; rw [ha1, evalInt_add64 C.ht8 (evalInt_const _ _ 4)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1
      rw [hpk_eq]; dsimp only [pk]; push_cast; omega
    · have hj : j = 2 := Fin.ext h2
      rw [hj]; dsimp only [Fin.val_two]; rw [ha2, evalInt_add64 C.ht8 (evalInt_const _ _ 8)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1
      rw [hpk_eq]; dsimp only [pk]; push_cast; omega
    · have hj : j = 3 := Fin.ext h3
      rw [hj]; change evalInt _ _ (summary.writes[3]'(by rw [summary_writes_len]; decide)).addr = _
      rw [ha3, evalInt_add64 C.ht8 (evalInt_const _ _ 12)]
      congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1
      rw [hpk_eq]; dsimp only [pk]; push_cast; omega

/-! ## 4. Layer 2 — Exact Safe Domain `SafeFromIssue490` & Conditional `ReadEventsLand` -/

/-- Exact arithmetic precondition avoiding the 32-bit `mulLo_s32` overflow in `smxx_layout.cuh:257`
(DeepGEMM Issue #490): `SFK * MN ≤ 2^32`. -/
def SafeFromIssue490 (sz : Sizes) : Prop :=
  (sz.SFK : ℤ) * (sz.MN : ℤ) ≤ 2 ^ 32

theorem read_events_land_under_safe490 :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      SafeFromIssue490 sz →
      ∀ r ∈ summary.reads, summary.ReadEventLands (memSpec (𝕜 := ℝ)) L M₀ sz s i cuts r := by
  intro L M₀ sz s i cuts hL _ _ hpre _ hsafe r hr
  have F := extract_pre hL hpre
  rw [summary_reads_eq] at hr
  have prove_read : ∀ (siteId rowOff laneOff : Nat) (hrow : rowOff < 4) (hlane : laneOff < 4)
      (gTerm aTerm kTerm mTerm : SymTerm),
      (∀ {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)} (he : EnvAgrees L cid t env) (hgrid : InGrid L 512 cid t),
        (HoldsIn env M₀ gTerm ↔ (cid.y * 16 + t / 32 < (sz.SFK + 3) / 4 ∧ cid.x * 128 + (t % 32) * 4 < sz.MN ∧ 4 * (cid.y * 16 + t / 32) + rowOff < sz.SFK)) ∧
        evalInt env M₀ kTerm = some ((4 * (cid.y * 16 + t / 32) + rowOff : ℕ) : ℤ) ∧
        evalInt env M₀ mTerm = some ((cid.x * 128 + (t % 32) * 4 + laneOff : ℕ) : ℤ) ∧
        evalInt env M₀ aTerm = some ((paramInt L 0 .w64 + ((t % 32) * 4 + laneOff : ℕ) * 4 + ((((4 * (cid.y * 16 + t / 32) + rowOff : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32 + (cid.x * 128 : ℕ)) * 4) % 2 ^ 64)) →
      summary.ReadEventLands (memSpec (𝕜 := ℝ)) L M₀ sz s i cuts
        { site := siteId, guard := gTerm, addr := aTerm, bytes := 4, loop := none,
          lift := .elems { view := 0, indices := [kTerm, mTerm] } 1, cells := [] } := by
    intro siteId rowOff laneOff hrow hlane gTerm aTerm kTerm mTerm hev cid t hgrid
    have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    subst hiter
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t 0
    obtain ⟨hgd_iff, hk_ev, hm_ev, ha_ev⟩ := hev he hgrid512
    obtain ⟨_, hm0_lt, hk_lt⟩ := hgd_iff.mp hgd
    have hidx := indicesAt_2_eq (v := 0) hk_ev hm_ev
    obtain ⟨view, hv0, f_layout, hfl, hinSh, hptr⟩ := eval_input_sf_addr F.toCorePreFacts layout hlay
    refine ⟨view, hv0, f_layout, hfl, _, hidx, _, ha_ev, by decide, ?_⟩
    intro k hk; obtain rfl : k = 0 := by omega
    have hmn_mod4 := F.hmn_mod4
    have hin : view.shape.InShape (bumpLast [((4 * (cid.y * 16 + t / 32) + rowOff : ℕ) : ℤ), ((cid.x * 128 + (t % 32) * 4 + laneOff : ℕ) : ℤ)] 0) := by
      simp only [bumpLast, Nat.cast_zero, add_zero]
      exact (hinSh _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    refine ⟨Or.inr hin, fun e he_eq => ?_⟩
    simp only [bumpLast, Nat.cast_zero, add_zero] at he_eq
    refine ⟨_, _, .w32, hptr e _ _ he_eq, rfl, rfl, ?_, Or.inl rfl⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have hno_wrap : ((4 * (cid.y * 16 + t / 32) + rowOff : ℕ) : ℤ) * (sz.MN : ℤ) < 2 ^ 32 := by
      have hsfk_safe : (sz.SFK : ℤ) * (sz.MN : ℤ) ≤ 2 ^ 32 := hsafe
      have hk_ltZ : ((4 * (cid.y * 16 + t / 32) + rowOff : ℕ) : ℤ) + 1 ≤ (sz.SFK : ℤ) := by omega
      have hmn_pos : (1 : ℤ) ≤ (sz.MN : ℤ) := by omega
      nlinarith
    rw [Int.emod_eq_of_lt (by positivity) hno_wrap]
    congr 1; push_cast; ring
  have add_off : ∀ (a : SymTerm) (v c : ℤ) (env : Var → Option (Val ℝ)),
      evalInt env M₀ a = some (v % 2 ^ 64) →
      evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) a (.const c)) = some ((v + c) % 2 ^ 64) := by
    intro a v c env ha
    rw [evalInt_add64 ha (evalInt_const env M₀ c)]
    congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prove_read 47 0 0 (by decide) (by decide) t33 t36 t39 t12 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨by simpa using C.ht33, by simpa using C.ht39, by simpa using C.ht12, by simpa using C.ht36⟩)
  · exact prove_read 47 0 1 (by decide) (by decide) t33 _ t39 t20 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨by simpa using C.ht33, by simpa using C.ht39, C.ht20, by rw [add_off _ _ 4 _ C.ht36]; congr 1; congr 1; simp only [add_zero]; push_cast; ring⟩)
  · exact prove_read 47 0 2 (by decide) (by decide) t33 _ t39 t24 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨by simpa using C.ht33, by simpa using C.ht39, C.ht24, by rw [add_off _ _ 8 _ C.ht36]; congr 1; congr 1; simp only [add_zero]; push_cast; ring⟩)
  · exact prove_read 47 0 3 (by decide) (by decide) t33 _ t39 t28 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨by simpa using C.ht33, by simpa using C.ht39, C.ht28, by rw [add_off _ _ 12 _ C.ht36]; congr 1; congr 1; simp only [add_zero]; push_cast; ring⟩)
  · exact prove_read 75 1 0 (by decide) (by decide) t40 t42 t43 t12 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht40, C.ht43, by simpa using C.ht12, by simpa using C.ht42⟩)
  · exact prove_read 75 1 1 (by decide) (by decide) t40 _ t43 t20 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht40, C.ht43, C.ht20, by rw [add_off _ _ 4 _ C.ht42]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 75 1 2 (by decide) (by decide) t40 _ t43 t24 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht40, C.ht43, C.ht24, by rw [add_off _ _ 8 _ C.ht42]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 75 1 3 (by decide) (by decide) t40 _ t43 t28 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht40, C.ht43, C.ht28, by rw [add_off _ _ 12 _ C.ht42]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 103 2 0 (by decide) (by decide) t44 t46 t47 t12 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht44, C.ht47, by simpa using C.ht12, by simpa using C.ht46⟩)
  · exact prove_read 103 2 1 (by decide) (by decide) t44 _ t47 t20 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht44, C.ht47, C.ht20, by rw [add_off _ _ 4 _ C.ht46]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 103 2 2 (by decide) (by decide) t44 _ t47 t24 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht44, C.ht47, C.ht24, by rw [add_off _ _ 8 _ C.ht46]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 103 2 3 (by decide) (by decide) t44 _ t47 t28 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht44, C.ht47, C.ht28, by rw [add_off _ _ 12 _ C.ht46]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 132 3 0 (by decide) (by decide) t48 t49 t50 t12 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht48, C.ht50, by simpa using C.ht12, by simpa using C.ht49⟩)
  · exact prove_read 132 3 1 (by decide) (by decide) t48 _ t50 t20 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht48, C.ht50, C.ht20, by rw [add_off _ _ 4 _ C.ht49]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 132 3 2 (by decide) (by decide) t48 _ t50 t24 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht48, C.ht50, C.ht24, by rw [add_off _ _ 8 _ C.ht49]; congr 1; congr 1; push_cast; ring⟩)
  · exact prove_read 132 3 3 (by decide) (by decide) t48 _ t50 t28 (fun he hg => let C := eval_core F.toCorePreFacts he hg; ⟨C.ht48, C.ht50, C.ht28, by rw [add_off _ _ 12 _ C.ht49]; congr 1; congr 1; push_cast; ring⟩)

/-- Under the aligned `memSpec` (`sf % 16 = 0` and `MN % 4 = 0`), every 128-bit `ld.global.nc.v4.u32`
load at site 47 (`t36`) is 16-byte aligned. -/
theorem vector_aligned_under_aligned_spec :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      ∀ cid t, InGrid L summary.ntid cid t →
        HoldsIn (cutIterEnv cuts L cid t none 0) M₀ t33 →
        ∃ addr, evalInt (cutIterEnv cuts L cid t none 0) M₀ t36 = some addr ∧ addr % 16 = 0 := by
  intro L M₀ sz s i cuts hL _ _ hpre cid t hgrid _
  have F := extract_pre hL hpre
  have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
  have C := eval_core F.toCorePreFacts (envAgrees_cutIterEnv cuts L cid t 0) hgrid512
  refine ⟨_, C.ht36, ?_⟩
  have hdiv16 : (16 : ℤ) ∣ (2 ^ 64 : ℤ) := ⟨2 ^ 60, by decide⟩
  rw [Int.emod_emod_of_dvd _ hdiv16]
  set X : ℤ := (((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) * (sz.MN : ℤ)) % 2 ^ 32
  have hmod4 : X % 4 = 0 := by
    dsimp only [X]
    have hd4 : (4 : ℤ) ∣ (2 ^ 32 : ℤ) := ⟨2 ^ 30, by decide⟩
    rw [Int.emod_emod_of_dvd _ hd4]
    have hmul : (((4 * (cid.y * 16 + t / 32) : ℕ) : ℤ) * (sz.MN : ℤ)) =
        4 * (((cid.y * 16 + t / 32 : ℕ) : ℤ) * (sz.MN : ℤ)) := by push_cast; ring
    rw [hmul, Int.mul_emod_right]
  have hsf := F.hsf_align
  push_cast; omega

/-! ## 5. Layer 3 — Formal Concrete Counterexample Disproofs (Issues #490 and #518) -/

section Counterexamples

private def writeRange (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) : Nat → Mem ℝ
  | 0 => m
  | n + 1 => (writeRange m base step c n).wr (base + n * step) (some c)

private theorem rd_writeRange_hit (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) (hstep : 0 < step) :
    ∀ (n k : Nat), k < n → (writeRange m base step c n).rd (base + k * step) = some c
  | 0, _, hk => nomatch hk
  | n + 1, k, hk => by
    dsimp only [writeRange]
    by_cases hkn : k = n
    · subst hkn; exact Mem.rd_wr_eq _ _ _
    · rw [Mem.rd_wr_ne _ _ (by intro heq; exact hkn (Nat.eq_of_mul_eq_mul_right hstep (Nat.add_left_cancel heq)).symm)]
      exact rd_writeRange_hit m base step c hstep n k (by omega)

private theorem rd_writeRange_cases (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) :
    ∀ (n a : Nat), (writeRange m base step c n).rd a = some c ∨ (writeRange m base step c n).rd a = m.rd a
  | 0, _ => Or.inr rfl
  | n + 1, a => by
    dsimp only [writeRange]
    by_cases heq : base + n * step = a
    · subst heq; exact Or.inl (Mem.rd_wr_eq _ _ _)
    · rw [Mem.rd_wr_ne _ _ heq]; exact rd_writeRange_cases m base step c n a

private theorem load_of_rd_some {m : Mem ℝ} {a : Addr} {w : Width} {v : Val ℝ}
    (h : m.rd a = some ⟨w, v⟩) : MemRead.load m a w = some v := by
  unfold MemRead.load MemRead.cellAt?
  rw [Mem.memRead_rd, h]; simp

private theorem intAt?_of_rd_int {m : Mem ℝ} {a : Addr} {w : Width} {z : ℤ}
    (h : m.rd a = some ⟨w, .int z⟩) :
    MemRead.load m a w = some (.int z) ∧ MemRead.intAt? m a w = some z := by
  have hl := load_of_rd_some h
  exact ⟨hl, by simp [MemRead.intAt?, hl]⟩

private theorem memIntFits_writeRange_fp32 (base n : Nat) (c : Cell ℝ)
    (hc_eq : c = ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩) :
    MemIntFits (writeRange Mem.empty base 4 c n) := by
  subst hc_eq
  set M := writeRange Mem.empty base 4 ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩ n
  have hrd_form : ∀ (b : Addr) (c : Cell ℝ), M.rd b = some c → c = ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩ := by
    intro b c hc
    rcases rd_writeRange_cases Mem.empty base 4 ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩ n b with h | h
    · rw [h] at hc; exact Option.some.inj hc.symm
    · rw [h, Mem.rd_empty] at hc; nomatch hc
  intro a w z hload
  unfold MemRead.load at hload
  have hor_split : ∀ {o1 o2 : Option (Val ℝ)}, (o1 <|> o2) = some (.int z) → o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases hrd : M.rd a with
    | none => simp [hrd] at h1
    | some c => have hc := hrd_form a c hrd; subst hc; simp [hrd] at h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2; simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2; cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? M a hw' with
          | none => simp [hlo] at h3
          | some vlo =>
            simp only [hlo, Option.bind_some] at h3
            cases hhi : MemRead.cellAt? M (a + hw'.bytes) hw' with
            | none => simp [hhi] at h3
            | some vhi => simp [hhi] at h3
      · rcases hor_split h45 with h4 | h5
        · obtain ⟨l₁, ⟨d, cw⟩, l₂, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp h4
          have hmem_w : (d, cw) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : ∃ d', d = d' + 1 := by
            cases w <;> simp only [Width.wider, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_w <;>
              rcases hmem_w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
          obtain ⟨d', rfl⟩ := hd_pos
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn; rw [Mem.memRead_rd] at hfn
          cases hrd : M.rd (a - a % cw.bytes) with
          | none => simp [hrd] at hfn
          | some c =>
            have hc := hrd_form _ c hrd; subst hc
            by_cases hcw : Width.w32 = cw
            · simp [hrd, hcw, Val.partAt, Val.intSliceAt] at hfn
            · simp [hrd, hcw] at hfn
        · have h5_unfold : MemRead.loadParts M 4 a w =
              (do let hw' ← w.half?
                  let v1 ← MemRead.cellAt? M a hw' <|> MemRead.loadParts M 3 a hw'
                  let v2 ← MemRead.cellAt? M (a + hw'.bytes) hw' <|> MemRead.loadParts M 3 (a + hw'.bytes) hw'
                  pure (v1.pair v2)) := rfl
          rw [h5_unfold] at h5
          cases hw : w.half? with
          | none => simp [hw] at h5
          | some hw' =>
            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h5
            cases hp1 : (MemRead.cellAt? M a hw' <|> MemRead.loadParts M 3 a hw') with
            | none => simp [hp1] at h5
            | some v1 =>
              simp only [hp1, Option.bind_some] at h5
              cases hp2 : (MemRead.cellAt? M (a + hw'.bytes) hw' <|> MemRead.loadParts M 3 (a + hw'.bytes) hw') with
              | none => simp [hp2] at h5
              | some v2 => simp [hp2] at h5

/-! ### 5a. Disproof of DeepGEMM Issue #490 (32-bit `mulLo_s32` overflow in `pack_fp32_into_ue8m0`) -/

private def paramMem490 : Mem ℝ :=
  ((((Mem.empty
    |>.wr 0  (some ⟨.w64, .int 4096⟩))
    |>.wr 8  (some ⟨.w64, .int 17592186044416⟩))
    |>.wr 24 (some ⟨.w32, .int 9523212⟩))
    |>.wr 28 (some ⟨.w32, .int 453⟩))
    |>.wr 32 (some ⟨.w32, .int 114⟩)

private def L490 : Launch ℝ := {
  param := paramMem490
  nctaid := ⟨74401, 8, 1⟩
  ntid := some ⟨512, 1, 1⟩
}

private noncomputable def c490 : Cell ℝ := ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩
private def N490 : Nat := 453 * 9523212

private noncomputable def M490 : Mem ℝ :=
  writeRange Mem.empty 4096 4 c490 N490

private def sz490 : Sizes := { SFK := 453, MN := 9523212 }
private def s490 : (memSpec (𝕜 := ℝ)).State sz490 := ()
private noncomputable def i490 : (memSpec (𝕜 := ℝ)).In sz490 := { sf := fun _ _ => 1 }

private theorem memIntFits_M490 : MemIntFits M490 :=
  memIntFits_writeRange_fp32 4096 N490 c490 rfl

private theorem load_M490 (k m : Nat) (hk : k < 453) (hm : m < 9523212) :
    MemRead.load M490 (4096 + (k * 9523212 + m) * 4) .w32 = some (.num .fp32 ((1 : ℝ) : ExtReal ℝ)) :=
  load_of_rd_some (rd_writeRange_hit Mem.empty 4096 4 c490 (by decide) N490 (k * 9523212 + m) (by dsimp only [N490]; omega))

private theorem pre_490_aux (M : Mem ℝ)
    (hload : ∀ k m, k < 453 → m < 9523212 →
      MemRead.load M (4096 + (k * 9523212 + m) * 4) .w32 = some (.num .fp32 ((1 : ℝ) : ExtReal ℝ)))
    (i0 : MemRead.intAt? paramMem490 0 .w64 = some 4096)
    (i8 : MemRead.intAt? paramMem490 8 .w64 = some 17592186044416)
    (i24 : MemRead.intAt? paramMem490 24 .w32 = some 9523212)
    (i28 : MemRead.intAt? paramMem490 28 .w32 = some 453)
    (i32 : MemRead.intAt? paramMem490 32 .w32 = some 114) :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, pack_fp32_into_ue8m0_spec, sz490, s490, i490,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower]
  refine ⟨⟨by omega,
    fun _ _ => ⟨0, by omega, by omega, by simp⟩,
    fun _ _ => ⟨zpow_le_one_of_nonpos₀ (by norm_num) (by omega), one_le_zpow₀ (by norm_num) (by omega)⟩⟩, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟨k, hk⟩, ⟨m, hm⟩, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none, Option.map_some, cast_eq]
    have hload_hit := hload k m hk hm
    have hev : eval binding params L490 M
        (Layout.Expr.var "sf" + (Layout.Expr.lit (k : ℤ) * Layout.Expr.var "mn" + Layout.Expr.lit (m : ℤ))) =
        some (.pointer (4096 + ((k * 9523212 + m : ℕ) : ℤ) * 4) (.float .fp32)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i0, i24]
      push_cast; ring
    change SrcValue.Same (deref M (eval binding params L490 M
        (Layout.Expr.var "sf" + (Layout.Expr.lit (k : ℤ) * Layout.Expr.var "mn" + Layout.Expr.lit (m : ℤ))))) _
    rw [hev]
    have hpos : ¬ (4096 + ((k * 9523212 + m : ℕ) : ℤ) * 4 < 0) := by omega
    have htoNat : (4096 + ((k * 9523212 + m : ℕ) : ℤ) * 4).toNat = 4096 + (k * 9523212 + m) * 4 := by omega
    have hptx : (SrcType.float Numerics.FloatFormat.fp32).ptxWidth = some .w32 := rfl
    dsimp only [Spec.Lowering.deref, Spec.Lowering.read]
    simp only [hpos, ↓reduceIte, htoNat, hptx, Option.bind_some, hload_hit]
    rfl
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i28]
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i24]
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i32, i28]; rfl
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i0, i8, i24, i28]; omega
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i24, i32]
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490]

private theorem not_read_events_land_issue490_aux (M : Mem ℝ)
    (hL_fits : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L490)
    (hM_fits : MemIntFits M)
    (hSpec : (memSpec (𝕜 := ℝ)).Specialized L490)
    (hPre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M)
    (i0 : MemRead.intAt? paramMem490 0 .w64 = some 4096) :
    ¬ summary.ReadEventsLand (memSpec (𝕜 := ℝ)) := by
  intro hRL
  have F := extract_pre hL_fits hPre
  have hcuts : summary.CutValSatisfies L490 M zeroCutVal := summary.cutValSatisfies_of_nil summary_cutFacts_eq
  let r0_ev : ReadEventSummary :=
    { site := 47, guard := t33, addr := t36, bytes := 4, loop := none,
      lift := .elems ({ view := 0, indices := [t39, t12] }) 1, cells := [] }
  have hr0_mem : r0_ev ∈ summary.reads := by rw [summary_reads_eq]; simp [r0_ev]
  let cid : Dim3 := ⟨0, 7, 0⟩
  have hmn490 : sz490.MN = 9523212 := rfl
  have hsfk490 : sz490.SFK = 453 := rfl
  have hcx490 : cid.x = 0 := rfl
  have hcy490 : cid.y = 7 := rfl
  have hcz490 : cid.z = 0 := rfl
  have hgx490 : L490.nctaid.x = 74401 := rfl
  have hgy490 : L490.nctaid.y = 8 := rfl
  have hgz490 : L490.nctaid.z = 1 := rfl
  have hgrid512 : InGrid L490 512 cid 32 :=
    ⟨by rw [hcx490, hgx490]; omega, by rw [hcy490, hgy490]; omega, by rw [hcz490, hgz490]; omega, by omega⟩
  have hgrid : InGrid L490 summary.ntid cid 32 := by rwa [summary_ntid]
  let env := cutIterEnv zeroCutVal L490 cid 32 none 0
  have he : EnvAgrees L490 cid 32 env := envAgrees_cutIterEnv zeroCutVal L490 cid 32 0
  have C := eval_core F.toCorePreFacts he hgrid512
  have hgd : HoldsIn env M t33 := C.ht33.mpr
    ⟨by rw [hcy490, hsfk490]; omega, by rw [hcx490, hmn490]; omega, by rw [hcy490, hsfk490]; omega⟩
  obtain ⟨_, hland⟩ := hRL L490 M sz490 s490 i490 zeroCutVal hL_fits hM_fits hSpec hPre hcuts r0_ev hr0_mem cid 32 hgrid
  obtain ⟨layout, hlay⟩ : ∃ l, ((memSpec (𝕜 := ℝ)).spec sz490).Layout = some l := ⟨_, rfl⟩
  obtain ⟨view, hv0, f_layout, hfl, idx, hidx, start, hstart, _, hrun⟩ := hland 0 rfl hgd layout hlay
  have hidx_ev := indicesAt_2_eq (v := 0) C.ht39 C.ht12
  rw [hidx_ev] at hidx; injection hidx with hidx_eq; subst hidx_eq
  rw [C.ht36] at hstart; injection hstart with hstart_eq; subst hstart_eq
  obtain ⟨view0, hv0', f0, hfl0, hinSh, hptr⟩ := eval_input_sf_addr F.toCorePreFacts layout hlay
  rw [hv0'] at hv0; injection hv0 with hv_eq; subst hv_eq
  rw [hfl0] at hfl; injection hfl with hfl_eq; subst hfl_eq
  have hk_eq : 4 * (cid.y * 16 + 32 / 32) = 452 := by rw [hcy490]
  have hm_eq : cid.x * 128 + (32 % 32) * 4 = 0 := by rw [hcx490]
  have hin : view0.shape.InShape (bumpLast [((4 * (cid.y * 16 + 32 / 32) : ℕ) : ℤ), ((cid.x * 128 + (32 % 32) * 4 : ℕ) : ℤ)] 0) := by
    simp only [bumpLast, Nat.cast_zero, add_zero]
    rw [hk_eq, hm_eq]
    exact (hinSh _ _).mpr ⟨⟨by omega, by rw [hsfk490]; omega⟩,
      ⟨by omega, by rw [hmn490]; omega⟩⟩
  obtain ⟨e, he_eq⟩ := hin.exists_toInts
  obtain ⟨p, target, w_t, hev, hw_t, _, hstart_p, _⟩ := (hrun 0 (by decide)).2 e he_eq
  have hev0 := hptr e _ _ (by simp only [bumpLast, Nat.cast_zero, add_zero] at he_eq; exact he_eq)
  dsimp only [MemSpec.of, memSpec] at hev
  have hpeq := Option.some.inj (hev.symm.trans hev0)
  injection hpeq with hp_eq _; subst hp_eq
  have hsf_v : paramInt L490 0 .w64 = 4096 := by simp [paramInt, L490, Mem.intAt?, i0]
  rw [hsf_v, hk_eq, hm_eq, hmn490, hcx490] at hstart_p
  omega

/-- Concrete counterexample proving `¬ summary.ReadEventsLand (memSpec (𝕜 := ℝ))` due to upstream
32-bit integer overflow in `smxx_layout.cuh:257` (DeepGEMM Issue #490):
`SFK = 453, MN = 9523212` satisfies `LaunchFits`, `MemIntFits`, `Specialized`, and `LoweredSpec.pre`,
violating ONLY `SafeFromIssue490` (`452 * 9523212 = 4304491824 ≥ 2^32`); CTA `(0, 7, 0)`, thread `32`
reads `sf[452, 0]` from `sf + 38098112` instead of `sf + 17217967296`. -/
theorem not_read_events_land_issue490 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L490 ∧
    MemIntFits M490 ∧
    (memSpec (𝕜 := ℝ)).Specialized L490 ∧
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M490 ∧
    ¬ summary.ReadEventsLand (memSpec (𝕜 := ℝ)) := by
  have r0  : paramMem490.rd 0  = some ⟨.w64, .int 4096⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r8  : paramMem490.rd 8  = some ⟨.w64, .int 17592186044416⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r24 : paramMem490.rd 24 = some ⟨.w32, .int 9523212⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r28 : paramMem490.rd 28 = some ⟨.w32, .int 453⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r32 : paramMem490.rd 32 = some ⟨.w32, .int 114⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have i0  := intAt?_of_rd_int r0
  have i8  := intAt?_of_rd_int r8
  have i24 := intAt?_of_rd_int r24
  have i28 := intAt?_of_rd_int r28
  have i32 := intAt?_of_rd_int r32
  have mk_pfit : ∀ {off : Nat} {w : Width} {z : ℤ},
      MemRead.intAt? paramMem490 off w = some z → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L490 off w ∧ 0 ≤ paramInt L490 off w ∧ paramInt L490 off w < 2 ^ w.bits := by
    intro off w z hz h0 hlt
    exact ⟨by simp [ParamFits, L490, hz], by simp [paramInt, L490, Mem.intAt?, hz, h0], by simp [paramInt, L490, Mem.intAt?, hz, hlt]⟩
  have hL_fits : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L490 := by
    refine ⟨rfl, by rw [summary_ntid]; rfl, by dsimp [L490]; omega, by dsimp [L490]; omega, by dsimp [L490]; omega, ?_⟩
    intro p hp; rw [summary_params_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (mk_pfit i32.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i24.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i28.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i0.2  (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i8.2  (by omega) (by dsimp [Width.bits]; norm_num))
  have hM_fits : MemIntFits M490 := memIntFits_M490
  have hSpec : (memSpec (𝕜 := ℝ)).Specialized L490 := fun _ hd => nomatch hd
  have hPre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M490 :=
    pre_490_aux M490 load_M490 i0.2 i8.2 i24.2 i28.2 i32.2
  exact ⟨hL_fits, hM_fits, hSpec, hPre, not_read_events_land_issue490_aux M490 hL_fits hM_fits hSpec hPre i0.2⟩

/-! ### 5b. Disproof of DeepGEMM Issue #518 (unaligned 128-bit load on 4B-aligned FP32 slice) -/

/-- Host precondition of `smxx_layout.hpp` without the unverified 16-byte `sf % 16 = 0` check
(DeepGEMM Issue #518: PyTorch FP32 slices are only guaranteed 4-byte aligned). -/
def VectorAligned16UnalignedHost : Prop :=
  ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (cuts : CutVal),
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ →
    CorePreFacts L M₀ sz → SafeFromIssue490 sz →
    ∀ cid t, InGrid L summary.ntid cid t →
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ t33 →
      ∀ addr, evalInt (cutIterEnv cuts L cid t none 0) M₀ t36 = some addr → addr % 16 = 0

private def paramMem518 : Mem ℝ :=
  ((((Mem.empty
    |>.wr 0  (some ⟨.w64, .int 4100⟩))
    |>.wr 8  (some ⟨.w64, .int 65536⟩))
    |>.wr 24 (some ⟨.w32, .int 4⟩))
    |>.wr 28 (some ⟨.w32, .int 4⟩))
    |>.wr 32 (some ⟨.w32, .int 1⟩)

private def L518 : Launch ℝ := {
  param := paramMem518
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨512, 1, 1⟩
}

private noncomputable def M518 : Mem ℝ :=
  writeRange Mem.empty 4100 4 ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩ (4 * 4)

private def sz518 : Sizes := { SFK := 4, MN := 4 }

/-- Concrete counterexample proving `¬ VectorAligned16UnalignedHost` on a valid 4-byte-aligned
FP32 slice `sf = 4100` (`4100 % 16 = 4 ≠ 0`, DeepGEMM Issue #518): CTA `(0, 0, 0)`, thread `0`
issues `ld.global.nc.v4.u32` (site 47, `t36`) at misaligned address `4100`. -/
theorem not_vector_aligned_issue518 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L518 ∧
    MemIntFits M518 ∧
    SafeFromIssue490 sz518 ∧
    ¬ VectorAligned16UnalignedHost := by
  have r0  : paramMem518.rd 0  = some ⟨.w64, .int 4100⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r8  : paramMem518.rd 8  = some ⟨.w64, .int 65536⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r24 : paramMem518.rd 24 = some ⟨.w32, .int 4⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r28 : paramMem518.rd 28 = some ⟨.w32, .int 4⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r32 : paramMem518.rd 32 = some ⟨.w32, .int 1⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have i0  := intAt?_of_rd_int r0
  have i8  := intAt?_of_rd_int r8
  have i24 := intAt?_of_rd_int r24
  have i28 := intAt?_of_rd_int r28
  have i32 := intAt?_of_rd_int r32
  have mk_pfit : ∀ {off : Nat} {w : Width} {z : ℤ},
      MemRead.intAt? paramMem518 off w = some z → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L518 off w ∧ 0 ≤ paramInt L518 off w ∧ paramInt L518 off w < 2 ^ w.bits := by
    intro off w z hz h0 hlt
    exact ⟨by simp [ParamFits, L518, hz], by simp [paramInt, L518, Mem.intAt?, hz, h0], by simp [paramInt, L518, Mem.intAt?, hz, hlt]⟩
  have hL_fits : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L518 := by
    refine ⟨rfl, by rw [summary_ntid]; rfl, by decide, by decide, by decide, ?_⟩
    intro p hp; rw [summary_params_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (mk_pfit i32.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i24.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i28.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i0.2  (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i8.2  (by omega) (by dsimp [Width.bits]; norm_num))
  have hM_fits : MemIntFits M518 := memIntFits_writeRange_fp32 4100 (4 * 4) _ rfl
  have hSafe490 : SafeFromIssue490 sz518 := by dsimp [SafeFromIssue490, sz518]; omega
  have hCore : CorePreFacts L518 M518 sz518 := {
    hntid_eq := rfl
    hny_lt := by dsimp [L518]; omega
    hload_sf := by simpa [paramInt, L518, Mem.intAt?, i0.2] using i0.1
    hsf_0 := by simp [paramInt, L518, Mem.intAt?, i0.2]
    hsf_lt := by simp [paramInt, L518, Mem.intAt?, i0.2]
    hload_out := by simpa [paramInt, L518, Mem.intAt?, i8.2] using i8.1
    hout_0 := by simp [paramInt, L518, Mem.intAt?, i8.2]
    hout_lt := by simp [paramInt, L518, Mem.intAt?, i8.2]
    hload_mn := by simpa [paramInt, L518, Mem.intAt?, i24.2] using i24.1
    hmn_eq := by simp [paramInt, L518, Mem.intAt?, i24.2, sz518]
    hmn_mod4 := rfl
    hmn_lt := by dsimp [sz518]; omega
    hload_sfk := by simpa [paramInt, L518, Mem.intAt?, i28.2] using i28.1
    hsfk_eq := by simp [paramInt, L518, Mem.intAt?, i28.2, sz518]
    hsfk_lt := by dsimp [sz518]; omega
    hload_psk := by simpa [paramInt, L518, Mem.intAt?, i32.2] using i32.1
    hpsk_eq := by simp [paramInt, L518, Mem.intAt?, i32.2, sz518]
    hgx_eq := rfl
    hgy_eq := rfl
    hgz_eq := rfl
  }
  refine ⟨hL_fits, hM_fits, hSafe490, ?_⟩
  intro hVA
  let cid : Dim3 := ⟨0, 0, 0⟩
  have hgrid512 : InGrid L518 512 cid 0 := ⟨by decide, by decide, by decide, by decide⟩
  have hgrid : InGrid L518 summary.ntid cid 0 := by rwa [summary_ntid]
  have C := eval_core hCore (envAgrees_cutIterEnv zeroCutVal L518 cid 0 0) hgrid512
  have hgd : HoldsIn (cutIterEnv zeroCutVal L518 cid 0 none 0) M518 t33 := C.ht33.mpr ⟨by decide, by decide, by decide⟩
  have hmod := hVA L518 M518 sz518 zeroCutVal hL_fits hM_fits hCore hSafe490 cid 0 hgrid hgd _ C.ht36
  have hsf_v : paramInt L518 0 .w64 = 4100 := by simp [paramInt, L518, Mem.intAt?, i0.2]
  simp only [hsf_v, cid, sz518] at hmod
  omega

end Counterexamples

/-! ## 6. Axiom Audit -/

#print axioms cuts_hold
#print axioms writes_land_packed
#print axioms one_writer_packed
#print axioms elements_written_packed
#print axioms read_events_land_under_safe490
#print axioms vector_aligned_under_aligned_spec
#print axioms not_read_events_land_issue490
#print axioms not_vector_aligned_issue518

end DeepGEMM.pack_fp32_into_ue8m0.sm100_cfe0c7309e.Structural
