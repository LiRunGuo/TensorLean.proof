import DeepGEMM.transpose_fp32.sm100_ef090e4942.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof and formal upstream bug disproofs
for DeepGEMM `transpose_fp32` (`sm100_ef090e4942`, `smxx_layout.cuh:12`):

- **Layer 1 (Unconditional)**: `view_forms`, `cuts_hold`, and `read_events_land` hold for ALL
  valid launches of `memSpec`.
- **Layer 2 (Exact Safe Domain)**: Under `SafeFromIssue490` (`((sz.MN + 3) / 4 * 4 : ℤ) * 32 ≤ 2^32`,
  i.e. 32-bit `madLo_s32` in `smxx_layout.cuh:67` does not wrap), `writes_land_under_safe490`,
  `one_writer_under_safe490`, `output_places_under_safe490`, and `elements_covered_under_safe490`
  all hold; under `sf % 16 = 0` (`AlignedInput16`), all 16-byte `ld.global.nc.v4.u32` loads are
  16-byte aligned (`vector_aligned_under_aligned_spec`).
- **Layer 3 (Formal Concrete Counterexample Disproofs)**:
  1. `not_writes_land_issue490`: Concrete valid launch (`G = 1, MN = 134217732, SFK = 32`) proving
     `¬ summary.WritesLand (memSpec (𝕜 := ℝ))` due to 32-bit integer overflow in `smxx_layout.cuh:67`
     (DeepGEMM Issue #490): CTA `(2097152, 0, 0)`, thread `127` writes `out[0, 134217731, 31]`
     to `out + 508` instead of `out + 17179869692`.
  2. `not_vector_aligned_issue518`: Concrete valid launch (`G = 1, MN = 4, SFK = 32, sf = 4100`)
     proving `¬ VectorAligned16` on site 26 (`ld.global.nc.v4.u32`, `4100 % 16 = 4 ≠ 0`),
     witnessing DeepGEMM Issue #518 (unaligned 128-bit vector load on a 4-byte-aligned FP32 slice). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN9deep_gemm14transpose_fp32ILj512ELj64ELj32ELj128ELj33EEEvPKfPfj
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout
  (transpose_fp32_spec transpose_fp32_In transpose_fp32_Out)

namespace DeepGEMM.transpose_fp32.sm100_ef090e4942.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6)
private def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 16 (Width.w32))) (t0)) (SymTerm.const 64)
private def t2 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t1) (SymTerm.const 5)
private def t3 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (t2))
private def t4 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 7)
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 16 (Width.w32))) (SymTerm.const 3)) (SymTerm.const 4294967292)
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t4) (t5))
private def t7 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.var (Var.tid))
private def t8 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t1)
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t7) (t8)
private def t10 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t9)
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 32)
private def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t10)) (t11)
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 64)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 512)
private def t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t14) (t2)))
private def t16 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t14)
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t16) (t8)
private def t18 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t17)
private def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t18))
private def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1024)
private def t21 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t20) (t2)))
private def t22 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t20)
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t22) (t8)
private def t24 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t23)
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t24))
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1536)
private def t27 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t26)
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t27) (t8)
private def t29 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t28)
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t29))
private def t31 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t1) (SymTerm.const 3)))
private def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t4) (SymTerm.var (Var.param 16 (Width.w32)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 8192)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))
private def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 2048)
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t33) (t34)
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t33)) (t34)
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t33)) (t34)
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t33)) (t34)

private theorem summary_eq : summary =
  { ntid := 512
    params := [(16, Width.w32), (0, Width.w64), (8, Width.w64)]
    writes := [
  { site := 58
    guard := t3
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t5) (t10) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t7) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t9) (t8)))))) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w16 }) (t7) (t8)))) (t13), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.const 32)] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 77
    guard := t15
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t5) (t18) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t16) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t17) (t8)))))) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t19) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t13) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w16 }) (t16) (t8)))), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t19) (SymTerm.const 32)] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 96
    guard := t21
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t5) (t24) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t23) (t8)))))) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t25) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t13) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w16 }) (t22) (t8)))), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t25) (SymTerm.const 32)] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 115
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t21) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t26) (t2)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t5) (t29) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t27) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t28) (t8)))))) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t30) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t13) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w16 }) (t27) (t8)))), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t30) (SymTerm.const 32)] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] }
  ]
    reads := [
  { site := 26
    guard := t31
    addr := t32
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t35) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t35) (SymTerm.const 32)] }) 1
    cells := [] },
  { site := 26
    guard := t31
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t32) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.const 32)] }) 1
    cells := [] },
  { site := 26
    guard := t31
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t32) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t37) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t37) (SymTerm.const 32)] }) 1
    cells := [] },
  { site := 26
    guard := t31
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t32) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t38) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t38) (SymTerm.const 32)] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] } := rfl

private theorem summary_ntid : summary.ntid = 512 := by rw [summary_eq]

/-! ## 2. Arithmetic & 16-bit/32-bit `evalInt` Helpers -/

private theorem nat_and_mask_low2 (n : Nat) (hn : n < 2 ^ 32) :
    n &&& 4294967292 = (n / 4) * 4 := by
  have hmask : ∀ j < 32, (4294967292 : Nat).testBit j = decide (2 ≤ j) := by
    have hc : (List.range 32).all (fun j => (4294967292 : Nat).testBit j == decide (2 ≤ j)) = true := by decide
    intro j hj
    exact beq_iff_eq.mp (List.all_eq_true.mp hc j (List.mem_range.mpr hj))
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hdecomp : n = 2 ^ 2 * (n / 4) + n % 4 := by omega
  have hL : n.testBit i = if i < 2 then (n % 4).testBit i else (n / 4).testBit (i - 2) := by
    conv_lhs => rw [hdecomp]
    exact Nat.testBit_two_pow_mul_add (n / 4) (by omega) i
  have hR : ((n / 4) * 4).testBit i = if i < 2 then false else (n / 4).testBit (i - 2) := by
    have : (n / 4) * 4 = 2 ^ 2 * (n / 4) + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add (n / 4) (by decide) i]
    split_ifs <;> simp
  rw [hL, hR]
  by_cases h32 : i < 32
  · rw [hmask i h32]
    by_cases h2 : i < 2
    · simp [h2, show ¬ 2 ≤ i by omega]
    · simp [h2, show 2 ≤ i by omega]
  · have hM0 : (4294967292 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : (4294967292 : Nat) < 2 ^ 32)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
    have hq0 : (n / 4).testBit (i - 2) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show n / 4 < 2 ^ 30 by omega)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 30 ≤ i - 2)))
    simp [hM0, hq0, show ¬ i < 2 by omega]

private theorem nat_or_512_mul (t s : Nat) (ht : t < 512) (hs : s < 4) :
    t ||| (s * 512) = t + s * 512 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hR : (t + s * 512).testBit i = if i < 9 then t.testBit i else s.testBit (i - 9) := by
    have : t + s * 512 = 2 ^ 9 * s + t := by omega
    rw [this, Nat.testBit_two_pow_mul_add s ht i]
  have hS : (s * 512).testBit i = if i < 9 then false else s.testBit (i - 9) := by
    have : s * 512 = 2 ^ 9 * s + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add s (by decide) i]
    split_ifs <;> simp
  rw [hR, hS]
  by_cases h9 : i < 9
  · simp [h9]
  · have ht0 : t.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ht
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ i)))
    simp [h9, ht0]

private theorem evalInt_cvt_u32_u16 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (h0 : 0 ≤ x) (hlt : x < 2 ^ 16) :
    evalInt env M (.app1 (.cvt false .w32 false .w16 .w16) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_cvt_u16_u32 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (h0 : 0 ≤ x) (hlt : x < 2 ^ 16) :
    evalInt env M (.app1 (.cvt false .w16 false .w32 .w32) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_div_u16 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 16) (hy0 : 0 < y) (hyl : y < 2 ^ 16) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w16⟩) a b) = some (x / y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, false_and, or_false, ↓reduceIte]
  have hy_mod : y % 2 ^ 16 = y := Int.emod_eq_of_lt (by omega) hyl
  have hx_mod : x % 2 ^ 16 = x := Int.emod_eq_of_lt hx0 hxl
  simp only [hy_mod, hx_mod, show y ≠ 0 by omega, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by omega)) (lt_of_le_of_lt (Int.ediv_le_self y hx0) hxl)

private theorem evalInt_rem_u16 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 16) (hy0 : 0 < y) (hyl : y < 2 ^ 16) :
    evalInt env M (.app2 (.ibin .rem ⟨.u, .w16⟩) a b) = some (x % y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, false_and, or_false, ↓reduceIte]
  have hy_mod : y % 2 ^ 16 = y := Int.emod_eq_of_lt (by omega) hyl
  have hx_mod : x % 2 ^ 16 = x := Int.emod_eq_of_lt hx0 hxl
  simp only [hy_mod, hx_mod, show y ≠ 0 by omega, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  exact Int.emod_eq_of_lt (Int.emod_nonneg x (by omega)) (lt_trans (Int.emod_lt_of_pos x hy0) hyl)

private theorem evalInt_mulLo_s16 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 15) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 15) (hprod : x * y < 2 ^ 16) :
    evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w16⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hx_m : x % 2 ^ 16 = x := Int.emod_eq_of_lt hx0 (by omega)
  have hy_m : y % 2 ^ 16 = y := Int.emod_eq_of_lt hy0 (by omega)
  simp only [hx_m, hy_m, show ¬ (x ≥ 2 ^ (16 - 1)) by omega, show ¬ (y ≥ 2 ^ (16 - 1)) by omega, ↓reduceIte]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) hprod

private theorem evalInt_sub_s16 {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hxl : x < 2 ^ 15) :
    evalInt env M (.app2 (.ibin .sub ⟨.s, .w16⟩) a b) = some (x - y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hx_m : x % 2 ^ 16 = x := Int.emod_eq_of_lt (by omega) (by omega)
  have hy_m : y % 2 ^ 16 = y := Int.emod_eq_of_lt hy0 (by omega)
  simp only [hx_m, hy_m, show ¬ (x ≥ 2 ^ (16 - 1)) by omega, show ¬ (y ≥ 2 ^ (16 - 1)) by omega, ↓reduceIte]
  exact Int.emod_eq_of_lt (by omega) (by omega)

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

private theorem indicesAt_3_eq {env : Var → Option (Val ℝ)} {M : Mem ℝ} {v : Nat}
    {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z) :
    ViewElem.indicesAt { view := v, indices := [a, b, c] } env M = some [x, y, z] := by
  simp [ViewElem.indicesAt, Option.bind_eq_bind, ha, hb, hc]

/-! ## 3. Launch Precondition Extraction -/

private structure PreFacts (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) where
  hntid_eq : L.ntid = some ⟨512, 1, 1⟩
  hny_lt   : L.nctaid.y < 65536
  hload_sf : L.param.load 0 .w64 = some (.int (paramInt L 0 .w64))
  hsf_0    : 0 ≤ paramInt L 0 .w64
  hsf_lt   : paramInt L 0 .w64 < 2 ^ 64
  hload_out : L.param.load 8 .w64 = some (.int (paramInt L 8 .w64))
  hout_0   : 0 ≤ paramInt L 8 .w64
  hout_lt  : paramInt L 8 .w64 < 2 ^ 64
  hload_mn : L.param.load 16 .w32 = some (.int (paramInt L 16 .w32))
  hmn_eq   : paramInt L 16 .w32 = (sz.MN : ℤ)
  hmn_lt   : sz.MN < 2147483648
  hsfk_eq  : sz.SFK = 32
  hgx_eq   : L.nctaid.x = (sz.MN + 63) / 64
  hgy_eq   : L.nctaid.y = sz.G
  hgz_eq   : L.nctaid.z = 1

private theorem extract_pre {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  have hntid_eq : L.ntid = some ⟨512, 1, 1⟩ := hL.1
  have hny_lt : L.nctaid.y < 65536 := hL.2.2.2.1
  have hp_mem : ∀ p ∈ summary.params, ParamFits L p.1 p.2 ∧ 0 ≤ paramInt L p.1 p.2 ∧ paramInt L p.1 p.2 < 2 ^ p.2.bits := by
    intro p hp
    rcases hL.2.2.2.2.2 p hp with h | ⟨hni, _⟩
    · exact h
    · rw [summary_eq] at hp hni
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact absurd hni (by decide)
  have hp16 := hp_mem (16, .w32) (by rw [summary_eq]; simp)
  have hp0  := hp_mem (0, .w64) (by rw [summary_eq]; simp)
  have hp8  := hp_mem (8, .w64) (by rw [summary_eq]; simp)
  have hload_mn : L.param.load 16 .w32 = some (.int (paramInt L 16 .w32)) := load_of_paramFits hp16.1
  have hload_sf : L.param.load 0 .w64 = some (.int (paramInt L 0 .w64)) := load_of_paramFits hp0.1
  have hload_out : L.param.load 8 .w64 = some (.int (paramInt L 8 .w64)) := load_of_paramFits hp8.1
  have hint_mn : L.param.intAt? 16 .w32 = some (paramInt L 16 .w32) := by
    simp [Mem.intAt?, MemRead.intAt?, hload_mn]
  have hitems := hpre.2
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, transpose_fp32_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hitems
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hitems
  obtain ⟨_, hmn_item, hsfk_item, hmn_bound, hgrid_item, _⟩ := hitems
  have hmn_eq : paramInt L 16 .w32 = (sz.MN : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn] at hmn_item
    exact hmn_item
  have hsfk_eq : sz.SFK = 32 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hsfk_item
    omega
  have hmn_lt : sz.MN < 2147483648 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn] at hmn_bound
    omega
  have hgrid : L.nctaid.x = (sz.MN + 63) / 64 ∧ L.nctaid.y = sz.G ∧ L.nctaid.z = 1 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn] at hgrid_item
    have h1 : (paramInt L 16 .w32 + 64 - 1).tdiv 64 = (((sz.MN + 63) / 64 : ℕ) : ℤ) := by
      rw [hmn_eq]
      have hnn : (0 : ℤ) ≤ (sz.MN : ℤ) + 64 - 1 := by omega
      rw [Int.tdiv_eq_ediv_of_nonneg hnn]
      omega
    have h159 : Int.tdiv 159 128 = 1 := rfl
    obtain ⟨hx, hy, hz⟩ := hgrid_item
    rw [h1, h159, mul_one] at hx
    exact ⟨by omega, by omega, by omega⟩
  exact ⟨hntid_eq, hny_lt, hload_sf, hp0.2.1, hp0.2.2, hload_out, hp8.2.1, hp8.2.2,
    hload_mn, hmn_eq, hmn_lt, hsfk_eq, hgrid.1, hgrid.2.1, hgrid.2.2⟩

/-! ## 4. Layer 1 — Unconditional `SymTerm` Evaluation & `ViewForms`, `CutsHold`, `ReadEventsLand` -/

/-- Exact value of `t0..t6` and `t31..t38` for any thread `(cid, t)` in grid. -/
private structure CoreEval {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val ℝ)} (F : PreFacts L M₀ sz) (he : EnvAgrees L cid t env)
    (hgrid : InGrid L 512 cid t) where
  hcx_bound : cid.x * 64 < sz.MN
  ht1_pos   : 1 ≤ min (sz.MN - cid.x * 64) 64
  ht1_le    : min (sz.MN - cid.x * 64) 64 ≤ 64
  ht0 : evalInt env M₀ t0 = some ((cid.x * 64 : ℕ) : ℤ)
  ht1 : evalInt env M₀ t1 = some ((min (sz.MN - cid.x * 64) 64 : ℕ) : ℤ)
  ht2 : evalInt env M₀ t2 = some ((min (sz.MN - cid.x * 64) 64 * 32 : ℕ) : ℤ)
  ht4 : evalInt env M₀ t4 = some ((cid.y * 128 : ℕ) : ℤ)
  ht5 : evalInt env M₀ t5 = some ((((sz.MN + 3) / 4 * 4 : ℕ) : ℤ))
  ht6 : evalInt env M₀ t6 = some ((paramInt L 8 .w64 + ((cid.y * 128 : ℕ) : ℤ) * (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ)) % 2 ^ 64)
  ht8 : evalInt env M₀ t8 = some ((min (sz.MN - cid.x * 64) 64 : ℕ) : ℤ)
  ht11 : evalInt env M₀ t11 = some ((cid.y * 32 : ℕ) : ℤ)
  ht13 : evalInt env M₀ t13 = some ((cid.x * 64 : ℕ) : ℤ)
  ht31 : HoldsIn env M₀ t31 ↔ t < min (sz.MN - cid.x * 64) 64 * 8
  ht32 : evalInt env M₀ t32 = some ((paramInt L 0 .w64 + ((cid.y * sz.MN + cid.x * 64) * 32 + t * 4 : ℕ) * 4) % 2 ^ 64)
  ht35 : evalInt env M₀ t35 = some ((cid.x * 2048 + t * 4 : ℕ) : ℤ)
  ht36 : evalInt env M₀ t36 = some ((cid.x * 2048 + t * 4 + 1 : ℕ) : ℤ)
  ht37 : evalInt env M₀ t37 = some ((cid.x * 2048 + t * 4 + 2 : ℕ) : ℤ)
  ht38 : evalInt env M₀ t38 = some ((cid.x * 2048 + t * 4 + 3 : ℕ) : ℤ)

private theorem eval_core {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val ℝ)} (F : PreFacts L M₀ sz) (he : EnvAgrees L cid t env)
    (hgrid : InGrid L 512 cid t) : CoreEval F he hgrid := by
  have hcx_lt : cid.x < (sz.MN + 63) / 64 := F.hgx_eq ▸ hgrid.1
  have hcy_lt : cid.y < 65536 := lt_trans hgrid.2.1 F.hny_lt
  have ht_lt : t < 512 := hgrid.2.2.2
  have hcx_bound : cid.x * 64 < sz.MN := by omega
  have hmn_lt := F.hmn_lt
  set w : Nat := min (sz.MN - cid.x * 64) 64
  have hw_pos : 1 ≤ w := by omega
  have hw_le : w ≤ 64 := Nat.min_le_right _ _
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := he.ctaidX
  have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := he.ctaidY
  have htid_v : evalInt env M₀ (.var .tid) = some (t : ℤ) := he.tid
  have hmn_v : evalInt env M₀ (.var (.param 16 .w32)) = some (sz.MN : ℤ) := by
    rw [evalInt_env_param he M₀ F.hload_mn, F.hmn_eq]
  have hsf_v : evalInt env M₀ (.var (.param 0 .w64)) = some (paramInt L 0 .w64) :=
    evalInt_env_param he M₀ F.hload_sf
  have hout_v : evalInt env M₀ (.var (.param 8 .w64)) = some (paramInt L 8 .w64) :=
    evalInt_env_param he M₀ F.hload_out
  have ht0 : evalInt env M₀ t0 = some ((cid.x * 64 : ℕ) : ℤ) := by
    unfold t0
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) hcx_v]
    congr 1; simp only [Int.natCast_mul, Nat.cast_ofNat]; omega
  have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 16 .w32)) t0) =
      some (((sz.MN - cid.x * 64 : ℕ) : ℤ)) := by
    rw [evalInt_sub32 hmn_v ht0]
    congr 1; omega
  have ht1 : evalInt env M₀ t1 = some (w : ℤ) := by
    unfold t1
    rw [evalInt_min_u32 hsub (evalInt_const env M₀ 64)]
    congr 1; omega
  have ht2 : evalInt env M₀ t2 = some ((w * 32 : ℕ) : ℤ) := by
    unfold t2
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) ht1]
    congr 1; simp only [Int.natCast_mul, Nat.cast_ofNat]; omega
  have ht4 : evalInt env M₀ t4 = some ((cid.y * 128 : ℕ) : ℤ) := by
    unfold t4
    rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) hcy_v]
    congr 1; simp only [Int.natCast_mul, Nat.cast_ofNat]; omega
  have ht5 : evalInt env M₀ t5 = some ((((sz.MN + 3) / 4 * 4 : ℕ) : ℤ)) := by
    unfold t5
    have hadd3 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 16 .w32)) (.const 3)) =
        some ((sz.MN + 3 : ℕ) : ℤ) := by
      rw [evalInt_add32 hmn_v (evalInt_const env M₀ 3)]
      congr 1; omega
    rw [evalInt_and32_b hadd3 (by omega) (by omega) (by decide) (by decide)]
    congr 1
    have := nat_and_mask_low2 (sz.MN + 3) (by omega)
    exact_mod_cast this
  have ht6 : evalInt env M₀ t6 = some ((paramInt L 8 .w64 + ((cid.y * 128 : ℕ) : ℤ) * (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ)) % 2 ^ 64) := by
    unfold t6
    have hmw := evalInt_mulWide_u32 ht4 ht5 (by omega) (by omega) (by omega) (by omega)
    rw [evalInt_add64 hout_v hmw]
  have ht8 : evalInt env M₀ t8 = some (w : ℤ) := evalInt_cvt_u32_u16 ht1 (by omega) (by omega)
  have ht11 : evalInt env M₀ t11 = some ((cid.y * 32 : ℕ) : ℤ) := by
    unfold t11
    rw [evalInt_mulLo64 hcy_v (evalInt_const env M₀ 32)]
    congr 1; simp only [Int.natCast_mul, Nat.cast_ofNat]; omega
  have ht13 : evalInt env M₀ t13 = some ((cid.x * 64 : ℕ) : ℤ) := by
    unfold t13
    rw [evalInt_mulLo64 hcx_v (evalInt_const env M₀ 64)]
    congr 1; simp only [Int.natCast_mul, Nat.cast_ofNat]; omega
  have ht31 : HoldsIn env M₀ t31 ↔ t < w * 8 := by
    unfold t31
    have hsh3 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t1 (.const 3)) = some ((w * 8 : ℕ) : ℤ) := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, evalInt_shl32 (by decide) ht1]
      congr 1; simp only [Int.natCast_mul, Nat.cast_ofNat]; omega
    have hge := evalInt_setp_u (c := .ge) (w := .w32) htid_v hsh3
    have hpn := evalInt_pnot hge
    rw [holdsIn_iff_evalInt hpn]
    simp only [Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  have ht32 : evalInt env M₀ t32 = some ((paramInt L 0 .w64 + ((cid.y * sz.MN + cid.x * 64) * 32 + t * 4 : ℕ) * 4) % 2 ^ 64) := by
    unfold t32
    have hm1 := evalInt_mulWide_u32 ht4 hmn_v (by omega) (by omega) (by omega) (by omega)
    have hm2 := evalInt_mulWide_u32 hcx_v (evalInt_const env M₀ 8192) (by omega) (by omega) (by decide) (by decide)
    have hm3 := evalInt_mulWide_u32 htid_v (evalInt_const env M₀ 16) (by omega) (by omega) (by decide) (by decide)
    have ha1 := evalInt_add64 (bas := .s) hm1 hm2
    have ha2 := evalInt_add64 (bas := .s) hsf_v ha1
    rw [evalInt_add64 (bas := .s) ha2 hm3]
    congr 1
    have hmod3 : ∀ a b c : ℤ, ((a + b % 2 ^ 64) % 2 ^ 64 + c) % 2 ^ 64 = (a + b + c) % 2 ^ 64 := by
      intro a b c; omega
    rw [hmod3]
    congr 1; push_cast; ring
  have ht33 : evalInt env M₀ t33 = some ((cid.x * 2048 : ℕ) : ℤ) := by
    unfold t33
    rw [evalInt_mulLo64 hcx_v (evalInt_const env M₀ 2048)]
    congr 1; simp only [Int.natCast_mul, Nat.cast_ofNat]; omega
  have ht34 : evalInt env M₀ t34 = some ((t * 4 : ℕ) : ℤ) := by
    unfold t34
    rw [evalInt_mulLo64 htid_v (evalInt_const env M₀ 4)]
    congr 1; simp only [Int.natCast_mul, Nat.cast_ofNat]; omega
  have ht35 : evalInt env M₀ t35 = some ((cid.x * 2048 + t * 4 : ℕ) : ℤ) := by
    unfold t35
    rw [evalInt_add64 ht33 ht34]
    congr 1; push_cast; omega
  have ht36 : evalInt env M₀ t36 = some ((cid.x * 2048 + t * 4 + 1 : ℕ) : ℤ) := by
    unfold t36
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 1) ht33
    rw [evalInt_add64 ha ht34]
    congr 1
    have hm : (1 + ((cid.x * 2048 : ℕ) : ℤ)) % 2 ^ 64 = 1 + ((cid.x * 2048 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  have ht37 : evalInt env M₀ t37 = some ((cid.x * 2048 + t * 4 + 2 : ℕ) : ℤ) := by
    unfold t37
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 2) ht33
    rw [evalInt_add64 ha ht34]
    congr 1
    have hm : (2 + ((cid.x * 2048 : ℕ) : ℤ)) % 2 ^ 64 = 2 + ((cid.x * 2048 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  have ht38 : evalInt env M₀ t38 = some ((cid.x * 2048 + t * 4 + 3 : ℕ) : ℤ) := by
    unfold t38
    have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 3) ht33
    rw [evalInt_add64 ha ht34]
    congr 1
    have hm : (3 + ((cid.x * 2048 : ℕ) : ℤ)) % 2 ^ 64 = 3 + ((cid.x * 2048 : ℕ) : ℤ) := by omega
    rw [hm]; push_cast; omega
  exact ⟨hcx_bound, hw_pos, hw_le, ht0, ht1, ht2, ht4, ht5, ht6, ht8, ht11, ht13, ht31, ht32, ht35, ht36, ht37, ht38⟩

private theorem eval_input_sf_addr {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    (F : PreFacts L M₀ sz) :
    ∀ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout →
    ∃ (view : TensorLayout _), layout.inputs[0]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ g m k : ℤ, view.shape.InShape [g, m, k] ↔ (0 ≤ g ∧ g < sz.G) ∧ (0 ≤ m ∧ m < sz.MN) ∧ (0 ≤ k ∧ k < sz.SFK)) ∧
      (∀ (e : view.shape.Index) (g m k : ℤ), e.toInts = [g, m, k] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 0 .w64 + ((g * (sz.MN : ℤ) + m) * 32 + k) * 4) (.float .fp32))) := by
  intro layout hlay
  dsimp only [MemSpec.of, memSpec, transpose_fp32_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro g m k
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.InShape, exists_prop, and_true]
  · intro e g m k he
    rcases e with ⟨⟨g', hg⟩, ⟨m', hm⟩, ⟨k', hk⟩, ⟨⟩⟩
    simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hsf_i : L.param.intAt? 0 .w64 = some (paramInt L 0 .w64) := by
      simp [Mem.intAt?, MemRead.intAt?, F.hload_sf]
    have hmn_i : L.param.intAt? 16 .w32 = some (paramInt L 16 .w32) := by
      simp [Mem.intAt?, MemRead.intAt?, F.hload_mn]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hsf_i, hmn_i, F.hmn_eq]

private theorem eval_output_out_addr {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    (F : PreFacts L M₀ sz) :
    ∀ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout →
    ∃ (view : TensorLayout _), layout.outputs[0]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ g m k : ℤ, view.shape.InShape [g, m, k] ↔ (0 ≤ g ∧ g < sz.G) ∧ (0 ≤ m ∧ m < sz.MN) ∧ (0 ≤ k ∧ k < sz.SFK)) ∧
      (∀ (e : view.shape.Index) (g m k : ℤ), e.toInts = [g, m, k] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 8 .w64 + ((g * 32 + k) * (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) + m) * 4) (.float .fp32))) := by
  intro layout hlay
  dsimp only [MemSpec.of, memSpec, transpose_fp32_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro g m k
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.InShape, exists_prop, and_true]
  · intro e g m k he
    rcases e with ⟨⟨g', hg⟩, ⟨m', hm⟩, ⟨k', hk⟩, ⟨⟩⟩
    simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hout_i : L.param.intAt? 8 .w64 = some (paramInt L 8 .w64) := by
      simp [Mem.intAt?, MemRead.intAt?, F.hload_out]
    have hmn_i : L.param.intAt? 16 .w32 = some (paramInt L 16 .w32) := by
      simp [Mem.intAt?, MemRead.intAt?, F.hload_mn]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hout_i, hmn_i, F.hmn_eq]
    have hdiv : ((sz.MN : ℤ) + 3).tdiv 4 * 4 = (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [hdiv]

theorem view_forms : (memSpec (𝕜 := ℝ)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, transpose_fp32_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro v hv
    simp only [List.mem_singleton] at hv
    subst hv; exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := ℝ)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl; cases hcl

theorem read_events_land : summary.ReadEventsLand (memSpec (𝕜 := ℝ)) := by
  intro L M₀ sz s i cuts hL _ _ hpre _ r hr
  have F := extract_pre hL hpre
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have prove_read : ∀ (j : Nat) (hj : j < 4) (tj : SymTerm) (addTerm : SymTerm),
      (∀ {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)} (he : EnvAgrees L cid t env)
          (hgrid : InGrid L 512 cid t),
        evalInt env M₀ tj = some ((cid.x * 2048 + t * 4 + j : ℕ) : ℤ) ∧
        evalInt env M₀ addTerm = some ((paramInt L 0 .w64 + ((cid.y * sz.MN + cid.x * 64) * 32 + t * 4 + j : ℕ) * 4) % 2 ^ 64)) →
      summary.ReadEventLands (memSpec (𝕜 := ℝ)) L M₀ sz s i cuts
        { site := 26, guard := t31, addr := addTerm, bytes := 4, loop := none,
          lift := .elems { view := 0, indices := [.var (.sreg .ctaidY), .app2 (.ibin .div ⟨.s, .w64⟩) tj (.const 32), .app2 (.ibin .rem ⟨.s, .w64⟩) tj (.const 32)] } 1,
          cells := [] } := by
    intro j hj tj addTerm hev cid t hgrid
    have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
    refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
    subst hiter
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t 0
    have C := eval_core F he hgrid512
    have ht_lt : t < min (sz.MN - cid.x * 64) 64 * 8 := C.ht31.mp hgd
    obtain ⟨htj, haddr⟩ := hev he hgrid512
    have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := he.ctaidY
    have hmn_lt := F.hmn_lt
    have hcx_b := C.hcx_bound
    have hdiv := evalInt_div_s64 (d := 32) htj (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 32) htj (by omega) (by omega) (by decide) (by decide)
    have hidx := indicesAt_3_eq (v := 0) hcy_v hdiv hrem
    obtain ⟨view, hv0, f_layout, hfl, hinSh, hptr⟩ := eval_input_sf_addr F layout hlay
    refine ⟨view, hv0, f_layout, hfl, _, hidx, _, haddr, by decide, ?_⟩
    intro k hk
    obtain rfl : k = 0 := by omega
    have hm_val : (((cid.x * 2048 + t * 4 + j : ℕ) : ℤ) / 32) = ((cid.x * 64 + t / 8 : ℕ) : ℤ) := by omega
    have hk_val : (((cid.x * 2048 + t * 4 + j : ℕ) : ℤ) % 32) = (((t % 8) * 4 + j : ℕ) : ℤ) := by omega
    have hgy : cid.y < sz.G := F.hgy_eq ▸ hgrid512.2.1
    have hsfk := F.hsfk_eq
    have hin : view.shape.InShape (bumpLast [(cid.y : ℤ), (((cid.x * 2048 + t * 4 + j : ℕ) : ℤ) / 32), (((cid.x * 2048 + t * 4 + j : ℕ) : ℤ) % 32)] 0) := by
      simp only [bumpLast, Nat.cast_zero, add_zero, hm_val, hk_val]
      exact (hinSh _ _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    refine ⟨Or.inr hin, fun e he_eq => ?_⟩
    simp only [bumpLast, Nat.cast_zero, add_zero] at he_eq
    refine ⟨_, _, .w32, hptr e _ _ _ he_eq, rfl, rfl, ?_, Or.inl rfl⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero, hm_val, hk_val]
    congr 1; push_cast; omega
  rcases hr with rfl | rfl | rfl | rfl
  · exact prove_read 0 (by decide) t35 t32 (fun he hgrid =>
      let C := eval_core F he hgrid
      ⟨by simpa using C.ht35, by simpa using C.ht32⟩)
  · exact prove_read 1 (by decide) t36 (.app2 (.ibin .add ⟨.b, .w64⟩) t32 (.const 4)) (fun he hgrid =>
      let C := eval_core F he hgrid
      ⟨C.ht36, by
        rw [evalInt_add64 C.ht32 (evalInt_const _ _ 4)]
        congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring⟩)
  · exact prove_read 2 (by decide) t37 (.app2 (.ibin .add ⟨.b, .w64⟩) t32 (.const 8)) (fun he hgrid =>
      let C := eval_core F he hgrid
      ⟨C.ht37, by
        rw [evalInt_add64 C.ht32 (evalInt_const _ _ 8)]
        congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring⟩)
  · exact prove_read 3 (by decide) t38 (.app2 (.ibin .add ⟨.b, .w64⟩) t32 (.const 12)) (fun he hgrid =>
      let C := eval_core F he hgrid
      ⟨C.ht38, by
        rw [evalInt_add64 C.ht32 (evalInt_const _ _ 12)]
        congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring⟩)

/-! ## 5. Layer 2 — Exact Safe Domain `SafeFromIssue490` & Conditional Structural Verification -/

/-- Exact arithmetic precondition avoiding the 32-bit `madLo_s32` overflow in `smxx_layout.cuh:67`
(DeepGEMM Issue #490): `align4(MN) * 32 ≤ 2^32`, i.e., `((sz.MN + 3) / 4 * 4 : ℕ) ≤ 134217728`. -/
def SafeFromIssue490 (sz : Sizes) : Prop :=
  (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) * 32 ≤ 2 ^ 32

/-- Missing host alignment precondition for 128-bit `ld.global.nc.v4.u32` vector loads
(DeepGEMM Issue #518). -/
def AlignedInput16 (L : Launch ℝ) : Prop :=
  paramInt L 0 .w64 % 16 = 0

/-- Exact evaluation of write `s ∈ {0, 1, 2, 3}` (sites 58, 77, 96, 115) for ANY launch,
retaining the exact 32-bit wrap `(padMN * q + m) % 2^32` inside `madLo_s32`. -/
private theorem eval_write_s {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val ℝ)} (F : PreFacts L M₀ sz) (he : EnvAgrees L cid t env)
    (hgrid : InGrid L 512 cid t) (s : Nat) (hs : s < 4) :
    let w := min (sz.MN - cid.x * 64) 64
    let u := t + 512 * s
    let padMN := (sz.MN + 3) / 4 * 4
    let q := u / w
    let r := u % w
    let m := cid.x * 64 + r
    let wr := summary.writes[s]'(by rw [summary_eq]; simp; omega)
    (HoldsIn env M₀ wr.guard ↔ u < w * 32) ∧
    (u < w * 32 →
      wr.elem.indicesAt env M₀ = some [(cid.y : ℤ), (m : ℤ), (q : ℤ)] ∧
      evalInt env M₀ wr.addr =
        some ((paramInt L 8 .w64 + ((cid.y * 128 : ℕ) : ℤ) * (padMN : ℤ) +
          ((((padMN : ℤ) * (q : ℤ) + (m : ℤ)) % 2 ^ 32) * 4)) % 2 ^ 64)) := by
  intro w u padMN q r m wr
  have C := eval_core F he hgrid
  have ht_lt : t < 512 := hgrid.2.2.2
  have hw_pos : 1 ≤ w := C.ht1_pos
  have hw_le : w ≤ 64 := C.ht1_le
  have hcx_b : cid.x * 64 < sz.MN := C.hcx_bound
  have hmn_lt := F.hmn_lt
  have htid_v : evalInt env M₀ (.var .tid) = some (t : ℤ) := he.tid
  have hge_eval : ∀ (a : SymTerm) (v : Nat), evalInt env M₀ a = some (v : ℤ) → v < 2048 →
      evalInt env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) a t2)) = some (if v < w * 32 then 1 else 0) := by
    intro a v ha hv
    have hge := evalInt_setp_u (c := .ge) (w := .w32) ha C.ht2
    rw [evalInt_pnot hge]
    congr 1
    simp only [Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  have ht3_ev : evalInt env M₀ t3 = some (if t < w * 32 then 1 else 0) :=
    hge_eval (.var .tid) t htid_v (by omega)
  have ht14_ev : evalInt env M₀ t14 = some ((t + 512 : ℕ) : ℤ) := by
    unfold t14
    rw [evalInt_or32_b htid_v (evalInt_const env M₀ 512) (by omega) (by omega) (by decide) (by decide)]
    congr 1; exact_mod_cast nat_or_512_mul t 1 ht_lt (by decide)
  have ht15_ev : evalInt env M₀ t15 = some (if t + 512 < w * 32 then 1 else 0) := by
    unfold t15
    rw [evalInt_pbin_and ht3_ev (hge_eval t14 (t + 512) ht14_ev (by omega))]
    congr 1; split_ifs <;> (try simp_all); all_goals omega
  have ht20_ev : evalInt env M₀ t20 = some ((t + 1024 : ℕ) : ℤ) := by
    unfold t20
    rw [evalInt_or32_b htid_v (evalInt_const env M₀ 1024) (by omega) (by omega) (by decide) (by decide)]
    congr 1; exact_mod_cast nat_or_512_mul t 2 ht_lt (by decide)
  have ht21_ev : evalInt env M₀ t21 = some (if t + 1024 < w * 32 then 1 else 0) := by
    unfold t21
    rw [evalInt_pbin_and ht15_ev (hge_eval t20 (t + 1024) ht20_ev (by omega))]
    congr 1; split_ifs <;> (try simp_all); all_goals omega
  have ht26_ev : evalInt env M₀ t26 = some ((t + 1536 : ℕ) : ℤ) := by
    unfold t26
    rw [evalInt_or32_b htid_v (evalInt_const env M₀ 1536) (by omega) (by omega) (by decide) (by decide)]
    congr 1; exact_mod_cast nat_or_512_mul t 3 ht_lt (by decide)
  have hbody : ∀ (uTerm : SymTerm) (uVal : Nat) (hu_lt : uVal < 2048),
      evalInt env M₀ uTerm = some (uVal : ℤ) →
      uVal < w * 32 →
      let qv := uVal / w
      let rv := uVal % w
      let mv := cid.x * 64 + rv
      let u16 := SymTerm.app1 (Fn1.cvt false Width.w32 false Width.w16 Width.w16) uTerm
      let q16 := SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.u, width := Width.w16 }) u16 t8
      let q32 := SymTerm.app1 (Fn1.cvt false Width.w16 false Width.w32 Width.w32) q16
      let gqL := SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false Width.w32 false Width.w64 Width.w64) q32) t11
      let gqR := SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t11 (SymTerm.app1 (Fn1.cvt false Width.w32 false Width.w64 Width.w64) q32)
      let r64 := SymTerm.app1 (Fn1.cvt false Width.w32 false Width.w64 Width.w64) (SymTerm.app1 (Fn1.cvt false Width.w16 false Width.w32 Width.w32) (SymTerm.app2 (Fn2.ibin IBin.rem { basic := Basic.u, width := Width.w16 }) u16 t8))
      evalInt env M₀ gqL = some ((cid.y * 32 + qv : ℕ) : ℤ) ∧
      evalInt env M₀ gqR = some ((cid.y * 32 + qv : ℕ) : ℤ) ∧
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) r64 t13) = some (mv : ℤ) ∧
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t13 r64) = some (mv : ℤ) ∧
      evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t6 (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) t5 q32 (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t0 (SymTerm.app1 (Fn1.cvt false Width.w16 false Width.w32 Width.w32) (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w16 }) u16 (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w16 }) q16 t8))))) (SymTerm.const 4))) =
        some ((paramInt L 8 .w64 + ((cid.y * 128 : ℕ) : ℤ) * (padMN : ℤ) +
          ((((padMN : ℤ) * (qv : ℤ) + (mv : ℤ)) % 2 ^ 32) * 4)) % 2 ^ 64) := by
    intro uTerm uVal hu_lt hu_ev hu_in qv rv mv u16 q16 q32 gqL gqR r64
    have hqv_lt : qv < 32 := Nat.div_lt_of_lt_mul (by omega)
    have hrv_lt : rv < w := Nat.mod_lt uVal (by omega)
    have hqmul : qv * w ≤ uVal := Nat.div_mul_le_self uVal w
    have hsub_eq : (uVal : ℤ) - (qv : ℤ) * (w : ℤ) = (rv : ℤ) := by
      dsimp only [qv, rv]
      have hdm := Nat.div_add_mod uVal w
      have hdmZ : (w : ℤ) * ((uVal / w : ℕ) : ℤ) + ((uVal % w : ℕ) : ℤ) = (uVal : ℤ) := by exact_mod_cast hdm
      linarith
    have hu16 := evalInt_cvt_u32_u16 hu_ev (by omega) (by omega)
    have hqv_nn : (0 : ℤ) ≤ (qv : ℤ) := Int.natCast_nonneg _
    have hrv_nn : (0 : ℤ) ≤ (rv : ℤ) := Int.natCast_nonneg _
    have hmv_nn : (0 : ℤ) ≤ (mv : ℤ) := Int.natCast_nonneg _
    have hq16 : evalInt env M₀ q16 = some (qv : ℤ) := by
      have h1 := evalInt_div_u16 hu16 C.ht8 (by omega) (by omega) (by omega) (by omega)
      dsimp only [q16, qv]; rw [h1]; congr 1
    have hq32 := evalInt_cvt_u16_u32 hq16 hqv_nn (by omega)
    have hq64 := evalInt_cvt_u32_u64 hq32 hqv_nn (by omega)
    have hcy_lt : cid.y < 65536 := lt_trans hgrid.2.1 F.hny_lt
    have hgqL : evalInt env M₀ gqL = some ((cid.y * 32 + qv : ℕ) : ℤ) := by
      dsimp only [gqL]; rw [evalInt_add64 hq64 C.ht11]; congr 1; push_cast; omega
    have hgqR : evalInt env M₀ gqR = some ((cid.y * 32 + qv : ℕ) : ℤ) := by
      dsimp only [gqR]; rw [evalInt_add64 C.ht11 hq64]; congr 1; push_cast; omega
    have hrem16 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w16⟩) u16 t8) = some (rv : ℤ) := by
      have h1 := evalInt_rem_u16 hu16 C.ht8 (by omega) (by omega) (by omega) (by omega)
      dsimp only [rv]; rw [h1]; congr 1
    have hr32 := evalInt_cvt_u16_u32 hrem16 hrv_nn (by omega)
    have hr64 : evalInt env M₀ r64 = some (rv : ℤ) := evalInt_cvt_u32_u64 hr32 hrv_nn (by omega)
    have hmL : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) r64 t13) = some (mv : ℤ) := by
      rw [evalInt_add64 hr64 C.ht13]; congr 1; push_cast; omega
    have hmR : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t13 r64) = some (mv : ℤ) := by
      rw [evalInt_add64 C.ht13 hr64]; congr 1; push_cast; omega
    have hmul16 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w16⟩) q16 t8) = some ((qv : ℤ) * (w : ℤ)) :=
      evalInt_mulLo_s16 hq16 C.ht8 hqv_nn (by omega) (by omega) (by omega) (by nlinarith)
    have hsub16 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) u16 (.app2 (.ibin .mulLo ⟨.s, .w16⟩) q16 t8)) = some (rv : ℤ) := by
      rw [evalInt_sub_s16 hu16 hmul16 (by nlinarith) (by exact_mod_cast hqmul) (by omega), hsub_eq]
    have hsub32 := evalInt_cvt_u16_u32 hsub16 hrv_nn (by omega)
    have hm32 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t0 (.app1 (.cvt false .w16 false .w32 .w32) (.app2 (.ibin .sub ⟨.s, .w16⟩) u16 (.app2 (.ibin .mulLo ⟨.s, .w16⟩) q16 t8)))) = some (mv : ℤ) := by
      rw [evalInt_add32 C.ht0 hsub32]; congr 1; push_cast; omega
    have hmad : evalInt env M₀ (.app3 (.madLo ⟨.s, .w32⟩) t5 q32 _) = some (((padMN : ℤ) * (qv : ℤ) + (mv : ℤ)) % 2 ^ 32) :=
      evalInt_madLo32 C.ht5 hq32 hm32
    have hmul4 := evalInt_mulWide_u32 hmad (evalInt_const env M₀ 4)
      (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by decide) (by decide)
    have haddr0 := evalInt_add64 (bas := .s) C.ht6 hmul4
    have haddr : evalInt env M₀ (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t6
        (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 })
          (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) t5 q32
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t0
              (SymTerm.app1 (Fn1.cvt false Width.w16 false Width.w32 Width.w32)
                (SymTerm.app2 (Fn2.ibin IBin.sub { basic := Basic.s, width := Width.w16 }) u16
                  (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.s, width := Width.w16 }) q16 t8)))))
          (SymTerm.const 4))) =
        some ((paramInt L 8 .w64 + ((cid.y * 128 : ℕ) : ℤ) * (padMN : ℤ) +
          ((((padMN : ℤ) * (qv : ℤ) + (mv : ℤ)) % 2 ^ 32) * 4)) % 2 ^ 64) := by
      rw [haddr0]; congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    exact ⟨hgqL, hgqR, hmL, hmR, haddr⟩
  have finish_branch : ∀ (hgq : ℤ → Prop) (tGQ : SymTerm),
      evalInt env M₀ tGQ = some ((cid.y * 32 + q : ℕ) : ℤ) →
      q < 32 →
      evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) tGQ (.const 32)) = some (cid.y : ℤ) ∧
      evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) tGQ (.const 32)) = some (q : ℤ) := by
    intro _ tGQ htGQ hq_lt
    have hcy_lt : cid.y < 65536 := lt_trans hgrid.2.1 F.hny_lt
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg _
    have hdiv := evalInt_div_s64 (d := 32) htGQ (by omega) (by omega) (by decide) (by decide)
    have hrem := evalInt_rem_s64 (d := 32) htGQ (by omega) (by omega) (by decide) (by decide)
    exact ⟨by rw [hdiv]; congr 1; push_cast; omega, by rw [hrem]; congr 1; push_cast; omega⟩
  dsimp only [wr]
  generalize_proofs hslen
  have hs0123 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs0123 with rfl | rfl | rfl | rfl
  · revert hslen; rw [summary_eq]; intro _; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    refine ⟨?_, fun hu => ?_⟩
    · rw [holdsIn_iff_evalInt ht3_ev]; split_ifs <;> omega
    · obtain ⟨hgqL, _, hmL, _, haddr⟩ := hbody (.var .tid) t (by omega) htid_v (by simpa [u] using hu)
      have hq_lt : q < 32 := Nat.div_lt_of_lt_mul (by omega)
      have ht12 : evalInt env M₀ t12 = some ((cid.y * 32 + q : ℕ) : ℤ) := by
        dsimp only [t12, t10, t9, t7]; simpa [u, q] using hgqL
      obtain ⟨hd, hrm⟩ := finish_branch (fun _ => True) t12 ht12 hq_lt
      refine ⟨indicesAt_3_eq (v := 0) hd (by dsimp only [t7]; simpa [u, r, m] using hmL) hrm, ?_⟩
      dsimp only [t10, t9, t7]; simpa [u, q, r, m] using haddr
  · revert hslen; rw [summary_eq]; intro _; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    refine ⟨?_, fun hu => ?_⟩
    · rw [holdsIn_iff_evalInt ht15_ev]; split_ifs <;> omega
    · obtain ⟨_, hgqR, _, hmR, haddr⟩ := hbody t14 (t + 512) (by omega) ht14_ev (by simpa [u] using hu)
      have hq_lt : q < 32 := Nat.div_lt_of_lt_mul (by omega)
      have ht19 : evalInt env M₀ t19 = some ((cid.y * 32 + q : ℕ) : ℤ) := by
        dsimp only [t19, t18, t17, t16]; simpa [u, q] using hgqR
      obtain ⟨hd, hrm⟩ := finish_branch (fun _ => True) t19 ht19 hq_lt
      refine ⟨indicesAt_3_eq (v := 0) hd (by dsimp only [t16]; simpa [u, r, m] using hmR) hrm, ?_⟩
      dsimp only [t18, t17, t16]; simpa [u, q, r, m] using haddr
  · revert hslen; rw [summary_eq]; intro _; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    refine ⟨?_, fun hu => ?_⟩
    · rw [holdsIn_iff_evalInt ht21_ev]; split_ifs <;> omega
    · obtain ⟨_, hgqR, _, hmR, haddr⟩ := hbody t20 (t + 1024) (by omega) ht20_ev (by simpa [u] using hu)
      have hq_lt : q < 32 := Nat.div_lt_of_lt_mul (by omega)
      have ht25 : evalInt env M₀ t25 = some ((cid.y * 32 + q : ℕ) : ℤ) := by
        dsimp only [t25, t24, t23, t22]; simpa [u, q] using hgqR
      obtain ⟨hd, hrm⟩ := finish_branch (fun _ => True) t25 ht25 hq_lt
      refine ⟨indicesAt_3_eq (v := 0) hd (by dsimp only [t22]; simpa [u, r, m] using hmR) hrm, ?_⟩
      dsimp only [t24, t23, t22]; simpa [u, q, r, m] using haddr
  · revert hslen; rw [summary_eq]; intro _; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    have hg3 : evalInt env M₀ (.app2 (.pbin .and) t21 (.app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) t26 t2))) =
        some (if t + 1536 < w * 32 then 1 else 0) := by
      rw [evalInt_pbin_and ht21_ev (hge_eval t26 (t + 1536) ht26_ev (by omega))]
      congr 1; split_ifs <;> (try simp_all); all_goals omega
    refine ⟨?_, fun hu => ?_⟩
    · rw [holdsIn_iff_evalInt hg3]; split_ifs <;> omega
    · obtain ⟨_, hgqR, _, hmR, haddr⟩ := hbody t26 (t + 1536) (by omega) ht26_ev (by simpa [u] using hu)
      have hq_lt : q < 32 := Nat.div_lt_of_lt_mul (by omega)
      have ht30 : evalInt env M₀ t30 = some ((cid.y * 32 + q : ℕ) : ℤ) := by
        dsimp only [t30, t29, t28, t27]; simpa [u, q] using hgqR
      obtain ⟨hd, hrm⟩ := finish_branch (fun _ => True) t30 ht30 hq_lt
      refine ⟨indicesAt_3_eq (v := 0) hd (by dsimp only [t27]; simpa [u, r, m] using hmR) hrm, ?_⟩
      dsimp only [t29, t28, t27]; simpa [u, q, r, m] using haddr

private theorem summary_write_meta (s : Nat) (hs : s < summary.writes.length) :
    (summary.writes[s]'hs).loop = none ∧ (summary.writes[s]'hs).elem.view = 0 ∧
    (summary.writes[s]'hs).bytes = 4 ∧ (summary.writes[s]'hs).span = 1 := by
  revert hs; rw [summary_eq]; intro hs
  have hs4 : s < 4 := by simpa using hs
  interval_cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem writes_land_under_safe490 :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      SafeFromIssue490 sz →
      ∀ wr ∈ summary.writes, summary.WriteEventLands (memSpec (𝕜 := ℝ)) L M₀ sz s i cuts wr := by
  intro L M₀ sz s i cuts hL _ _ hpre _ hsafe wr hwr
  have F := extract_pre hL hpre
  obtain ⟨sIdx, hs_lt, rfl⟩ := List.mem_iff_getElem.mp hwr
  have hs4 : sIdx < 4 := by rw [summary_eq] at hs_lt; simpa using hs_lt
  intro cid t hgrid
  have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
  obtain ⟨hloop_none, hview0, hbytes4, hspan1⟩ := summary_write_meta sIdx hs_lt
  refine ⟨by rw [hloop_none]; trivial, fun iter hiter hgd layout hlay => ?_⟩
  rw [hloop_none] at hiter; subst hiter
  have henv_eq : cutIterEnv cuts L cid t (summary.writes[sIdx]'hs_lt).loop 0 = cutIterEnv cuts L cid t none 0 := by
    rw [hloop_none]
  rw [henv_eq] at hgd ⊢
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t 0
  obtain ⟨hgd_iff, hinfo⟩ := eval_write_s F he hgrid512 sIdx hs4
  have hu : t + 512 * sIdx < min (sz.MN - cid.x * 64) 64 * 32 := hgd_iff.mp hgd
  obtain ⟨hidx, haddr⟩ := hinfo hu
  obtain ⟨view, hv0, f_layout, hfl, hinSh, hptr⟩ := eval_output_out_addr F layout hlay
  refine ⟨view, by rw [hview0]; exact hv0, f_layout, hfl, _, hidx, _, haddr, by omega, by rw [hbytes4]; decide, Or.inl ?_⟩
  intro k hk
  rw [hspan1] at hk; obtain rfl : k = 0 := by omega
  set w := min (sz.MN - cid.x * 64) 64
  set u := t + 512 * sIdx
  set padMN := (sz.MN + 3) / 4 * 4
  have hcx_b : cid.x * 64 < sz.MN := by have := F.hgx_eq ▸ hgrid512.1; omega
  have hgy : cid.y < sz.G := F.hgy_eq ▸ hgrid512.2.1
  have hq_lt : u / w < 32 := Nat.div_lt_of_lt_mul (by omega)
  have hq_nn : (0 : ℤ) ≤ ((u / w : ℕ) : ℤ) := Int.natCast_nonneg _
  have hr_lt : u % w < w := Nat.mod_lt u (by omega)
  have hm_lt : cid.x * 64 + u % w < sz.MN := by omega
  have hsfk := F.hsfk_eq
  have hin : view.shape.InShape (bumpLast [(cid.y : ℤ), ((cid.x * 64 + u % w : ℕ) : ℤ), ((u / w : ℕ) : ℤ)] 0) := by
    simp only [bumpLast, Nat.cast_zero, add_zero]
    exact (hinSh _ _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hq_nn, by omega⟩⟩
  refine ⟨hin, fun e he_eq => ?_⟩
  simp only [bumpLast, Nat.cast_zero, add_zero] at he_eq
  refine ⟨_, _, .w32, hptr e _ _ _ he_eq, rfl, by rw [hspan1, hbytes4]; decide, ?_, Or.inl hspan1⟩
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  have hno_wrap : (padMN : ℤ) * ((u / w : ℕ) : ℤ) + ((cid.x * 64 + u % w : ℕ) : ℤ) < 2 ^ 32 := by
    have hsafe' : (padMN : ℤ) * 32 ≤ 2 ^ 32 := hsafe
    have hmn_le_pad : (sz.MN : ℤ) ≤ (padMN : ℤ) := by dsimp only [padMN]; omega
    have hq_le : ((u / w : ℕ) : ℤ) ≤ 31 := by omega
    have hm_ltZ : ((cid.x * 64 + u % w : ℕ) : ℤ) < (sz.MN : ℤ) := by exact_mod_cast hm_lt
    nlinarith
  have hmod_id : ((padMN : ℤ) * ((u / w : ℕ) : ℤ) + ((cid.x * 64 + u % w : ℕ) : ℤ)) % 2 ^ 32 =
      (padMN : ℤ) * ((u / w : ℕ) : ℤ) + ((cid.x * 64 + u % w : ℕ) : ℤ) :=
    Int.emod_eq_of_lt (by positivity) hno_wrap
  rw [hmod_id]
  congr 1; push_cast; ring

theorem one_writer_under_safe490 :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      SafeFromIssue490 sz →
      ∀ w1 ∈ summary.writes, ∀ w2 ∈ summary.writes,
      ∀ cid1 t1 iter1 cid2 t2 iter2,
        InGrid L summary.ntid cid1 t1 → InGrid L summary.ntid cid2 t2 →
        LoopSummary.InIteration w1.loop (cutThreadEnv cuts L cid1 t1) M₀ iter1 →
        LoopSummary.InIteration w2.loop (cutThreadEnv cuts L cid2 t2) M₀ iter2 →
        HoldsIn (cutIterEnv cuts L cid1 t1 w1.loop iter1) M₀ w1.guard →
        HoldsIn (cutIterEnv cuts L cid2 t2 w2.loop iter2) M₀ w2.guard →
        ∀ idx1 idx2,
          w1.elem.indicesAt (cutIterEnv cuts L cid1 t1 w1.loop iter1) M₀ = some idx1 →
          w2.elem.indicesAt (cutIterEnv cuts L cid2 t2 w2.loop iter2) M₀ = some idx2 →
          idx1 = idx2 →
          w1.site = w2.site ∧ cid1 = cid2 ∧ t1 = t2 ∧ iter1 = iter2 := by
  intro L M₀ sz s i cuts hL _ _ hpre _ _ w1 hw1 w2 hw2 cid1 t1 iter1 cid2 t2 iter2
    hg1 hg2 hi1 hi2 hgd1 hgd2 idx1 idx2 hidx1 hidx2 heq
  have F := extract_pre hL hpre
  obtain ⟨s1, hs1, rfl⟩ := List.mem_iff_getElem.mp hw1
  obtain ⟨s2, hs2, rfl⟩ := List.mem_iff_getElem.mp hw2
  have hs1' : s1 < 4 := by rw [summary_eq] at hs1; simpa using hs1
  have hs2' : s2 < 4 := by rw [summary_eq] at hs2; simpa using hs2
  have hl1 : (summary.writes[s1]'hs1).loop = none := (summary_write_meta s1 hs1).1
  have hl2 : (summary.writes[s2]'hs2).loop = none := (summary_write_meta s2 hs2).1
  rw [hl1] at hi1 hgd1 hidx1; subst hi1
  rw [hl2] at hi2 hgd2 hidx2; subst hi2
  have hg1' : InGrid L 512 cid1 t1 := by rwa [summary_ntid] at hg1
  have hg2' : InGrid L 512 cid2 t2 := by rwa [summary_ntid] at hg2
  obtain ⟨hiff1, hinfo1⟩ := eval_write_s F (envAgrees_cutIterEnv cuts L cid1 t1 0) hg1' s1 hs1'
  obtain ⟨hiff2, hinfo2⟩ := eval_write_s F (envAgrees_cutIterEnv cuts L cid2 t2 0) hg2' s2 hs2'
  have hu1 := hiff1.mp hgd1
  have hu2 := hiff2.mp hgd2
  obtain ⟨hi1_eq, _⟩ := hinfo1 hu1
  obtain ⟨hi2_eq, _⟩ := hinfo2 hu2
  rw [hi1_eq] at hidx1; injection hidx1 with hidx1
  rw [hi2_eq] at hidx2; injection hidx2 with hidx2
  rw [← hidx1, ← hidx2] at heq
  simp only [List.cons.injEq, and_true, Nat.cast_inj] at heq
  obtain ⟨hcy_eq, hm_eq, hq_eq⟩ := heq
  have hcz1 : cid1.z = 0 := by have := F.hgz_eq ▸ hg1'.2.2.1; omega
  have hcz2 : cid2.z = 0 := by have := F.hgz_eq ▸ hg2'.2.2.1; omega
  have hr1_lt : (t1 + 512 * s1) % min (sz.MN - cid1.x * 64) 64 < 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by have := F.hgx_eq ▸ hg1'.1; omega)) (Nat.min_le_right _ _)
  have hr2_lt : (t2 + 512 * s2) % min (sz.MN - cid2.x * 64) 64 < 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by have := F.hgx_eq ▸ hg2'.1; omega)) (Nat.min_le_right _ _)
  have hcx_eq : cid1.x = cid2.x := by omega
  have hr_eq : (t1 + 512 * s1) % min (sz.MN - cid1.x * 64) 64 = (t2 + 512 * s2) % min (sz.MN - cid2.x * 64) 64 := by omega
  have hcid_eq : cid1 = cid2 := by cases cid1; cases cid2; simp_all
  have hu_eq : t1 + 512 * s1 = t2 + 512 * s2 := by
    rw [← hcx_eq] at hq_eq hr_eq
    have d1 := Nat.div_add_mod (t1 + 512 * s1) (min (sz.MN - cid1.x * 64) 64)
    have d2 := Nat.div_add_mod (t2 + 512 * s2) (min (sz.MN - cid1.x * 64) 64)
    rw [hq_eq, hr_eq] at d1
    omega
  have ht1_lt : t1 < 512 := hg1'.2.2.2
  have ht2_lt : t2 < 512 := hg2'.2.2.2
  have hs_eq : s1 = s2 := by omega
  have ht_eq : t1 = t2 := by omega
  subst hs_eq
  exact ⟨rfl, hcid_eq, ht_eq, rfl⟩

theorem output_places_under_safe490 :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      SafeFromIssue490 sz →
      ∀ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout →
      ∀ view, layout.outputs[0]? = some view →
      ∀ e1 e2 : view.shape.Index,
        e1 ≠ e2 →
        ∀ p1 p2 : ℤ, ∀ w1 w2 : Width,
          view.CellAt params binding L M₀ e1 p1 w1 →
          view.CellAt params binding L M₀ e2 p2 w2 →
          p1 + w1.bytes ≤ p2 ∨ p2 + w2.bytes ≤ p1 := by
  intro L M₀ sz s i cuts hL _ _ hpre _ _ layout hlay view hv0 e1 e2 hne p1 p2 w1 w2 hc1 hc2
  have F := extract_pre hL hpre
  obtain ⟨view', hv0', f_layout, hfl, _, hptr⟩ := eval_output_out_addr F layout hlay
  dsimp only [MemSpec.of, memSpec, transpose_fp32_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rw [hv0'] at hv0; injection hv0 with hv_eq; subst hv_eq
  rcases hc1 with ⟨f1, hf1, t1, hev1, hw1⟩
  rcases hc2 with ⟨f2, hf2, t2, hev2, hw2⟩
  rw [hfl] at hf1 hf2; injection hf1 with hf1; injection hf2 with hf2; subst hf1 hf2
  change some _ = some view' at hv0'
  injection hv0' with hv0'
  subst hv0'
  rcases e1 with ⟨⟨g1, hg1⟩, ⟨m1, hm1⟩, ⟨k1, hk1⟩, ⟨⟩⟩
  rcases e2 with ⟨⟨g2, hg2⟩, ⟨m2, hm2⟩, ⟨k2, hk2⟩, ⟨⟩⟩
  have he1 := hptr ⟨⟨g1, hg1⟩, ⟨m1, hm1⟩, ⟨k1, hk1⟩, ⟨⟩⟩ g1 m1 k1 rfl
  have he2 := hptr ⟨⟨g2, hg2⟩, ⟨m2, hm2⟩, ⟨k2, hk2⟩, ⟨⟩⟩ g2 m2 k2 rfl
  have hp1_eq := Option.some.inj (hev1.symm.trans he1)
  have hp2_eq := Option.some.inj (hev2.symm.trans he2)
  injection hp1_eq with hp1 ht1; injection hp2_eq with hp2 ht2
  subst hp1 hp2 ht1 ht2
  simp only [SrcType.ptxWidth, Numerics.FloatFormat.regWidth?, Numerics.FloatFormat.fp32, Option.some.injEq] at hw1 hw2
  subst hw1 hw2
  have hsfk : sz.SFK = 32 := F.hsfk_eq
  have hk1_lt : k1 < 32 := hsfk ▸ hk1
  have hk2_lt : k2 < 32 := hsfk ▸ hk2
  have hpad : sz.MN ≤ (sz.MN + 3) / 4 * 4 := by omega
  have hne_idx : g1 ≠ g2 ∨ m1 ≠ m2 ∨ k1 ≠ k2 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hne rfl
  have hlin_ne : ((g1 : ℤ) * 32 + (k1 : ℤ)) * (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) + (m1 : ℤ) ≠
      ((g2 : ℤ) * 32 + (k2 : ℤ)) * (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) + (m2 : ℤ) := by
    intro heq
    have hm_mod : (m1 : ℤ) = (m2 : ℤ) := by
      have h1 : (m1 : ℤ) < (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) := by omega
      have h2 : (m2 : ℤ) < (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) := by omega
      have hsub : (((g1 : ℤ) * 32 + (k1 : ℤ)) - ((g2 : ℤ) * 32 + (k2 : ℤ))) * (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) = (m2 : ℤ) - (m1 : ℤ) := by
        rw [sub_mul]; linarith
      have hdvd : ((((sz.MN + 3) / 4 * 4 : ℕ) : ℤ)) ∣ ((m2 : ℤ) - (m1 : ℤ)) :=
        ⟨(g1 : ℤ) * 32 + (k1 : ℤ) - ((g2 : ℤ) * 32 + (k2 : ℤ)), by rw [mul_comm]; exact hsub.symm⟩
      rcases hdvd with ⟨q, hq⟩
      have : q = 0 := by nlinarith
      subst this; omega
    have hpad_pos : (0 : ℤ) < (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) := by omega
    have hgk : (g1 : ℤ) * 32 + (k1 : ℤ) = (g2 : ℤ) * 32 + (k2 : ℤ) := by nlinarith
    rcases hne_idx with h | h | h <;> omega
  simp only [Width.bytes]
  omega

/-- Semantic coverage of every output element `(g, m, k)` of `output.out` under `SafeFromIssue490`. -/
theorem elements_covered_under_safe490 :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      SafeFromIssue490 sz →
      ∀ (g m k : ℕ), g < sz.G → m < sz.MN → k < sz.SFK →
        ∃ (sIdx : Fin 4) (cid : Dim3) (t : ℕ),
          let wr := summary.writes[sIdx.val]'(by rw [summary_eq]; exact sIdx.isLt)
          InGrid L summary.ntid cid t ∧
          HoldsIn (cutIterEnv cuts L cid t none 0) M₀ wr.guard ∧
          wr.elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ = some [(g : ℤ), (m : ℤ), (k : ℤ)] := by
  intro L M₀ sz s i cuts hL _ _ hpre _ _ g m k hg hm hk
  have F := extract_pre hL hpre
  let cx := m / 64
  let r := m % 64
  let w := min (sz.MN - cx * 64) 64
  have hcx_lt : cx < (sz.MN + 63) / 64 := by omega
  have hr_lt : r < w := by omega
  have hw_le : w ≤ 64 := Nat.min_le_right _ _
  have hk_lt : k < 32 := F.hsfk_eq ▸ hk
  let u := k * w + r
  have hu_lt : u < w * 32 := by dsimp only [u]; nlinarith
  have hu_2048 : u < 2048 := by dsimp only [u]; nlinarith
  let sIdx : Fin 4 := ⟨u / 512, by omega⟩
  let t : ℕ := u % 512
  let cid : Dim3 := ⟨cx, g, 0⟩
  have hgrid512 : InGrid L 512 cid t := ⟨F.hgx_eq.symm ▸ hcx_lt, F.hgy_eq.symm ▸ hg, by rw [F.hgz_eq]; exact Nat.zero_lt_one, by omega⟩
  have hgrid : InGrid L summary.ntid cid t := by rwa [summary_ntid]
  refine ⟨sIdx, cid, t, hgrid, ?_⟩
  obtain ⟨hiff, hinfo⟩ := eval_write_s F (envAgrees_cutIterEnv cuts L cid t 0) hgrid512 sIdx.val sIdx.isLt
  have hu_eq : t + 512 * sIdx.val = u := by dsimp only [t, sIdx]; omega
  have hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (summary.writes[sIdx.val]'(by rw [summary_eq]; exact sIdx.isLt)).guard :=
    hiff.mpr (by rw [hu_eq]; exact hu_lt)
  obtain ⟨hidx, _⟩ := hinfo (by rw [hu_eq]; exact hu_lt)
  have hq_eq : u / w = k := by
    have := Nat.mul_add_div (by omega : 0 < w) k r
    rw [Nat.div_eq_of_lt hr_lt, add_zero] at this
    simpa [u, Nat.mul_comm] using this
  have hr_eq : u % w = r := by
    have := Nat.mul_add_mod w k r
    rw [Nat.mod_eq_of_lt hr_lt] at this
    simpa [u, Nat.mul_comm] using this
  have hm_eq : cx * 64 + r = m := by dsimp only [cx, r]; omega
  refine ⟨hgd, ?_⟩
  rw [hu_eq, hq_eq, hr_eq, hm_eq] at hidx
  exact hidx

/-- Under `AlignedInput16` (`sf % 16 = 0`), every 128-bit `ld.global.nc.v4.u32` load at site 26
(`summary.reads[0]`) is 16-byte aligned. -/
theorem vector_aligned_under_aligned_spec :
    ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
      AlignedInput16 L →
      ∀ cid t, InGrid L summary.ntid cid t →
        HoldsIn (cutIterEnv cuts L cid t none 0) M₀ t31 →
        ∃ addr, evalInt (cutIterEnv cuts L cid t none 0) M₀ t32 = some addr ∧ addr % 16 = 0 := by
  intro L M₀ sz s i cuts hL _ _ hpre halign cid t hgrid _
  have F := extract_pre hL hpre
  have hgrid512 : InGrid L 512 cid t := by rwa [summary_ntid] at hgrid
  have C := eval_core F (envAgrees_cutIterEnv cuts L cid t 0) hgrid512
  refine ⟨_, C.ht32, ?_⟩
  have hdiv16 : (16 : ℤ) ∣ (2 ^ 64 : ℤ) := ⟨2 ^ 60, by decide⟩
  have h1 : (paramInt L 0 .w64 + ((cid.y * sz.MN + cid.x * 64) * 32 + t * 4 : ℕ) * 4) % 2 ^ 64 % 16 =
      (paramInt L 0 .w64 + ((cid.y * sz.MN + cid.x * 64) * 32 + t * 4 : ℕ) * 4) % 16 :=
    Int.emod_emod_of_dvd _ hdiv16
  rw [h1]
  have halign' : paramInt L 0 .w64 % 16 = 0 := halign
  push_cast; omega

/-! ## 6. Layer 3 — Formal Concrete Counterexample Disproofs (Issues #490 and #518) -/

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
    (hc_eq : ∃ val : ℝ, c = ⟨.w32, .num .fp32 (val : ExtReal ℝ)⟩) :
    MemIntFits (writeRange Mem.empty base 4 c n) := by
  obtain ⟨val, rfl⟩ := hc_eq
  set M := writeRange Mem.empty base 4 ⟨.w32, .num .fp32 (val : ExtReal ℝ)⟩ n
  have hrd_form : ∀ (b : Addr) (c : Cell ℝ), M.rd b = some c → c = ⟨.w32, .num .fp32 (val : ExtReal ℝ)⟩ := by
    intro b c hc
    rcases rd_writeRange_cases Mem.empty base 4 ⟨.w32, .num .fp32 (val : ExtReal ℝ)⟩ n b with h | h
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
    | some c =>
      have hc := hrd_form a c hrd; subst hc; simp [hrd] at h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2
      simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2
      cases w <;> decide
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

/-! ### 6a. Disproof of DeepGEMM Issue #490 (32-bit `madLo_s32` overflow in `transpose_fp32`) -/

private def paramMem490 : Mem ℝ :=
  ((Mem.empty
    |>.wr 0  (some ⟨.w64, .int 4096⟩))
    |>.wr 8  (some ⟨.w64, .int 17592186044416⟩))
    |>.wr 16 (some ⟨.w32, .int 134217732⟩)

private def L490 : Launch ℝ := {
  param := paramMem490
  nctaid := ⟨2097153, 1, 1⟩
  ntid := some ⟨512, 1, 1⟩
}

private noncomputable def v490 : ℝ := 1 / 128
private noncomputable def c490 : Cell ℝ := ⟨.w32, .num .fp32 (v490 : ExtReal ℝ)⟩
private def N490 : Nat := 134217732 * 32

private noncomputable def M490 : Mem ℝ :=
  writeRange Mem.empty 4096 4 c490 N490

private def sz490 : Sizes := { G := 1, MN := 134217732, SFK := 32 }
private def s490 : (memSpec (𝕜 := ℝ)).State sz490 := ()
private noncomputable def i490 : (memSpec (𝕜 := ℝ)).In sz490 := { sf := fun _ _ _ => v490 }

private theorem memIntFits_M490 : MemIntFits M490 :=
  memIntFits_writeRange_fp32 4096 N490 c490 ⟨v490, rfl⟩

private theorem load_M490 (m k : Nat) (hm : m < 134217732) (hk : k < 32) :
    MemRead.load M490 (4096 + (m * 32 + k) * 4) .w32 = some (.num .fp32 (v490 : ExtReal ℝ)) :=
  load_of_rd_some (rd_writeRange_hit Mem.empty 4096 4 c490 (by decide) N490 (m * 32 + k) (by dsimp [N490]; omega))

private theorem pre_490_aux (M : Mem ℝ)
    (hload : ∀ m k, m < 134217732 → k < 32 →
      MemRead.load M (4096 + (m * 32 + k) * 4) .w32 = some (.num .fp32 (v490 : ExtReal ℝ)))
    (i0 : MemRead.intAt? paramMem490 0 .w64 = some 4096)
    (i16 : MemRead.intAt? paramMem490 16 .w32 = some 134217732) :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, transpose_fp32_spec, sz490, s490, i490,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower]
  refine ⟨fun _ _ _ => by simp [v490, Spec.Numerics.sigmaRange]; norm_num, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟨g, hg⟩, ⟨m, hm⟩, ⟨k, hk⟩, ⟨⟩⟩
    obtain rfl : g = 0 := by omega
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none, cast_eq]
    have hload_hit := hload m k hm hk
    have hev : eval binding params L490 M
        (Layout.Expr.var "sf" + ((Layout.Expr.lit 0 * Layout.Expr.var "mn" + Layout.Expr.lit (m : ℤ)) * Layout.Expr.var "SF_K" + Layout.Expr.lit (k : ℤ))) =
        some (.pointer (4096 + ((m * 32 + k : ℕ) : ℤ) * 4) (.float .fp32)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i0, i16]
      push_cast; ring
    change SrcValue.Same (deref M (eval binding params L490 M
        (Layout.Expr.var "sf" + ((Layout.Expr.lit 0 * Layout.Expr.var "mn" + Layout.Expr.lit (m : ℤ)) * Layout.Expr.var "SF_K" + Layout.Expr.lit (k : ℤ))))) _
    rw [hev]
    have hpos : ¬ (4096 + ((m * 32 + k : ℕ) : ℤ) * 4 < 0) := by omega
    have htoNat : (4096 + ((m * 32 + k : ℕ) : ℤ) * 4).toNat = 4096 + (m * 32 + k) * 4 := by omega
    simp only [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.fp32, hpos, ↓reduceIte, htoNat, hload_hit, Option.bind_some, SrcType.decode, SrcValue.Same]
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i16]
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490]
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i16]
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490, i16]; norm_num
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L490]

private theorem not_writes_land_issue490_aux (M : Mem ℝ)
    (hL_fits : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L490)
    (hM_fits : MemIntFits M)
    (hSpec : (memSpec (𝕜 := ℝ)).Specialized L490)
    (hPre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M)
    (i8 : MemRead.intAt? paramMem490 8 .w64 = some 17592186044416) :
    ¬ summary.WritesLand (memSpec (𝕜 := ℝ)) := by
  intro hWL
  have F := extract_pre hL_fits hPre
  have hcuts : summary.CutValSatisfies L490 M zeroCutVal := summary.cutValSatisfies_of_nil (by rw [summary_eq])
  let wr0 := summary.writes[0]'(by rw [summary_eq]; simp)
  have hwr0_mem : wr0 ∈ summary.writes := List.getElem_mem _
  let cid : Dim3 := ⟨2097152, 0, 0⟩
  have hmn490 : sz490.MN = 134217732 := rfl
  have hg490 : sz490.G = 1 := rfl
  have hsfk490 : sz490.SFK = 32 := rfl
  have hcx490 : cid.x = 2097152 := rfl
  have hcy490 : cid.y = 0 := rfl
  have hcz490 : cid.z = 0 := rfl
  have hgx490 : L490.nctaid.x = 2097153 := rfl
  have hgy490 : L490.nctaid.y = 1 := rfl
  have hgz490 : L490.nctaid.z = 1 := rfl
  have hgrid512 : InGrid L490 512 cid 127 := ⟨by rw [hcx490, hgx490]; omega, by rw [hcy490, hgy490]; omega, by rw [hcz490, hgz490]; omega, by omega⟩
  have hgrid : InGrid L490 summary.ntid cid 127 := by rwa [summary_ntid]
  let env := cutIterEnv zeroCutVal L490 cid 127 none 0
  have he : EnvAgrees L490 cid 127 env := envAgrees_cutIterEnv zeroCutVal L490 cid 127 0
  obtain ⟨hgd_iff, hinfo⟩ := eval_write_s F he hgrid512 0 (by decide)
  have hgd : HoldsIn env M wr0.guard := hgd_iff.mpr (by rw [hmn490, hcx490]; omega)
  obtain ⟨hidx_ev, haddr_ev⟩ := hinfo (by rw [hmn490, hcx490]; omega)
  obtain ⟨_, hland⟩ := hWL L490 M sz490 s490 i490 zeroCutVal hL_fits hM_fits hSpec hPre hcuts wr0 hwr0_mem cid 127 hgrid
  obtain ⟨layout, hlay⟩ : ∃ l, ((memSpec (𝕜 := ℝ)).spec sz490).Layout = some l := ⟨_, rfl⟩
  have hwr0_loop : wr0.loop = none := by
    dsimp only [wr0]; generalize_proofs hp; revert hp; rw [summary_eq]; intro _; rfl
  obtain ⟨view, hv0, f_layout, hfl, idx, hidx, start, hstart, _, _, hrun⟩ :=
    hland 0 (by rw [hwr0_loop]; rfl) (by rw [hwr0_loop]; exact hgd) layout hlay
  rw [hwr0_loop] at hidx hstart
  rw [hidx_ev] at hidx; injection hidx with hidx_eq; subst hidx_eq
  rw [haddr_ev] at hstart; injection hstart with hstart_eq; subst hstart_eq
  obtain ⟨view0, hv0', f0, hfl0, hinSh, hptr⟩ := eval_output_out_addr F layout hlay
  have hwr0_view : wr0.elem.view = 0 := by
    dsimp only [wr0]; generalize_proofs hp; revert hp; rw [summary_eq]; intro _; rfl
  rw [hwr0_view] at hv0; rw [hv0'] at hv0; injection hv0 with hv_eq; subst hv_eq
  rw [hfl0] at hfl; injection hfl with hfl_eq; subst hfl_eq
  have hwr0_span : wr0.span = 1 := by
    dsimp only [wr0]; generalize_proofs hp; revert hp; rw [summary_eq]; intro _; rfl
  have hmin_eq : min (sz490.MN - cid.x * 64) 64 = 4 := by
    have h : min (134217732 - 2097152 * 64) 64 = 4 := by omega
    rwa [hmn490, hcx490]
  have hpad_eq : (sz490.MN + 3) / 4 * 4 = 134217732 := by rw [hmn490]
  have hq_eq : (127 + 512 * 0) / min (sz490.MN - cid.x * 64) 64 = 31 := by rw [hmin_eq]
  have hr_eq : (127 + 512 * 0) % min (sz490.MN - cid.x * 64) 64 = 3 := by rw [hmin_eq]
  have hm_eq : cid.x * 64 + (127 + 512 * 0) % min (sz490.MN - cid.x * 64) 64 = 134217731 := by rw [hr_eq, hcx490]
  have hin : view0.shape.InShape (bumpLast [(cid.y : ℤ), ((cid.x * 64 + (127 + 512 * 0) % min (sz490.MN - cid.x * 64) 64 : ℕ) : ℤ), (((127 + 512 * 0) / min (sz490.MN - cid.x * 64) 64 : ℕ) : ℤ)] 0) := by
    simp only [bumpLast, Nat.cast_zero, add_zero]
    rw [hm_eq, hq_eq, hcy490]
    exact (hinSh _ _ _).mpr ⟨⟨by omega, by rw [hg490]; omega⟩,
      ⟨by omega, by rw [hmn490]; omega⟩,
      ⟨by omega, by rw [hsfk490]; omega⟩⟩
  rcases hrun with hrun | ⟨_, hpad⟩
  · obtain ⟨e, he_eq⟩ := hin.exists_toInts
    obtain ⟨p, target, w_t, hev, hw_t, _, hstart_p, _⟩ := (hrun 0 (by rw [hwr0_span]; decide)).2 e he_eq
    have hev0 := hptr e _ _ _ (by simp only [bumpLast, Nat.cast_zero, add_zero] at he_eq; exact he_eq)
    dsimp only [MemSpec.of, memSpec] at hev
    have hpeq := Option.some.inj (hev.symm.trans hev0)
    injection hpeq with hp_eq _; subst hp_eq
    have hout_v : paramInt L490 8 .w64 = 17592186044416 := by simp [paramInt, L490, Mem.intAt?, i8]
    rw [hout_v, hm_eq, hq_eq, hpad_eq, hcy490] at hstart_p
    omega
  · exact (hpad 0 (by rw [hwr0_span]; decide)).1 hin

/-- Concrete counterexample proving `¬ summary.WritesLand (memSpec (𝕜 := ℝ))` due to upstream
32-bit integer overflow in `smxx_layout.cuh:67` (DeepGEMM Issue #490):
`G = 1, MN = 134217732 (= 2^27 + 4), SFK = 32` satisfies `LaunchFits`, `MemIntFits`, `Specialized`,
`AlignedInput16`, and `LoweredSpec.pre`, violating ONLY `SafeFromIssue490`; CTA `(2097152, 0, 0)`,
thread `127` writes `out[0, 134217731, 31]` to `out + 508` instead of `out + 17179869692`. -/
theorem not_writes_land_issue490 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L490 ∧
    MemIntFits M490 ∧
    (memSpec (𝕜 := ℝ)).Specialized L490 ∧
    AlignedInput16 L490 ∧
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M490 ∧
    ¬ summary.WritesLand (memSpec (𝕜 := ℝ)) := by
  have r0  : paramMem490.rd 0  = some ⟨.w64, .int 4096⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r8  : paramMem490.rd 8  = some ⟨.w64, .int 17592186044416⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r16 : paramMem490.rd 16 = some ⟨.w32, .int 134217732⟩ := by simp [paramMem490, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have i0  := intAt?_of_rd_int r0
  have i8  := intAt?_of_rd_int r8
  have i16 := intAt?_of_rd_int r16
  have mk_pfit : ∀ {off : Nat} {w : Width} {z : ℤ},
      MemRead.intAt? paramMem490 off w = some z → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L490 off w ∧ 0 ≤ paramInt L490 off w ∧ paramInt L490 off w < 2 ^ w.bits := by
    intro off w z hz h0 hlt
    exact ⟨by simp [ParamFits, L490, hz], by simp [paramInt, L490, Mem.intAt?, hz, h0], by simp [paramInt, L490, Mem.intAt?, hz, hlt]⟩
  have hL_fits : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L490 := by
    refine ⟨rfl, by rw [summary_ntid]; rfl, by dsimp [L490]; omega, by dsimp [L490]; omega, by dsimp [L490]; omega, ?_⟩
    intro p hp; rw [summary_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl (mk_pfit i16.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i0.2 (by omega) (by dsimp [Width.bits]; norm_num))
    · exact Or.inl (mk_pfit i8.2 (by omega) (by dsimp [Width.bits]; norm_num))
  have hM_fits : MemIntFits M490 := memIntFits_M490
  have hSpec : (memSpec (𝕜 := ℝ)).Specialized L490 := fun _ hd => nomatch hd
  have hAlign : AlignedInput16 L490 := by simp [AlignedInput16, paramInt, L490, Mem.intAt?, i0.2]
  have hPre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz490) params binding L490).pre s490 i490 M490 :=
    pre_490_aux M490 load_M490 i0.2 i16.2
  exact ⟨hL_fits, hM_fits, hSpec, hAlign, hPre, not_writes_land_issue490_aux M490 hL_fits hM_fits hSpec hPre i8.2⟩

/-! ### 6b. Disproof of DeepGEMM Issue #518 (unaligned 128-bit vector load on 4B-aligned FP32 slice) -/

/-- 16-byte alignment obligation for site 26's 128-bit `ld.global.nc.v4.u32` global load (`t32`). -/
def VectorAligned16 : Prop :=
  ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal),
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
    ∀ cid t, InGrid L summary.ntid cid t →
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ t31 →
      ∀ addr, evalInt (cutIterEnv cuts L cid t none 0) M₀ t32 = some addr → addr % 16 = 0

private def paramMem518 : Mem ℝ :=
  ((Mem.empty
    |>.wr 0  (some ⟨.w64, .int 4100⟩))
    |>.wr 8  (some ⟨.w64, .int 65536⟩))
    |>.wr 16 (some ⟨.w32, .int 4⟩)

private def L518 : Launch ℝ := {
  param := paramMem518
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨512, 1, 1⟩
}

private noncomputable def M518 : Mem ℝ :=
  writeRange Mem.empty 4100 4 ⟨.w32, .num .fp32 (((1 / 128 : ℝ) : ExtReal ℝ))⟩ (4 * 32)

private def sz518 : Sizes := { G := 1, MN := 4, SFK := 32 }
private def s518 : (memSpec (𝕜 := ℝ)).State sz518 := ()
private noncomputable def i518 : (memSpec (𝕜 := ℝ)).In sz518 := { sf := fun _ _ _ => 1 / 128 }

/-- Concrete counterexample proving `¬ VectorAligned16` on a valid `memSpec` launch with a
4-byte-aligned FP32 slice `sf = 4100` (`4100 % 16 = 4 ≠ 0`, DeepGEMM Issue #518): CTA `(0, 0, 0)`,
thread `0` issues `ld.global.nc.v4.u32` (site 26) at misaligned address `4100`. -/
theorem not_vector_aligned_issue518 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L518 ∧
    MemIntFits M518 ∧
    (memSpec (𝕜 := ℝ)).Specialized L518 ∧
    SafeFromIssue490 sz518 ∧
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz518) params binding L518).pre s518 i518 M518 ∧
    ¬ VectorAligned16 := by
  have r0  : paramMem518.rd 0  = some ⟨.w64, .int 4100⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r8  : paramMem518.rd 8  = some ⟨.w64, .int 65536⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have r16 : paramMem518.rd 16 = some ⟨.w32, .int 4⟩ := by simp [paramMem518, Mem.rd_wr_ne, Mem.rd_wr_eq]
  have i0  := intAt?_of_rd_int r0
  have i8  := intAt?_of_rd_int r8
  have i16 := intAt?_of_rd_int r16
  have mk_pfit : ∀ {off : Nat} {w : Width} {z : ℤ},
      MemRead.intAt? paramMem518 off w = some z → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L518 off w ∧ 0 ≤ paramInt L518 off w ∧ paramInt L518 off w < 2 ^ w.bits := by
    intro off w z hz h0 hlt
    exact ⟨by simp [ParamFits, L518, hz], by simp [paramInt, L518, Mem.intAt?, hz, h0], by simp [paramInt, L518, Mem.intAt?, hz, hlt]⟩
  have hL_fits : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L518 := by
    refine ⟨rfl, by rw [summary_ntid]; rfl, by decide, by decide, by decide, ?_⟩
    intro p hp; rw [summary_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl (mk_pfit i16.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i0.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i8.2 (by decide) (by decide))
  have hM_fits : MemIntFits M518 := memIntFits_writeRange_fp32 4100 (4 * 32) _ ⟨1 / 128, rfl⟩
  have hSpec : (memSpec (𝕜 := ℝ)).Specialized L518 := fun _ hd => nomatch hd
  have hSafe490 : SafeFromIssue490 sz518 := by simp [SafeFromIssue490, sz518]
  have hPre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz518) params binding L518).pre s518 i518 M518 := by
    dsimp only [MemSpec.of, memSpec, LoweredSpec.of, transpose_fp32_spec, sz518, s518, i518,
      Spec.TensorLayout.withAllocation, Spec.Lowering.lower]
    refine ⟨fun _ _ _ => by simp [Spec.Numerics.sigmaRange]; norm_num, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨g, hg⟩, ⟨m, hm⟩, ⟨k, hk⟩, ⟨⟩⟩
      obtain rfl : g = 0 := by omega
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none, cast_eq]
      have hidx_lt : m * 32 + k < 4 * 32 := by omega
      have hload_hit : MemRead.load M518 (4100 + (m * 32 + k) * 4) .w32 = some (.num .fp32 (((1 / 128 : ℝ) : ExtReal ℝ))) :=
        load_of_rd_some (rd_writeRange_hit Mem.empty 4100 4 _ (by decide) (4 * 32) (m * 32 + k) hidx_lt)
      have hev : eval binding params L518 M518
          (Layout.Expr.var "sf" + ((Layout.Expr.lit 0 * Layout.Expr.var "mn" + Layout.Expr.lit (m : ℤ)) * Layout.Expr.var "SF_K" + Layout.Expr.lit (k : ℤ))) =
          some (.pointer (4100 + ((m * 32 + k : ℕ) : ℤ) * 4) (.float .fp32)) := by
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L518, i0.2, i16.2]
        push_cast; ring
      change SrcValue.Same (deref M518 (eval binding params L518 M518
          (Layout.Expr.var "sf" + ((Layout.Expr.lit 0 * Layout.Expr.var "mn" + Layout.Expr.lit (m : ℤ)) * Layout.Expr.var "SF_K" + Layout.Expr.lit (k : ℤ))))) _
      rw [hev]
      have hpos : ¬ (4100 + ((m * 32 + k : ℕ) : ℤ) * 4 < 0) := by omega
      have htoNat : (4100 + ((m * 32 + k : ℕ) : ℤ) * 4).toNat = 4100 + (m * 32 + k) * 4 := by omega
      simp only [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
        Numerics.FloatFormat.fp32, hpos, ↓reduceIte, htoNat, hload_hit, Option.bind_some, SrcType.decode, SrcValue.Same]
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L518, i16.2]
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L518]
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L518, i16.2]
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L518, i16.2]; norm_num
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L518]
  refine ⟨hL_fits, hM_fits, hSpec, hSafe490, hPre, ?_⟩
  intro hVA
  have F := extract_pre hL_fits hPre
  let cid : Dim3 := ⟨0, 0, 0⟩
  have hgrid512 : InGrid L518 512 cid 0 := ⟨by decide, by decide, by decide, by decide⟩
  have hgrid : InGrid L518 summary.ntid cid 0 := by rwa [summary_ntid]
  have C := eval_core F (envAgrees_cutIterEnv zeroCutVal L518 cid 0 0) hgrid512
  have hgd : HoldsIn (cutIterEnv zeroCutVal L518 cid 0 none 0) M518 t31 := C.ht31.mpr (by decide)
  have hmod := hVA L518 M518 sz518 s518 i518 zeroCutVal hL_fits hM_fits hSpec hPre cid 0 hgrid hgd _ C.ht32
  have hsf_v : paramInt L518 0 .w64 = 4100 := by simp [paramInt, L518, Mem.intAt?, i0.2]
  simp only [hsf_v, cid, sz518] at hmod
  omega

end Counterexamples

/-! ## 7. Axiom Audit -/

#print axioms view_forms
#print axioms cuts_hold
#print axioms read_events_land
#print axioms writes_land_under_safe490
#print axioms one_writer_under_safe490
#print axioms output_places_under_safe490
#print axioms elements_covered_under_safe490
#print axioms vector_aligned_under_aligned_spec
#print axioms not_writes_land_issue490
#print axioms not_vector_aligned_issue518

end DeepGEMM.transpose_fp32.sm100_ef090e4942.Structural
