import DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for DeepGEMM
`sm100_bmn_bnk_mn_gemm_impl` (`sm100_8d39e869b6`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN9deep_gemm26sm100_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj128ELj128ELj4ELj128EEEvj14CUtensorMap_stS1_S1_
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bmk_bnk_mn
  (sm100_bmn_bnk_mn_gemm_impl_spec)

namespace DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 3)
private def t1 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.const 7)
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 32)
private def t3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (t2)
private def t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 2)) (SymTerm.const 3)
private def t5 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t4) (SymTerm.const 7)
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 32)) (SymTerm.const 128))
private def t7 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t6) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t6) (SymTerm.var (Var.tmapDim 320 1)))
private def t8 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t3)
private def t9 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t6)
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t9) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 320 1)) (SymTerm.const 4)) (SymTerm.const 4))
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 1))) (SymTerm.const 0)
private def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 0))) (SymTerm.const 0)
private def t13 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t12) (SymTerm.const 0)) (SymTerm.const 127)) (SymTerm.const 5)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t11) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t13)) (SymTerm.const 0)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 32)) (t2)
private def t16 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t15)
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t11) (SymTerm.const 32)
private def t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t13)) (SymTerm.const 0)
private def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 64)) (t2)
private def t20 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t19)
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t11) (SymTerm.const 64)
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t13)) (SymTerm.const 0)
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 96)) (t2)
private def t24 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t23)
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t11) (SymTerm.const 96)
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t13)) (SymTerm.const 0)
private def t27 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4)
private def t28 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (t27)) (SymTerm.const 3)
private def t29 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t28) (SymTerm.const 0))
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 64)
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
private def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t30) (t31)
private def t33 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 0)
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t27) (SymTerm.const 9)) (t30)) (SymTerm.const 4294966784)
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)) (SymTerm.const 128)
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t5) (t34)) (t35)
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t32)) (SymTerm.const 2)
private def t38 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (t28) (SymTerm.const 8)) (SymTerm.const 1))
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t38) (SymTerm.const 1)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t39) (SymTerm.const 1)
private def t41 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t38)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t39) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t39))) (SymTerm.const 4294967295))
private def t42 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t35)
private def t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 0))) (SymTerm.const 64)
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t27)) (SymTerm.const 512))) (SymTerm.const 512)) (SymTerm.const 512)
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t42) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t4)) (SymTerm.const 128))) (t44)
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t31))
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t1) (t34)) (t35)
private def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t42) (t44)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t0)) (SymTerm.const 128))

private theorem summary_eq : summary =
  { ntid := 128
    params := [(0, Width.w32)]
    writes := [
  { site := 333
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t3) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t3) (SymTerm.var (Var.tmapDim 320 0)))) (t7)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 320)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t8) (SymTerm.const 4))) (t10)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t8] }
    loop := none
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 0
    writerInst := [(Var.boxElem, t14)]
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t14) (SymTerm.const 4096), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t14) (SymTerm.const 32)) (SymTerm.const 128))), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t11) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t14) (SymTerm.const 32)))] },
  { site := 399
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t15) (SymTerm.var (Var.tmapDim 320 0)))) (t7)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 320)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t16) (SymTerm.const 4))) (t10)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t16] }
    loop := none
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 0
    writerInst := [(Var.boxElem, t18)]
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t18) (SymTerm.const 4096), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t18) (SymTerm.const 32)) (SymTerm.const 128))), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t18) (SymTerm.const 32)))] },
  { site := 458
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t19) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t19) (SymTerm.var (Var.tmapDim 320 0)))) (t7)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 320)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t20) (SymTerm.const 4))) (t10)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t20] }
    loop := none
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 0
    writerInst := [(Var.boxElem, t22)]
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t22) (SymTerm.const 4096), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t22) (SymTerm.const 32)) (SymTerm.const 128))), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t22) (SymTerm.const 32)))] },
  { site := 518
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t23) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t23) (SymTerm.var (Var.tmapDim 320 0)))) (t7)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 320)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.const 4))) (t10)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t24] }
    loop := none
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 0
    writerInst := [(Var.boxElem, t26)]
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 4096), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t26) (SymTerm.const 32)) (SymTerm.const 128))), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t26) (SymTerm.const 32)))] }
  ]
    reads := [
  { site := 118
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t29) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t33) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t32) (SymTerm.var (Var.tmapDim 64 0)))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t36) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t36) (SymTerm.var (Var.tmapDim 64 1)))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t37)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t36)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 64 1)) (SymTerm.const 2)) (SymTerm.const 2)))
    bytes := 2
    loop := some { depth := 0, trips := t40, tripsHold := t41, site := 90, entry := t29 }
    boxElems := some 8192
    lift := .elems ({ view := 0, indices := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t45) (SymTerm.const 512), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t45) (SymTerm.const 512), t46] }) 1
    cells := [] },
  { site := 121
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t29) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t33) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t32) (SymTerm.var (Var.tmapDim 192 0)))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t47) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t47) (SymTerm.var (Var.tmapDim 192 1)))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t37)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t47)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 192 1)) (SymTerm.const 2)) (SymTerm.const 2)))
    bytes := 2
    loop := some { depth := 0, trips := t40, tripsHold := t41, site := 90, entry := t29 }
    boxElems := some 8192
    lift := .elems ({ view := 1, indices := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t48) (SymTerm.const 512), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t48) (SymTerm.const 512), t46] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] } := rfl

private theorem summary_ntid : summary.ntid = 128 := by rw [summary_eq]

/-! ## 2. Bitwise Helpers & Launch / TensorMap Precondition Extraction -/

private theorem nat_and_3 (x : Nat) : x &&& 3 = x % 4 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 2
  simpa using this

private theorem mask_low9_testBit_lt :
    ∀ j < 32, (4294966784 : Nat).testBit j = decide (9 ≤ j) := by
  have h : (List.range 32).all (fun j => (4294966784 : Nat).testBit j == decide (9 ≤ j)) = true := by decide
  intro j hj
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  exact beq_iff_eq.mp this

private theorem nat_and_mask_low9 (q r : Nat) (hq : q < 2 ^ 23) (hr : r < 512) :
    (q * 512 + r) &&& 4294966784 = q * 512 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hL : (q * 512 + r).testBit i = if i < 9 then r.testBit i else q.testBit (i - 9) := by
    have : q * 512 + r = 2 ^ 9 * q + r := by omega
    rw [this, Nat.testBit_two_pow_mul_add _ (by omega)]
  have hR : (q * 512).testBit i = if i < 9 then false else q.testBit (i - 9) := by
    have : q * 512 = 2 ^ 9 * q + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs <;> simp
  rw [hL, hR]
  by_cases h32 : i < 32
  · rw [mask_low9_testBit_lt i h32]
    by_cases h9 : i < 9
    · simp [h9, show ¬ 9 ≤ i by omega]
    · simp [h9, show 9 ≤ i by omega]
  · have hM0 : (4294966784 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : (4294966784 : Nat) < 2 ^ 32)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
    have hq0 : q.testBit (i - 9) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 23 ≤ i - 9)))
    simp [hM0, hq0, show ¬ i < 9 by omega]

private theorem nat_or_disjoint_512 (a b : Nat) (ha : a < 512) :
    a ||| (b * 512) = b * 512 + a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hR : (b * 512 + a).testBit i = if i < 9 then a.testBit i else b.testBit (i - 9) := by
    have : b * 512 + a = 2 ^ 9 * b + a := by omega
    rw [this, Nat.testBit_two_pow_mul_add _ (by omega)]
  have hB : (b * 512).testBit i = if i < 9 then false else b.testBit (i - 9) := by
    have : b * 512 = 2 ^ 9 * b + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs <;> simp
  rw [hR, hB]
  by_cases h9 : i < 9
  · simp [h9]
  · simp only [h9, ↓reduceIte]
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ i)))
    simp [ha0]

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact ⟨"shape_s", _, 0, .int .w32 false, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, sm100_bmn_bnk_mn_gemm_impl_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_singleton] at hv
    subst hv
    refine ⟨rfl, ?_⟩
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
      Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
    norm_num

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hload_0 : MemRead.load L.param 0 .w32 = some (.int (sz.S : ℤ))
  hM      : sz.M = 512
  hN      : sz.N = 512
  hK      : sz.K = 512
  hgx     : L.nctaid.x = 16 * sz.S
  hS_lt   : sz.S < 2 ^ 27
  hmd     : ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w32 ∧ md.dims = [512, 512] ∧
              md.wellFormed = true ∧ md.base < 2 ^ 64 ∧
              ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40
  hma     : sz.S > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [512, sz.S * 512] ∧
              ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧ sz.S * 512 < 2 ^ 32 ∧
              ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40
  hmb     : sz.S > 0 → ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [512, sz.S * 512] ∧
              mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧ sz.S * 512 < 2 ^ 32 ∧
              ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  have hload0_all := hL.intParam_facts (off := 0) (w := .w32) (by rw [summary_eq]; decide) (by rw [summary_eq]; decide)
  obtain ⟨hload0, hint0, hp0_lo, hp0_hi⟩ := hload0_all
  have hcx_lt := hL.2.2.1
  -- Extract LoweredSpec.pre facts (S, M, N, K, grid)
  have hpre_raw := hpre
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bmn_bnk_mn_gemm_impl_spec,
    Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
  rcases hpre_raw with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hS_in, hM_in, hN_in, hK_in, hG_in, _, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0] at hS_in hM_in hN_in hK_in hG_in
  have hp0_eq : paramInt L 0 .w32 = (sz.S : ℤ) := by omega
  have hM_eq : sz.M = 512 := by omega
  have hN_eq : sz.N = 512 := by omega
  have hK_eq : sz.K = 512 := by omega
  have hgx_eq : L.nctaid.x = 16 * sz.S := by
    have hgx := hG_in.1
    rw [show Int.tdiv 639 128 = 4 by decide, show Int.tdiv 512 64 = 8 by decide,
        hp0_eq, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    omega
  have hS_lt : sz.S < 2 ^ 27 := by omega
  -- Extract TensorMapsLaid from S.pre
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, _⟩ := hall sz s i hpre
  obtain ⟨ht_in, ht_out⟩ := htmaps _ rfl
  dsimp only [sm100_bmn_bnk_mn_gemm_impl_spec] at ht_in ht_out
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in ht_out
  rcases ht_in with ⟨ha_map, hb_map, _⟩
  have hd_map := ht_out
  -- Output view 0: tensor_map_d at offset 320
  have hmd : ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w32 ∧ md.dims = [512, 512] ∧
      md.wellFormed = true ∧ md.base < 2 ^ 64 ∧
      ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40 := by
    have hv := hd_map.1 _ rfl
      ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_d" rfl _ 0 (.float .fp32) rfl
      (params[3]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨md, hmd_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : md.dims = [512, 512] := by
      cases hd0 : md.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.toInt, hM_eq, hN_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 512 := by omega
            have hd1_eq : d1 = 512 := by omega
            rw [hd0_eq, hd1_eq]
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 320 md hmd_eq
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsd : ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40 := by
      cases hs : md.strides with
      | nil => simp [hs] at hslen
      | cons sd ss =>
        cases ss with
        | nil => exact ⟨sd, rfl, hsf sd (by simp [hs])⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : md.elem = .w32 := by
      change some Width.w32 = some md.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨md, hmd_eq, helem', hdims, hmw.1, hmw.2.1, hsd⟩
  -- Input view 0: tensor_map_a at offset 64
  have hma : sz.S > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [512, sz.S * 512] ∧
      ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧ sz.S * 512 < 2 ^ 32 ∧
      ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
    intro hSpos
    have hv := ha_map.1 _ rfl
      ⟨⟨0, hSpos⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .bf16) rfl
      (params[1]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨ma, hma_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : ma.dims = [512, sz.S * 512] := by
      cases hd0 : ma.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.mul, SrcValue.toInt, hM_eq, hK_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 512 := by omega
            have hd1_eq : d1 = sz.S * 512 := by exact_mod_cast h1.symm
            rw [hd0_eq, hd1_eq]
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 64 ma hma_eq
    have hdim1_lt : sz.S * 512 < 2 ^ 32 := by
      have := hmw.2.2 (sz.S * 512) (by rw [hdims]; simp); omega
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsa : ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
      cases hs : ma.strides with
      | nil => simp [hs] at hslen
      | cons sa ss =>
        cases ss with
        | nil => exact ⟨sa, rfl, hsf sa (by simp [hs])⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : ma.elem = .w16 := by
      change some Width.w16 = some ma.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨ma, hma_eq, helem', hdims, hmw.1, hmw.2.1, hdim1_lt, hsa⟩
  -- Input view 1: tensor_map_b at offset 192
  have hmb : sz.S > 0 → ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [512, sz.S * 512] ∧
      mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧ sz.S * 512 < 2 ^ 32 ∧
      ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
    intro hSpos
    have hv := hb_map.1 _ rfl
      ⟨⟨0, hSpos⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_b" rfl _ 0 (.float .bf16) rfl
      (params[2]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mb, hmb_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mb.dims = [512, sz.S * 512] := by
      cases hd0 : mb.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.mul, SrcValue.toInt, hN_eq, hK_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have hd0_eq : d0 = 512 := by omega
            have hd1_eq : d1 = sz.S * 512 := by exact_mod_cast h1.symm
            rw [hd0_eq, hd1_eq]
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 192 mb hmb_eq
    have hdim1_lt : sz.S * 512 < 2 ^ 32 := by
      have := hmw.2.2 (sz.S * 512) (by rw [hdims]; simp); omega
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsb : ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
      cases hs : mb.strides with
      | nil => simp [hs] at hslen
      | cons sb ss =>
        cases ss with
        | nil => exact ⟨sb, rfl, hsf sb (by simp [hs])⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : mb.elem = .w16 := by
      change some Width.w16 = some mb.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨mb, hmb_eq, helem', hdims, hmw.1, hmw.2.1, hdim1_lt, hsb⟩
  rw [hp0_eq] at hload0
  exact ⟨hload0, hM_eq, hN_eq, hK_eq, hgx_eq, hS_lt, hmd, hma, hmb⟩

/-! ## 3. Symbolic Evaluation of Write & Read Terms -/

private theorem eval_write_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal}
    {cid : Dim3} {t box : Nat} (hcx : cid.x < 2 ^ 31) (hbox : box < 4096)
    {md : TensorMap} (hmd : L.tmaps 320 = some md) (hsd : ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40)
    (hbase : md.base < 2 ^ 64) :
    let env := cutIterBoxEnv cuts L cid t none 0 (some 4096) box
    let row : ℕ := (cid.x / 4 % 4) * 128 + box / 32
    let col0 : ℕ := (cid.x % 4) * 128 + box % 32
    evalInt env M₀ t9 = some (row : ℤ) ∧
    evalInt env M₀ t8 = some (col0 : ℤ) ∧
    evalInt env M₀ t16 = some ((col0 + 32 : ℕ) : ℤ) ∧
    evalInt env M₀ t20 = some ((col0 + 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t24 = some ((col0 + 96 : ℕ) : ℤ) ∧
    ∀ sd, md.strides = [sd] →
      evalInt env M₀ t10 = some ((((row : ℤ) * ((sd / 4 : ℕ) * 4 : ℤ)) % 2 ^ 64)) := by
  intro env row col0
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some cid.x := rfl
  have hbox_e : evalInt env M₀ (.var .boxElem) = some box := rfl
  have ht0 : evalInt env M₀ t0 = some ((cid.x % 4 : ℕ) : ℤ) := by
    dsimp only [t0]
    rw [evalInt_and32_b hcx_e (by omega) (by omega) (by omega) (by omega)]
    simp [Int.toNat_natCast, nat_and_3]
  have ht1 : evalInt env M₀ t1 = some (((cid.x % 4) * 128 : ℕ) : ℤ) := by
    dsimp only [t1]
    rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shl32 (by decide) ht0]
    congr 1; push_cast; omega
  have ht2 : evalInt env M₀ t2 = some ((box % 32 : ℕ) : ℤ) := by
    dsimp only [t2]
    rw [evalInt_rem_u32 hbox_e (by omega) (by decide) (by decide)]
    norm_cast
  have ht4 : evalInt env M₀ t4 = some ((cid.x / 4 % 4 : ℕ) : ℤ) := by
    dsimp only [t4]
    have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) (.const 2)) = some ((cid.x / 4 : ℕ) : ℤ) := by
      rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr32_u (by decide) hcx_e]; congr 1; omega
    rw [evalInt_and32_b hshr (by omega) (by omega) (by omega) (by omega)]
    simp [Int.toNat_natCast, nat_and_3]; omega
  have ht5 : evalInt env M₀ t5 = some (((cid.x / 4 % 4) * 128 : ℕ) : ℤ) := by
    dsimp only [t5]
    rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shl32 (by decide) ht4]
    congr 1; push_cast; omega
  have ht6 : evalInt env M₀ t6 = some (row : ℤ) := by
    dsimp only [t6]
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 32)) = some ((box / 32 : ℕ) : ℤ) := by
      rw [evalInt_div_u32 hbox_e (by omega) (by omega) (by decide)]; norm_cast
    have hr : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 32)) (.const 128)) = some ((box / 32 : ℕ) : ℤ) := by
      rw [evalInt_rem_u32 hd (by omega) (by decide) (by decide)]; congr 1; omega
    rw [evalInt_add32 ht5 hr]; congr 1; dsimp [row]; omega
  have ht9 : evalInt env M₀ t9 = some (row : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht6 (by omega) (by dsimp [row]; omega)
  have ht3 : evalInt env M₀ t3 = some (col0 : ℤ) := by
    dsimp only [t3]; rw [evalInt_add32 ht1 ht2]; congr 1; dsimp [col0]; omega
  have ht8 : evalInt env M₀ t8 = some (col0 : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht3 (by omega) (by dsimp [col0]; omega)
  have ht15 : evalInt env M₀ t15 = some ((col0 + 32 : ℕ) : ℤ) := by
    dsimp only [t15]
    have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t1 (.const 32)) = some (((cid.x % 4) * 128 + 32 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht1 (evalInt_const _ _ _)]; congr 1; omega
    rw [evalInt_add32 h1 ht2]; congr 1; dsimp [col0]; omega
  have ht16 : evalInt env M₀ t16 = some ((col0 + 32 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht15 (by omega) (by dsimp [col0]; omega)
  have ht19 : evalInt env M₀ t19 = some ((col0 + 64 : ℕ) : ℤ) := by
    dsimp only [t19]
    have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t1 (.const 64)) = some (((cid.x % 4) * 128 + 64 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht1 (evalInt_const _ _ _)]; congr 1; omega
    rw [evalInt_add32 h1 ht2]; congr 1; dsimp [col0]; omega
  have ht20 : evalInt env M₀ t20 = some ((col0 + 64 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht19 (by omega) (by dsimp [col0]; omega)
  have ht23 : evalInt env M₀ t23 = some ((col0 + 96 : ℕ) : ℤ) := by
    dsimp only [t23]
    have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t1 (.const 96)) = some (((cid.x % 4) * 128 + 96 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht1 (evalInt_const _ _ _)]; congr 1; omega
    rw [evalInt_add32 h1 ht2]; congr 1; dsimp [col0]; omega
  have ht24 : evalInt env M₀ t24 = some ((col0 + 96 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht23 (by omega) (by dsimp [col0]; omega)
  refine ⟨ht9, ht8, ht16, ht20, ht24, ?_⟩
  intro sd hsd_eq
  obtain ⟨sd', hsd', _, hsd_lt⟩ := hsd
  rw [hsd_eq] at hsd'; injection hsd' with hsd_id; subst hsd_id
  have hstr_e : evalInt env M₀ (.var (.tmapStride 320 1)) = some (sd : ℤ) := by
    simp only [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hmd, hsd_eq, Option.bind_some, Option.map_some,
      List.getElem?_cons_zero, ↓reduceIte]
    rfl
  dsimp only [t10]
  have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 4)) = some ((sd / 4 : ℕ) : ℤ) := by
    rw [evalInt_div_u64 hstr_e (by omega) (by omega) (by decide)]; norm_cast
  have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 4)) (.const 4))
      = some (((sd / 4 : ℕ) * 4 : ℤ)) := by
    rw [evalInt_mulLo64 hd (evalInt_const _ _ _)]; congr 1; omega
  rw [evalInt_mulLo64 ht9 hm]

private theorem write_event_lands_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t box : Nat}
    (hcx : cid.x < 2 ^ 31) (hbox : box < 4096)
    {colTerm : SymTerm} {col : ℕ}
    (hcol_lt : col < 512)
    (hcol_eval : evalInt (cutIterBoxEnv cuts L cid t none 0 (some 4096) box) M₀ colTerm = some (col : ℤ))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t none 0 (some 4096) box
    let addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.tmapBase 320))
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) colTerm (SymTerm.const 4))) t10
    ∃ view : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)),
      layout.outputs[0]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 0, indices := [t9, colTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 1 ∧ (widthOfBytes 4).isSome ∧
        (∀ k < 1, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - k * w_t.bytes) % 4 = 0)) := by
  intro env addr
  obtain ⟨md, hmd, _, _, _, hbase, sd, hsd, hsd16, hsd_lt⟩ := F.hmd
  obtain ⟨ht9, _, _, _, _, ht10⟩ := eval_write_coords (M₀ := M₀) (cuts := cuts) (t := t) hcx hbox hmd ⟨sd, hsd, hsd16, hsd_lt⟩ hbase
  have ht10' := ht10 sd hsd
  set row : ℕ := (cid.x / 4 % 4) * 128 + box / 32
  have hrow_lt : row < 512 := by dsimp [row]; omega
  dsimp only [MemSpec.of, memSpec, sm100_bmn_bnk_mn_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [(row : ℤ), (col : ℤ)], ?_, ?_⟩
  · dsimp only [env]
    simp [ViewElem.indicesAt, ht9, hcol_eval]
  have hbase_e : evalInt env M₀ (.var (.tmapBase 320)) = some (md.base : ℤ) := by
    simp only [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hmd, Option.map_some, ↓reduceIte]
    rfl
  have haddr : evalInt env M₀ addr = some (((md.base : ℤ) + ((row : ℤ) * (sd / 4 : ℕ) + (col : ℤ)) * 4) % 2 ^ 64) := by
    dsimp only [addr]
    have hcm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) colTerm (.const 4)) = some ((col : ℤ) * 4) := by
      rw [evalInt_mulLo64 hcol_eval (evalInt_const _ _ _)]; congr 1; omega
    have h1 := evalInt_add64 (bas := .u) hbase_e hcm
    rw [evalInt_add64 h1 ht10']
    congr 1
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring
  refine ⟨_, haddr, by decide, by decide, ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
  have hM := F.hM
  have hN := F.hN
  refine ⟨?_, ?_⟩
  · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · intro e he
    rcases e with ⟨em, en, ⟨⟩⟩
    change [((em : ℕ) : ℤ), ((en : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨hem, hen⟩ := he
    refine ⟨(md.base : ℤ) + ((row : ℤ) * (sd / 4 : ℕ) + (col : ℤ)) * 4, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_d.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm26sm100_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj128ELj128ELj4ELj128EEEvj14CUtensorMap_stS1_S1__param_3" 0 (.stride 0 4) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
      Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hmd, hsd, hem, hen]

/-! ## 4. Main Structural Theorems (`writes_land`, `one_writer`, `output_places`, `read_events_land`, `elements_written`) -/

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl; cases hcl

theorem writes_land : summary.BoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre hcuts w hw cid t hg
  have F := extract_pre_facts hL hT hSp hpre
  have hcx : cid.x < 2 ^ 31 := lt_trans hg.1 hL.2.2.1
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · refine ⟨trivial, fun iter hit box hbox _ layout hlay => ?_⟩
    cases hit
    obtain ⟨md, hmd, _, _, _, hbase, sd, hsd, hsd16, hsd_lt⟩ := F.hmd
    obtain ⟨_, ht8, _, _, _, _⟩ := eval_write_coords (M₀ := M₀) (cuts := cuts) (t := t) hcx hbox hmd ⟨sd, hsd, hsd16, hsd_lt⟩ hbase
    have h := write_event_lands_common F hcx hbox (by omega) ht8 hlay
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hspos, hwb, hrun⟩ := h
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hspos, hwb, Or.inl hrun⟩
  · refine ⟨trivial, fun iter hit box hbox _ layout hlay => ?_⟩
    cases hit
    obtain ⟨md, hmd, _, _, _, hbase, sd, hsd, hsd16, hsd_lt⟩ := F.hmd
    obtain ⟨_, _, ht16, _, _, _⟩ := eval_write_coords (M₀ := M₀) (cuts := cuts) (t := t) hcx hbox hmd ⟨sd, hsd, hsd16, hsd_lt⟩ hbase
    have h := write_event_lands_common F hcx hbox (by omega) ht16 hlay
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hspos, hwb, hrun⟩ := h
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hspos, hwb, Or.inl hrun⟩
  · refine ⟨trivial, fun iter hit box hbox _ layout hlay => ?_⟩
    cases hit
    obtain ⟨md, hmd, _, _, _, hbase, sd, hsd, hsd16, hsd_lt⟩ := F.hmd
    obtain ⟨_, _, _, ht20, _, _⟩ := eval_write_coords (M₀ := M₀) (cuts := cuts) (t := t) hcx hbox hmd ⟨sd, hsd, hsd16, hsd_lt⟩ hbase
    have h := write_event_lands_common F hcx hbox (by omega) ht20 hlay
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hspos, hwb, hrun⟩ := h
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hspos, hwb, Or.inl hrun⟩
  · refine ⟨trivial, fun iter hit box hbox _ layout hlay => ?_⟩
    cases hit
    obtain ⟨md, hmd, _, _, _, hbase, sd, hsd, hsd16, hsd_lt⟩ := F.hmd
    obtain ⟨_, _, _, _, ht24, _⟩ := eval_write_coords (M₀ := M₀) (cuts := cuts) (t := t) hcx hbox hmd ⟨sd, hsd, hsd16, hsd_lt⟩ hbase
    have h := write_event_lands_common F hcx hbox (by omega) ht24 hlay
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hspos, hwb, hrun⟩ := h
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hspos, hwb, Or.inl hrun⟩

private theorem no_padding :
    ∀ w ∈ summary.writes, ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter box : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      InBox w.boxElems box →
      HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro w hw L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay o ho cid t iter box hg hit hbox hgd idx hidx
  have F := extract_pre_facts hL hT hSp hpre
  have hcx : cid.x < 2 ^ 31 := lt_trans hg.1 hL.2.2.1
  obtain ⟨md, hmd, _, _, _, hbase, sd, hsd, hsd16, hsd_lt⟩ := F.hmd
  dsimp only [MemSpec.of, memSpec, sm100_bmn_bnk_mn_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;>
  · cases hit
    dsimp only [InBox] at hbox
    obtain ⟨ht9, ht8, ht16, ht20, ht24, _⟩ := eval_write_coords (M₀ := M₀) (cuts := cuts) (t := t) hcx hbox hmd ⟨sd, hsd, hsd16, hsd_lt⟩ hbase
    cases ho
    simp only [ViewElem.indicesAt, List.mapM, List.mapM.loop, Option.bind_eq_bind, ht9, ht8, ht16, ht20, ht24,
      Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Option.some.injEq] at hidx
    subst hidx
    refine ⟨0, by decide, ?_⟩
    have hM := F.hM
    have hN := F.hN
    simp only [bumpLast, add_zero, Spec.Shape.InShape]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩

theorem one_writer : summary.BoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.boxOneWriter_of_elems_noPadding (memSpec (𝕜 := 𝕜)) (fun sz => ⟨_, rfl⟩) ?_ no_padding
  intro n₁ n₂ h₁ h₂ _
  have hlen : summary.writes.length = 4 := by rw [summary_eq]; rfl
  have h1' : n₁ < 4 := hlen ▸ h₁
  have h2' : n₂ < 4 := hlen ▸ h₂
  apply StructuralSummary.boxOneWriterElems_of_span_one
  · interval_cases n₁ <;> (revert h₁; rw [summary_eq]; intro _; rfl)
  · interval_cases n₂ <;> (revert h₂; rw [summary_eq]; intro _; rfl)
  · interval_cases n₁ <;> interval_cases n₂ <;> (revert h₁ h₂; rw [summary_eq]; intro _ _; rfl)

theorem output_places : summary.BoxOutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.boxOutputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

theorem elements_written : summary.BoxElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k hk L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview idx
  cases k with
  | zero =>
    exfalso
    have htrue : summary.isAtomicAccumView 0 = true := by rw [summary_eq]; decide
    rw [htrue] at hk; exact Bool.noConfusion hk
  | succ k' =>
    dsimp only [MemSpec.of, memSpec, sm100_bmn_bnk_mn_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    cases hview

/-! ## 5. TMA Input Read Events (`read_events_land`) -/

private theorem eval_loop_trips {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat} (F : PreFacts L M₀ sz) (hg : InGrid L summary.ntid cid t) :
    let env := cutThreadEnv cuts L cid t
    evalInt env M₀ t27 = some ((cid.x / 16 : ℕ) : ℤ) ∧
    evalInt env M₀ t28 = some (((sz.S - cid.x / 16) * 8 : ℕ) : ℤ) ∧
    HoldsIn env M₀ t29 ∧
    evalInt env M₀ t38 = some 8 ∧
    evalInt env M₀ t40 = some 8 ∧
    HoldsIn env M₀ t41 := by
  intro env
  have hcx_lt : cid.x < 16 * sz.S := F.hgx ▸ hg.1
  have hS_pos : 0 < sz.S := by omega
  have hS_lt := F.hS_lt
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some cid.x := rfl
  have hp0_e : evalInt env M₀ (.var (.param 0 .w32)) = some sz.S := by
    simp [evalInt, SymTerm.evalVal, env, cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have ht27 : evalInt env M₀ t27 = some ((cid.x / 16 : ℕ) : ℤ) := by
    dsimp only [t27]; rw [show (4 : ℤ) = (4 : ℕ) from rfl, evalInt_shr32_u (by decide) hcx_e]; congr 1; omega
  have ht28 : evalInt env M₀ t28 = some (((sz.S - cid.x / 16) * 8 : ℕ) : ℤ) := by
    dsimp only [t28]
    have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 0 .w32)) t27) = some ((sz.S - cid.x / 16 : ℕ) : ℤ) := by
      rw [evalInt_sub32 hp0_e ht27]; congr 1; omega
    rw [show (3 : ℤ) = (3 : ℕ) from rfl, evalInt_shl32 (by decide) hsub]; congr 1; push_cast; omega
  have ht29_e : evalInt env M₀ t29 = some 1 := by
    dsimp only [t29]
    have hcmp : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) t28 (.const 0)) = some 0 := by
      rw [evalInt_setp_s ht28 (evalInt_const _ _ _)]
      rw [toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
          toSigned_eq_self (by decide) (by decide)]
      simp only [Cmp.eval, decide_eq_true_eq, show (((sz.S - cid.x / 16) * 8 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
    rw [evalInt_pnot hcmp]; norm_num
  have ht29 : HoldsIn env M₀ t29 := (holdsIn_iff_evalInt ht29_e).mpr rfl
  have ht38 : evalInt env M₀ t38 = some 8 := by
    dsimp only [t38]
    have hmin : evalInt env M₀ (.app2 (.ibin .min ⟨.u, .w32⟩) t28 (.const 8)) = some 8 := by
      rw [evalInt_min_u32 ht28 (evalInt_const _ _ _)]
      congr 1; omega
    have hmax : evalInt env M₀ (.app2 (.ibin .max ⟨.u, .w32⟩) (.app2 (.ibin .min ⟨.u, .w32⟩) t28 (.const 8)) (.const 1)) = some 8 := by
      rw [evalInt_max_u32 hmin (evalInt_const _ _ _)]; norm_num
    exact evalInt_cvt_u32_u64 hmax (by decide) (by decide)
  have ht39 : evalInt env M₀ t39 = some 7 := by
    dsimp only [t39]; rw [evalInt_sub64 ht38 (evalInt_const _ _ _)]; norm_num
  have ht40 : evalInt env M₀ t40 = some 8 := by
    dsimp only [t40]; rw [evalInt_add64 ht39 (evalInt_const _ _ _)]; norm_num
  have ht41 : HoldsIn env M₀ t41 := by
    dsimp only [t41]
    have hc1 : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) t38) = some 1 := by
      rw [evalInt_setp_s (evalInt_const _ _ _) ht38]; decide
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t39 (.const 1)) = some 0 := by
      rw [evalInt_rem_s64 ht39 (by decide) (by decide) (by decide) (by decide)]; norm_num
    have hc2 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t39 (.const 1)) (.const 0)) = some 1 := by
      rw [evalInt_setp_s hrem (evalInt_const _ _ _)]; decide
    have h12 : evalInt env M₀ (.app2 (.pbin .and) (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) t38)
        (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t39 (.const 1)) (.const 0))) = some 1 := by
      rw [evalInt_pbin_and hc1 hc2]; decide
    have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t39) = some 7 := by
      rw [evalInt_mulLo64 (evalInt_const _ _ _) ht39]; norm_num
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t39)) = some 8 := by
      rw [evalInt_add64 (evalInt_const _ _ _) hmul]; norm_num
    have hc3 : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t39)) (.const 4294967295)) = some 1 := by
      rw [evalInt_setp_s hadd (evalInt_const _ _ _)]; decide
    exact (holdsIn_pbin_and_iff h12 hc3).mpr ⟨rfl, rfl⟩
  exact ⟨ht27, ht28, ht29, ht38, ht40, ht41⟩

private theorem eval_read_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t iter box : Nat} (F : PreFacts L M₀ sz)
    (hg : InGrid L summary.ntid cid t) (hiter : iter < 8) (hbox : box < 8192) :
    let env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t41, site := 90, entry := t29 }) iter (some 8192) box
    let sIdx : ℕ := cid.x / 16
    let mIdx : ℕ := (cid.x / 4 % 4) * 128 + box / 64
    let nIdx : ℕ := (cid.x % 4) * 128 + box / 64
    let kIdx : ℕ := iter * 64 + box % 64
    evalInt env M₀ t29 = some 1 ∧
    evalInt env M₀ t32 = some (kIdx : ℤ) ∧
    evalInt env M₀ t36 = some ((sIdx * 512 + mIdx : ℕ) : ℤ) ∧
    evalInt env M₀ t47 = some ((sIdx * 512 + nIdx : ℕ) : ℤ) ∧
    evalInt env M₀ t37 = some ((kIdx * 2 : ℕ) : ℤ) ∧
    evalInt env M₀ t45 = some ((sIdx * 512 + mIdx : ℕ) : ℤ) ∧
    evalInt env M₀ t48 = some ((sIdx * 512 + nIdx : ℕ) : ℤ) ∧
    evalInt env M₀ t46 = some (kIdx : ℤ) := by
  intro env sIdx mIdx nIdx kIdx
  have hcx_lt : cid.x < 16 * sz.S := F.hgx ▸ hg.1
  have hS_pos : 0 < sz.S := by omega
  obtain ⟨ma, _, _, _, _, _, hS512, _⟩ := F.hma hS_pos
  have hS_23 : sz.S < 2 ^ 23 := by omega
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some cid.x := rfl
  have hiter_e : evalInt env M₀ (.var (.iter 0)) = some iter := rfl
  have hbox_e : evalInt env M₀ (.var .boxElem) = some box := rfl
  have hp0_e : evalInt env M₀ (.var (.param 0 .w32)) = some sz.S := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have ht0 : evalInt env M₀ t0 = some ((cid.x % 4 : ℕ) : ℤ) := by
    dsimp only [t0]
    rw [evalInt_and32_b hcx_e (by omega) (by omega) (by omega) (by omega)]
    simp [Int.toNat_natCast, nat_and_3]
  have ht1 : evalInt env M₀ t1 = some (((cid.x % 4) * 128 : ℕ) : ℤ) := by
    dsimp only [t1]; rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shl32 (by decide) ht0]; congr 1; push_cast; omega
  have ht4 : evalInt env M₀ t4 = some ((cid.x / 4 % 4 : ℕ) : ℤ) := by
    dsimp only [t4]
    have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) (.const 2)) = some ((cid.x / 4 : ℕ) : ℤ) := by
      rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr32_u (by decide) hcx_e]; congr 1; omega
    rw [evalInt_and32_b hshr (by omega) (by omega) (by omega) (by omega)]
    simp [Int.toNat_natCast, nat_and_3]; omega
  have ht5 : evalInt env M₀ t5 = some (((cid.x / 4 % 4) * 128 : ℕ) : ℤ) := by
    dsimp only [t5]; rw [show (7 : ℤ) = (7 : ℕ) from rfl, evalInt_shl32 (by decide) ht4]; congr 1; push_cast; omega
  have ht27 : evalInt env M₀ t27 = some (sIdx : ℤ) := by
    dsimp only [t27]; rw [show (4 : ℤ) = (4 : ℕ) from rfl, evalInt_shr32_u (by decide) hcx_e]; congr 1; dsimp [sIdx]; omega
  have ht28 : evalInt env M₀ t28 = some (((sz.S - sIdx) * 8 : ℕ) : ℤ) := by
    dsimp only [t28]
    have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 0 .w32)) t27) = some ((sz.S - sIdx : ℕ) : ℤ) := by
      rw [evalInt_sub32 hp0_e ht27]; congr 1; dsimp [sIdx]; omega
    rw [show (3 : ℤ) = (3 : ℕ) from rfl, evalInt_shl32 (by decide) hsub]; congr 1; dsimp [sIdx]; omega
  have ht29 : evalInt env M₀ t29 = some 1 := by
    dsimp only [t29]
    have hcmp : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) t28 (.const 0)) = some 0 := by
      rw [evalInt_setp_s ht28 (evalInt_const _ _ _)]
      rw [toSigned_eq_self (by omega) (by simp [Width.bits]; dsimp [sIdx]; omega),
          toSigned_eq_self (by decide) (by decide)]
      simp only [Cmp.eval, decide_eq_true_eq, show (((sz.S - sIdx) * 8 : ℕ) : ℤ) ≠ 0 by dsimp [sIdx]; omega, ↓reduceIte]
    rw [evalInt_pnot hcmp]; norm_num
  have ht30 : evalInt env M₀ t30 = some ((iter * 64 : ℕ) : ℤ) := by
    dsimp only [t30]; rw [evalInt_mulLo32 hiter_e (evalInt_const _ _ _)]; congr 1; omega
  have ht31 : evalInt env M₀ t31 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t31]; rw [evalInt_rem_u32 hbox_e (by omega) (by decide) (by decide)]; norm_cast
  have ht32 : evalInt env M₀ t32 = some (kIdx : ℤ) := by
    dsimp only [t32]; rw [evalInt_add32 ht30 ht31]; congr 1; dsimp [kIdx]; omega
  have ht34 : evalInt env M₀ t34 = some ((sIdx * 512 : ℕ) : ℤ) := by
    dsimp only [t34]
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t27 (.const 9)) = some ((sIdx * 512 : ℕ) : ℤ) := by
      rw [show (9 : ℤ) = (9 : ℕ) from rfl, evalInt_shl32 (by decide) ht27]; congr 1; dsimp [sIdx]; omega
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) t27 (.const 9)) t30) = some ((sIdx * 512 + iter * 64 : ℕ) : ℤ) := by
      rw [evalInt_add32 hshl ht30]; congr 1; dsimp [sIdx]; omega
    rw [evalInt_and32_b hadd (by omega) (by dsimp [sIdx]; omega) (by decide) (by decide)]
    simp only [Int.toNat_natCast, show (4294966784 : ℤ).toNat = 4294966784 by rfl]
    rw [nat_and_mask_low9 sIdx (iter * 64) (by dsimp [sIdx]; omega) (by omega)]
  have ht35 : evalInt env M₀ t35 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t35]
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 64)) = some ((box / 64 : ℕ) : ℤ) := by
      rw [evalInt_div_u32 hbox_e (by omega) (by omega) (by decide)]; norm_cast
    rw [evalInt_rem_u32 hd (by omega) (by decide) (by decide)]; congr 1; omega
  have ht36 : evalInt env M₀ t36 = some ((sIdx * 512 + mIdx : ℕ) : ℤ) := by
    dsimp only [t36]
    have hor : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t5 t34) = some ((sIdx * 512 + (cid.x / 4 % 4) * 128 : ℕ) : ℤ) := by
      rw [evalInt_or32_b ht5 ht34 (by omega) (by omega) (by omega) (by dsimp [sIdx]; omega)]
      simp only [Int.toNat_natCast, nat_or_disjoint_512 ((cid.x / 4 % 4) * 128) sIdx (by omega)]
    rw [evalInt_add32 hor ht35]; congr 1; dsimp [sIdx, mIdx]; omega
  have ht47 : evalInt env M₀ t47 = some ((sIdx * 512 + nIdx : ℕ) : ℤ) := by
    dsimp only [t47]
    have hor : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t1 t34) = some ((sIdx * 512 + (cid.x % 4) * 128 : ℕ) : ℤ) := by
      rw [evalInt_or32_b ht1 ht34 (by omega) (by omega) (by omega) (by dsimp [sIdx]; omega)]
      simp only [Int.toNat_natCast, nat_or_disjoint_512 ((cid.x % 4) * 128) sIdx (by omega)]
    rw [evalInt_add32 hor ht35]; congr 1; dsimp [sIdx, nIdx]; omega
  have ht37 : evalInt env M₀ t37 = some ((kIdx * 2 : ℕ) : ℤ) := by
    dsimp only [t37]
    have hc := evalInt_cvt_s32_s64_of_lt ht32 (by omega) (by dsimp [kIdx]; omega)
    rw [evalInt_mulLo64 hc (evalInt_const _ _ _)]; congr 1; dsimp [kIdx]; omega
  have ht42 : evalInt env M₀ t42 = some ((box / 64 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht35 (by omega) (by omega)
  have ht43 : evalInt env M₀ t43 = some ((iter * 64 : ℕ) : ℤ) := by
    dsimp only [t43]
    have hc := evalInt_cvt_s32_s64_of_lt hiter_e (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const _ _ _)]; congr 1; omega
  have ht44 : evalInt env M₀ t44 = some ((sIdx * 512 : ℕ) : ℤ) := by
    dsimp only [t44]
    have hc := evalInt_cvt_s32_s64_of_lt ht27 (by omega) (by dsimp [sIdx]; omega)
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t27) (.const 512)) = some ((sIdx * 512 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hc (evalInt_const _ _ _)]; congr 1; dsimp [sIdx]; omega
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t43 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t27) (.const 512))) = some ((sIdx * 512 + iter * 64 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht43 hm]; congr 1; dsimp [sIdx]; omega
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t43 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t27) (.const 512))) (.const 512)) = some (sIdx : ℤ) := by
      rw [evalInt_div_u64 ha (by omega) (by dsimp [sIdx]; omega) (by decide)]; congr 1; omega
    rw [evalInt_mulLo64 hd (evalInt_const _ _ _)]; congr 1; dsimp [sIdx]; omega
  have ht45 : evalInt env M₀ t45 = some ((sIdx * 512 + mIdx : ℕ) : ℤ) := by
    dsimp only [t45]
    have hc := evalInt_cvt_s32_s64_of_lt ht4 (by omega) (by omega)
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t4) (.const 128)) = some (((cid.x / 4 % 4) * 128 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hc (evalInt_const _ _ _)]; congr 1; omega
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t42 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t4) (.const 128))) = some (mIdx : ℤ) := by
      rw [evalInt_add64 ht42 hm]; congr 1; dsimp [mIdx]; omega
    rw [evalInt_add64 ha ht44]; congr 1; dsimp [sIdx, mIdx]; omega
  have ht48 : evalInt env M₀ t48 = some ((sIdx * 512 + nIdx : ℕ) : ℤ) := by
    dsimp only [t48]
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t42 t44) = some ((sIdx * 512 + box / 64 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht42 ht44]; congr 1; dsimp [sIdx]; omega
    have hc := evalInt_cvt_s32_s64_of_lt ht0 (by omega) (by omega)
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t0) (.const 128)) = some (((cid.x % 4) * 128 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hc (evalInt_const _ _ _)]; congr 1; omega
    rw [evalInt_add64 ha hm]; congr 1; dsimp [sIdx, nIdx]; omega
  have ht46 : evalInt env M₀ t46 = some (kIdx : ℤ) := by
    dsimp only [t46]
    have hc := evalInt_cvt_s32_s64_of_lt ht31 (by omega) (by omega)
    rw [evalInt_add64 ht43 hc]; congr 1; dsimp [kIdx]; omega
  exact ⟨ht29, ht32, ht36, ht47, ht37, ht45, ht48, ht46⟩

private theorem read_guard_row_lt_2_31 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {rowTerm : SymTerm} {v : ℕ} (hv : v < 2 ^ 32)
    (heval : evalInt env M₀ rowTerm = some (v : ℤ))
    (hge : HoldsIn env M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) rowTerm (.const 0))) :
    v < 2 ^ 31 := by
  have h1 := evalInt_setp_s (c := .ge) (w := .w32) heval (evalInt_const env M₀ 0)
  rw [holdsIn_iff_evalInt h1, show toSigned .w32 0 = 0 by decide] at hge
  simp only [Cmp.eval, toSigned, Width.bits, Nat.reduceSub] at hge
  by_cases h : (2 ^ 31 : ℤ) ≤ v <;> simp [h] at hge <;> omega

private theorem read_event_lands_ab {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {cuts : CutVal} {cid : Dim3} {t iter box : Nat}
    (hiter : iter < 8) (hbox : box < 8192)
    {tmapOff viewIdx : ℕ} {m : TensorMap} {sm : ℕ}
    (hmt : L.tmaps tmapOff = some m) (hms : m.strides = [sm]) (hms_lt : sm < 2 ^ 40) (hbase : m.base < 2 ^ 64)
    {rowTerm idxRowTerm : SymTerm} {sIdx mnIdx : ℕ}
    (hsIdx : sIdx < sz.S) (hmnIdx : mnIdx < 512)
    (hrow_eval : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t41, site := 90, entry := t29 }) iter (some 8192) box) M₀ rowTerm = some ((sIdx * 512 + mnIdx : ℕ) : ℤ))
    (hidx_eval : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t41, site := 90, entry := t29 }) iter (some 8192) box) M₀ idxRowTerm = some ((sIdx * 512 + mnIdx : ℕ) : ℤ))
    (hrow_s32 : sIdx * 512 + mnIdx < 2 ^ 31)
    (ht37 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t41, site := 90, entry := t29 }) iter (some 8192) box) M₀ t37 = some (((iter * 64 + box % 64) * 2 : ℕ) : ℤ))
    (ht46 : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t41, site := 90, entry := t29 }) iter (some 8192) box) M₀ t46 = some ((iter * 64 + box % 64 : ℕ) : ℤ)) :
    let env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t41, site := 90, entry := t29 }) iter (some 8192) box
    let addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase tmapOff)) t37)
      (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
        (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) rowTerm)
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride tmapOff 1)) (SymTerm.const 2))
          (SymTerm.const 2)))
    ({ view := viewIdx, indices := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) idxRowTerm (SymTerm.const 512),
        SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) idxRowTerm (SymTerm.const 512), t46] } : ViewElem).indicesAt env M₀
      = some [(sIdx : ℤ), (mnIdx : ℤ), ((iter * 64 + box % 64 : ℕ) : ℤ)] ∧
    evalInt env M₀ addr = some (((m.base : ℤ) + (((sIdx : ℤ) * 512 + (mnIdx : ℤ)) * (sm / 2 : ℕ) + (iter * 64 + box % 64 : ℕ)) * 2) % 2 ^ 64) := by
  intro env addr
  have hdiv : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) idxRowTerm (SymTerm.const 512)) = some (sIdx : ℤ) := by
    rw [evalInt_div_s64 hidx_eval (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  have hrem : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) idxRowTerm (SymTerm.const 512)) = some (mnIdx : ℤ) := by
    rw [evalInt_rem_s64 hidx_eval (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  constructor
  · dsimp only [env] at hdiv hrem ⊢
    simp [ViewElem.indicesAt, hdiv, hrem, ht46]
  · have hbase_e : evalInt env M₀ (.var (.tmapBase tmapOff)) = some (m.base : ℤ) := by
      simp only [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmt, Option.map_some, ↓reduceIte]
      rfl
    have hstr_e : evalInt env M₀ (.var (.tmapStride tmapOff 1)) = some (sm : ℤ) := by
      simp only [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmt, hms, Option.bind_some, Option.map_some,
        List.getElem?_cons_zero, ↓reduceIte]
      rfl
    have hcvt := evalInt_cvt_s32_s64_of_lt hrow_eval (by omega) (by omega)
    have hsd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride tmapOff 1)) (.const 2)) = some ((sm / 2 : ℕ) : ℤ) := by
      rw [evalInt_div_u64 hstr_e (by omega) (by omega) (by decide)]; norm_cast
    have hsm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride tmapOff 1)) (.const 2)) (.const 2)) = some (((sm / 2 : ℕ) * 2 : ℤ)) := by
      rw [evalInt_mulLo64 hsd (evalInt_const _ _ _)]; congr 1; omega
    have hrm := evalInt_mulLo64 (bas := .u) hcvt hsm
    have hb1 := evalInt_add64 (bas := .u) hbase_e ht37
    dsimp only [addr]
    rw [evalInt_add64 hb1 hrm]
    congr 1
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; push_cast; ring

theorem read_events_land : summary.BoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre hcuts r hr
  have F := extract_pre_facts hL hT hSp hpre
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · -- Read 0: tensor_map_a (input view 0)
    intro cid t hg
    have hcx_lt : cid.x < 16 * sz.S := F.hgx ▸ hg.1
    have hS_pos : 0 < sz.S := by omega
    obtain ⟨_, _, _, _, ht40, ht41⟩ := eval_loop_trips F hg
    refine ⟨fun _ => ht41, fun iter hit box hbox hgd layout hlay => ?_⟩
    dsimp only [InBox] at hbox
    obtain ⟨n, hn, hiter_n⟩ := hit
    rw [ht40, Option.some.injEq] at hn; subst hn
    have hiter : iter < 8 := by omega
    obtain ⟨ht29, ht32, ht36, _, ht37, ht45, _, ht46⟩ := eval_read_common F hg hiter hbox
    obtain ⟨ma, hma, _, hma_dims, _, hbase, hS512, sa, hsa, _, hsa_lt⟩ := F.hma hS_pos
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t41, site := 90, entry := t29 }) iter (some 8192) box
    have hdim0 : evalInt env M₀ (.var (.tmapDim 64 0)) = some 512 := by
      simp only [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hma, hma_dims, Option.bind_some, Option.map_some,
        List.getElem?_cons_zero, ↓reduceIte]; rfl
    have hdim1 : evalInt env M₀ (.var (.tmapDim 64 1)) = some ((sz.S * 512 : ℕ) : ℤ) := by
      simp only [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hma, hma_dims, Option.bind_some, Option.map_some,
        List.getElem?_cons_succ, List.getElem?_cons_zero, ↓reduceIte]; rfl
    have he_kge := evalInt_setp_s (c := .ge) (w := .w32) ht32 (evalInt_const env M₀ 0)
    have he_klt := evalInt_setp_u (c := .lt) (w := .w32) ht32 hdim0
    have he_k := evalInt_pbin_and he_kge he_klt
    have he_rge := evalInt_setp_s (c := .ge) (w := .w32) ht36 (evalInt_const env M₀ 0)
    have he_rlt := evalInt_setp_u (c := .lt) (w := .w32) ht36 hdim1
    have he_r := evalInt_pbin_and he_rge he_rlt
    have he_kr := evalInt_pbin_and he_k he_r
    have hgd1 := (holdsIn_pbin_and_iff ht29 he_kr).mp hgd
    have hgd2 := (holdsIn_pbin_and_iff he_k he_r).mp ((holdsIn_iff_evalInt he_kr).mpr hgd1.2)
    have hgd3 := (holdsIn_pbin_and_iff he_rge he_rlt).mp ((holdsIn_iff_evalInt he_r).mpr hgd2.2)
    have hge36 : HoldsIn env M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) t36 (.const 0)) :=
      (holdsIn_iff_evalInt he_rge).mpr hgd3.1
    have hrow_s32 : cid.x / 16 * 512 + (cid.x / 4 % 4 * 128 + box / 64) < 2 ^ 31 :=
      read_guard_row_lt_2_31 (by omega) ht36 hge36
    obtain ⟨hidx, haddr⟩ := read_event_lands_ab (sz := sz) (viewIdx := 0) hiter hbox hma hsa hsa_lt hbase
      (by omega) (by omega) ht36 ht45 hrow_s32 ht37 ht46
    dsimp only [MemSpec.of, memSpec, sm100_bmn_bnk_mn_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, _, hidx, _, haddr, by decide, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    have hM := F.hM
    have hK := F.hK
    refine ⟨Or.inr ?_, ?_⟩
    · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
    · intro e he
      rcases e with ⟨es, em, ek, ⟨⟩⟩
      change [((es : ℕ) : ℤ), ((em : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
      obtain ⟨hes, hem, hek⟩ := he
      refine ⟨_, .float .bf16, .w16, ?_, rfl, rfl, rfl, Or.inl trivial⟩
      dsimp only [memSpec, MemSpec.of]
      have hstr_b : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
          some (.tensorMap "_ZN9deep_gemm26sm100_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj128ELj128ELj4ELj128EEEvj14CUtensorMap_stS1_S1__param_1" 0 (.stride 0 2) (.int .w64 true)) := rfl
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hma, hsa, hes, hem, hek]
  · -- Read 1: tensor_map_b (input view 1)
    intro cid t hg
    have hcx_lt : cid.x < 16 * sz.S := F.hgx ▸ hg.1
    have hS_pos : 0 < sz.S := by omega
    obtain ⟨_, _, _, _, ht40, ht41⟩ := eval_loop_trips F hg
    refine ⟨fun _ => ht41, fun iter hit box hbox hgd layout hlay => ?_⟩
    dsimp only [InBox] at hbox
    obtain ⟨n, hn, hiter_n⟩ := hit
    rw [ht40, Option.some.injEq] at hn; subst hn
    have hiter : iter < 8 := by omega
    obtain ⟨ht29, ht32, _, ht47, ht37, _, ht48, ht46⟩ := eval_read_common F hg hiter hbox
    obtain ⟨mb, hmb, _, hmb_dims, _, hbase, hS512, sb, hsb, _, hsb_lt⟩ := F.hmb hS_pos
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := t40, tripsHold := t41, site := 90, entry := t29 }) iter (some 8192) box
    have hdim0 : evalInt env M₀ (.var (.tmapDim 192 0)) = some 512 := by
      simp only [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmb, hmb_dims, Option.bind_some, Option.map_some,
        List.getElem?_cons_zero, ↓reduceIte]; rfl
    have hdim1 : evalInt env M₀ (.var (.tmapDim 192 1)) = some ((sz.S * 512 : ℕ) : ℤ) := by
      simp only [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmb, hmb_dims, Option.bind_some, Option.map_some,
        List.getElem?_cons_succ, List.getElem?_cons_zero, ↓reduceIte]; rfl
    have he_kge := evalInt_setp_s (c := .ge) (w := .w32) ht32 (evalInt_const env M₀ 0)
    have he_klt := evalInt_setp_u (c := .lt) (w := .w32) ht32 hdim0
    have he_k := evalInt_pbin_and he_kge he_klt
    have he_rge := evalInt_setp_s (c := .ge) (w := .w32) ht47 (evalInt_const env M₀ 0)
    have he_rlt := evalInt_setp_u (c := .lt) (w := .w32) ht47 hdim1
    have he_r := evalInt_pbin_and he_rge he_rlt
    have he_kr := evalInt_pbin_and he_k he_r
    have hgd1 := (holdsIn_pbin_and_iff ht29 he_kr).mp hgd
    have hgd2 := (holdsIn_pbin_and_iff he_k he_r).mp ((holdsIn_iff_evalInt he_kr).mpr hgd1.2)
    have hgd3 := (holdsIn_pbin_and_iff he_rge he_rlt).mp ((holdsIn_iff_evalInt he_r).mpr hgd2.2)
    have hge47 : HoldsIn env M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) t47 (.const 0)) :=
      (holdsIn_iff_evalInt he_rge).mpr hgd3.1
    have hrow_s32 : cid.x / 16 * 512 + (cid.x % 4 * 128 + box / 64) < 2 ^ 31 :=
      read_guard_row_lt_2_31 (by omega) ht47 hge47
    obtain ⟨hidx, haddr⟩ := read_event_lands_ab (sz := sz) (viewIdx := 1) hiter hbox hmb hsb hsb_lt hbase
      (by omega) (by omega) ht47 ht48 hrow_s32 ht37 ht46
    dsimp only [MemSpec.of, memSpec, sm100_bmn_bnk_mn_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, _, hidx, _, haddr, by decide, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    have hN := F.hN
    have hK := F.hK
    refine ⟨Or.inr ?_, ?_⟩
    · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
    · intro e he
      rcases e with ⟨es, en, ek, ⟨⟩⟩
      change [((es : ℕ) : ℤ), ((en : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
      obtain ⟨hes, hen, hek⟩ := he
      refine ⟨_, .float .bf16, .w16, ?_, rfl, rfl, rfl, Or.inl trivial⟩
      dsimp only [memSpec, MemSpec.of]
      have hstr_b : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
          some (.tensorMap "_ZN9deep_gemm26sm100_bmn_bnk_mn_gemm_implILj512ELj512ELj512ELj128ELj128ELj64ELj8ELj128ELj128ELj4ELj128EEEvj14CUtensorMap_stS1_S1__param_2" 0 (.stride 0 2) (.int .w64 true)) := rfl
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, hstr_b, Option.isSome_some, hmb, hsb, hes, hen, hek]

/-! ## 6. Packaged Top-Level Structural Bundle & Axiom Audit -/

theorem all_structural : summary.BoxAllStructural (memSpec (𝕜 := 𝕜)) :=
  StructuralSummary.BoxAllStructural.of_goals (memSpec (𝕜 := 𝕜)) summary
    view_forms output_places cuts_hold writes_land read_events_land one_writer elements_written

end StructuralProofs

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms output_places
#print axioms elements_written
#print axioms all_structural

end DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Structural
