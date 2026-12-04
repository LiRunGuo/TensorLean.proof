import DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for DeepGEMM
`sm100_tf32_hc_prenorm_gemm_impl` (`sm100_45d9ef0842`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN9deep_gemm31sm100_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_tf32_hc_prenorm_gemm
  (sm100_tf32_hc_prenorm_gemm_impl_spec)

namespace DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 32)
private def t1 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.const 3)) (SymTerm.const 0)
private def t2 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t3 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t0) (SymTerm.const 2)
private def t4 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6)
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 4294967292)) (SymTerm.const 4)) (t3)) (t4)
private def t6 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 2))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 1)))) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t2) (SymTerm.const 3))
private def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 64)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t3))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t2)) (SymTerm.const 16))
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 256) (t8)
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t9) (SymTerm.const 256)) (SymTerm.const 256)
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t9) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t10) (SymTerm.const 256))
private def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t11) (SymTerm.const 2)) (SymTerm.const 7)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t11) (SymTerm.const 6)) (SymTerm.const 3)) (SymTerm.const 5))) (SymTerm.const 128)) (SymTerm.const 0)
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.const 8)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 224) (t8)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t14) (SymTerm.const 256)) (SymTerm.const 256)
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t15) (SymTerm.const 256))
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t16) (SymTerm.const 2)) (SymTerm.const 7)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t16) (SymTerm.const 6)) (SymTerm.const 3)) (SymTerm.const 5))) (SymTerm.const 128)) (SymTerm.const 0)
private def t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 32)
private def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 32)
private def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t19) (SymTerm.const 64))
private def t21 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t18)
private def t22 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t20)
private def t23 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 1))
private def t24 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 2))
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.const 64)
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.const 0)) (SymTerm.const 63)) (SymTerm.const 5))) (SymTerm.const 0)
private def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 128) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 256))
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.const 4294967168)
private def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t28) (t29)
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)) (SymTerm.const 64)
private def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t4) (t31)
private def t33 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t32) (SymTerm.var (Var.tmapDim 64 1)))
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t32)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 64 1)) (SymTerm.const 2)) (SymTerm.const 2))
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 64)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t31))
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 0))) (SymTerm.const 256)
private def t37 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t29)
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t28) (t18)
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t19) (SymTerm.const 32)
private def t40 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t39) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t39) (SymTerm.var (Var.tmapDim 192 1)))
private def t41 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t39)
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 192 1)) (SymTerm.const 4)) (SymTerm.const 4))
private def t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.const 4294967200)) (t18)
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.const 4294967232)
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t44) (t29)
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t36)
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t44) (t18)
private def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.const 4294967264)) (t18)
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (t29)
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 128) (t36)
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (t18)
private def t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.const 32)) (t18)
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.const 64)
private def t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t53) (t29)
private def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 192) (t36)
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t53) (t18)
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.const 96)) (t18)

private theorem summary_eq : summary =
  { ntid := 256
    params := [(0, Width.w32), (448, Width.w64)]
    writes := [
  { site := 2709
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t1) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t5) (SymTerm.var (Var.param 0 (Width.w32)))))) (t6)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 448 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t5) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.const 0, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t7) (SymTerm.const 64)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t10)]
    writerThread := t12
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t12) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t11) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t12) (SymTerm.const 32)) (SymTerm.const 2))) (SymTerm.const 4)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t12) (SymTerm.const 5))) (SymTerm.const 64)))] },
  { site := 2726
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t1) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t13) (SymTerm.var (Var.param 0 (Width.w32)))))) (t6)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 448 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t13) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.const 0, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t7) (SymTerm.const 56)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t15)]
    writerThread := t17
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t16) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t17) (SymTerm.const 32)) (SymTerm.const 2))) (SymTerm.const 4)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t17) (SymTerm.const 5))) (SymTerm.const 64)))] },
  { site := 781
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t18) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t18) (SymTerm.var (Var.tmapDim 320 0)))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t20) (SymTerm.var (Var.tmapDim 320 1))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 320)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 320 1)) (SymTerm.const 4)) (SymTerm.const 4)))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0, t22, t21] }
    loop := none
    boxElems := some 2048
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.const 64))]
    writerThread := SymTerm.const 0
    writerInst := [(Var.boxElem, t26)]
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 0))) (SymTerm.const 0), SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 2048), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t26) (SymTerm.const 32)) (SymTerm.const 64))), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t26) (SymTerm.const 32)))] }
  ]
    reads := [
  { site := 194
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t30) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t30) (SymTerm.var (Var.tmapDim 64 0)))) (t33)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t30)) (SymTerm.const 2))) (t34)
    bytes := 2
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 4096
    lift := .elems ({ view := 0, indices := [t35, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t36) (t37)] }) 1
    cells := [] },
  { site := 197
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t38) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t38) (SymTerm.var (Var.tmapDim 192 0)))) (t40)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t38)) (SymTerm.const 4))) (t42)
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 1024
    lift := .elems ({ view := 1, indices := [t41, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t36) (t21)] }) 1
    cells := [] },
  { site := 200
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t43) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t43) (SymTerm.var (Var.tmapDim 192 0)))) (t40)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t43)) (SymTerm.const 4))) (t42)
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 1024
    lift := .elems ({ view := 1, indices := [t41, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t36)) (t21)] }) 1
    cells := [] },
  { site := 216
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t45) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t45) (SymTerm.var (Var.tmapDim 64 0)))) (t33)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t45)) (SymTerm.const 2))) (t34)
    bytes := 2
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 4096
    lift := .elems ({ view := 0, indices := [t35, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t46) (t37)] }) 1
    cells := [] },
  { site := 218
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t47) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t47) (SymTerm.var (Var.tmapDim 192 0)))) (t40)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t47)) (SymTerm.const 4))) (t42)
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 1024
    lift := .elems ({ view := 1, indices := [t41, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t46) (t21)] }) 1
    cells := [] },
  { site := 221
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t48) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t48) (SymTerm.var (Var.tmapDim 192 0)))) (t40)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t48)) (SymTerm.const 4))) (t42)
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 1024
    lift := .elems ({ view := 1, indices := [t41, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 96) (t36)) (t21)] }) 1
    cells := [] },
  { site := 235
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t49) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t49) (SymTerm.var (Var.tmapDim 64 0)))) (t33)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t49)) (SymTerm.const 2))) (t34)
    bytes := 2
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 4096
    lift := .elems ({ view := 0, indices := [t35, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t50) (t37)] }) 1
    cells := [] },
  { site := 237
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t51) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t51) (SymTerm.var (Var.tmapDim 192 0)))) (t40)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t51)) (SymTerm.const 4))) (t42)
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 1024
    lift := .elems ({ view := 1, indices := [t41, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t50) (t21)] }) 1
    cells := [] },
  { site := 240
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t52) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t52) (SymTerm.var (Var.tmapDim 192 0)))) (t40)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t52)) (SymTerm.const 4))) (t42)
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 1024
    lift := .elems ({ view := 1, indices := [t41, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 160) (t36)) (t21)] }) 1
    cells := [] },
  { site := 253
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t54) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t54) (SymTerm.var (Var.tmapDim 64 0)))) (t33)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t54)) (SymTerm.const 2))) (t34)
    bytes := 2
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 4096
    lift := .elems ({ view := 0, indices := [t35, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t55) (t37)] }) 1
    cells := [] },
  { site := 255
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t56) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t56) (SymTerm.var (Var.tmapDim 192 0)))) (t40)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t56)) (SymTerm.const 4))) (t42)
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 1024
    lift := .elems ({ view := 1, indices := [t41, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t55) (t21)] }) 1
    cells := [] },
  { site := 257
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t57) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t57) (SymTerm.var (Var.tmapDim 192 0)))) (t40)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t57)) (SymTerm.const 4))) (t42)
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }
    boxElems := some 1024
    lift := .elems ({ view := 1, indices := [t41, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 224) (t36)) (t21)] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] } := rfl

private theorem summary_ntid : summary.ntid = 256 := by rw [summary_eq]

/-! ## 2. Bitwise Helpers & Launch / TensorMap Precondition Extraction -/

private theorem nat_and_pow2_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

private theorem nat_or_disjoint (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = b * 2 ^ k + a := by
  have := or_eq_add_of_dvd k (show 2 ^ k ∣ b * 2 ^ k from ⟨b, by ring⟩) ha
  rw [Nat.or_comm] at this
  exact this

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨"shape_m", _, 0, .int .w32 false, params[0]'(by decide), rfl, List.getElem_mem _,
      rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"sqr_sum", _, 0, .pointer (.float .fp32), params[4]'(by decide), rfl, List.getElem_mem _,
      rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, sm100_tf32_hc_prenorm_gemm_impl_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;>
    · refine ⟨rfl, ?_⟩
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
        Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
      norm_num

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hload_0   : MemRead.load L.param 0 .w32 = some (.int (sz.M : ℤ))
  hload_448 : MemRead.load L.param 448 .w64 = some (.int (paramInt L 448 .w64))
  hint_448  : MemRead.intAt? L.param 448 .w64 = some (paramInt L 448 .w64)
  hptr_lo   : 0 ≤ paramInt L 448 .w64
  hptr_hi   : paramInt L 448 .w64 < 2 ^ 64
  hN        : sz.N = 24
  hK        : sz.K = 4096
  hS        : sz.S = 1
  hgx       : L.nctaid.x = (sz.M + 63) / 64
  hgy       : L.nctaid.y = 1
  hgz       : L.nctaid.z = 1
  hM_lt     : sz.M < 2 ^ 32
  hmd       : sz.M > 0 → ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w32 ∧ md.dims = [24, sz.M, 1] ∧
                md.wellFormed = true ∧ md.base < 2 ^ 64 ∧ sz.M ≤ 2 ^ 31 ∧
                ∃ sd0 sd1 : Nat, md.strides = [sd0, sd1] ∧ sd0 % 16 = 0 ∧ sd0 < 2 ^ 40
  hma       : sz.M > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [4096, sz.M] ∧
                ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧ sz.M ≤ 2 ^ 31 ∧
                ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40
  hmb       : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w32 ∧ mb.dims = [4096, 24] ∧
                mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
                ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  obtain ⟨hload0, hint0, hp0_lo, hp0_hi⟩ :=
    hL.intParam_facts (off := 0) (w := .w32) (by rw [summary_eq]; decide) (by rw [summary_eq]; decide)
  obtain ⟨hload448, hint448, hp448_lo, hp448_hi⟩ :=
    hL.intParam_facts (off := 448) (w := .w64) (by rw [summary_eq]; decide) (by rw [summary_eq]; decide)
  have hpre_raw := hpre
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_tf32_hc_prenorm_gemm_impl_spec,
    Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
  rcases hpre_raw with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, hM_in, hN_in, hK_in, hS_in, hG_in, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0] at hM_in hN_in hK_in hS_in hG_in
  have hp0_eq : paramInt L 0 .w32 = (sz.M : ℤ) := by omega
  have hN_eq : sz.N = 24 := by omega
  have hK_eq : sz.K = 4096 := by omega
  have hS_eq : sz.S = 1 := by omega
  have hgx_eq : L.nctaid.x = (sz.M + 63) / 64 := by
    have hgx := hG_in.1
    rw [hp0_eq, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    omega
  have hgy_eq : L.nctaid.y = 1 := by have := hG_in.2.1; omega
  have hgz_eq : L.nctaid.z = 1 := by have := hG_in.2.2; omega
  have hM_lt : sz.M < 2 ^ 32 := by simp [Width.bits] at hp0_hi; omega
  have hptr_hi : paramInt L 448 .w64 < 2 ^ 64 := by simpa [Width.bits] using hp448_hi
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, _⟩ := hall sz s i hpre
  obtain ⟨ht_in, ht_out⟩ := htmaps _ rfl
  dsimp only [sm100_tf32_hc_prenorm_gemm_impl_spec] at ht_in ht_out
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in ht_out
  rcases ht_in with ⟨ha_map, hb_map, _⟩
  rcases ht_out with ⟨hd_map, _⟩
  have hmd : sz.M > 0 → ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w32 ∧ md.dims = [24, sz.M, 1] ∧
      md.wellFormed = true ∧ md.base < 2 ^ 64 ∧ sz.M ≤ 2 ^ 31 ∧
      ∃ sd0 sd1 : Nat, md.strides = [sd0, sd1] ∧ sd0 % 16 = 0 ∧ sd0 < 2 ^ 40 := by
    intro hMpos
    have hv := hd_map.1 _ rfl
      ⟨⟨0, by omega⟩, ⟨0, hMpos⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_d" rfl _ 0 (.float .fp32) rfl
      (params[3]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨md, hmd_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : md.dims = [24, sz.M, 1] := by
      cases hd0 : md.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil => simp [hd0] at hext'
          | cons d2 ds3 =>
            cases ds3 with
            | nil =>
              simp [hd0, Spec.Lowering.eval, SrcValue.toInt, hN_eq, hS_eq] at hext'
              obtain ⟨h0, h1, h2⟩ := hext'
              have : d0 = 24 := by omega
              have : d1 = sz.M := by omega
              have : d2 = 1 := by omega
              subst_vars; rfl
            | cons _ _ => simp [hd0] at hext'
    have hmw := hT 320 md hmd_eq
    have hM_le : sz.M ≤ 2 ^ 31 := (hmw.2.2 sz.M (by rw [hdims]; simp)).2
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsd : ∃ sd0 sd1 : Nat, md.strides = [sd0, sd1] ∧ sd0 % 16 = 0 ∧ sd0 < 2 ^ 40 := by
      cases hs : md.strides with
      | nil => simp [hs] at hslen
      | cons sd0 ss =>
        cases ss with
        | nil => simp [hs] at hslen
        | cons sd1 ss2 =>
          cases ss2 with
          | nil => exact ⟨sd0, sd1, rfl, hsf sd0 (by simp [hs])⟩
          | cons _ _ => simp [hs] at hslen
    have helem' : md.elem = .w32 := by
      change some Width.w32 = some md.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨md, hmd_eq, helem', hdims, hmw.1, hmw.2.1, hM_le, hsd⟩
  have hma : sz.M > 0 → ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [4096, sz.M] ∧
      ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧ sz.M ≤ 2 ^ 31 ∧
      ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
    intro hMpos
    have hv := ha_map.1 _ rfl
      ⟨⟨0, hMpos⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .bf16) rfl
      (params[1]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨ma, hma_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : ma.dims = [4096, sz.M] := by
      cases hd0 : ma.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.toInt, hK_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have : d0 = 4096 := by omega
            have : d1 = sz.M := by omega
            subst_vars; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 64 ma hma_eq
    have hM_le : sz.M ≤ 2 ^ 31 := (hmw.2.2 sz.M (by rw [hdims]; simp)).2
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
    exact ⟨ma, hma_eq, helem', hdims, hmw.1, hmw.2.1, hM_le, hsa⟩
  have hmb : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w32 ∧ mb.dims = [4096, 24] ∧
      mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
      ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
    have hv := hb_map.1 _ rfl
      ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨⟩⟩ "tensor_map_b" rfl _ 0 (.float .fp32) rfl
      (params[2]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mb, hmb_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mb.dims = [4096, 24] := by
      cases hd0 : mb.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            simp [hd0, Spec.Lowering.eval, SrcValue.toInt, hK_eq, hN_eq] at hext'
            obtain ⟨h0, h1⟩ := hext'
            have : d0 = 4096 := by omega
            have : d1 = 24 := by omega
            subst_vars; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmw := hT 192 mb hmb_eq
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
    rw [hdims] at hslen
    have hsb : ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
      cases hs : mb.strides with
      | nil => simp [hs] at hslen
      | cons sb ss =>
        cases ss with
        | nil => exact ⟨sb, rfl, hsf sb (by simp [hs])⟩
        | cons _ _ => simp [hs] at hslen
    have helem' : mb.elem = .w32 := by
      change some Width.w32 = some mb.elem at helem
      exact (Option.some.inj helem).symm
    exact ⟨mb, hmb_eq, helem', hdims, hmw.1, hmw.2.1, hsb⟩
  rw [hp0_eq] at hload0
  exact ⟨hload0, hload448, hint448, hp448_lo, hptr_hi, hN_eq, hK_eq, hS_eq, hgx_eq, hgy_eq, hgz_eq, hM_lt, hmd, hma, hmb⟩

/-! ## 3. Symbolic Evaluation for `sqr_sum` Writes (Writes 0 & 1) and TMA `d` Write (Write 2) -/

private theorem eval_sqrsum_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (hg : InGrid L summary.ntid cid t) :
    let env := cutIterBoxEnv cuts L cid t none 0 none 0
    evalInt env M₀ t2 = some ((t / 32 : ℕ) : ℤ) ∧
    evalInt env M₀ t1 = some (if t % 4 ≠ 0 then 1 else 0) ∧
    evalInt env M₀ t6 = some (if 4 ≤ t / 32 then 1 else 0) ∧
    (∃ z, evalInt env M₀ t5 = some z) ∧
    (∃ z, evalInt env M₀ t13 = some z) ∧
    (4 ≤ t / 32 →
      let m0 : ℕ := cid.x * 64 + (t / 32 - 4) * 16 + (t % 32) / 4
      evalInt env M₀ t5 = some (m0 : ℤ) ∧
      evalInt env M₀ t13 = some ((m0 + 8 : ℕ) : ℤ) ∧
      evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w64⟩) t7 (.const 64)) = some (m0 : ℤ) ∧
      evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w64⟩) t7 (.const 56)) = some ((m0 + 8 : ℕ) : ℤ)) := by
  intro env
  have hcx_lt : cid.x < (sz.M + 63) / 64 := F.hgx ▸ hg.1
  have ht_lt : t < 256 := by rw [summary_ntid] at hg; exact hg.2.2.2
  have hM_lt := F.hM_lt
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some cid.x := rfl
  have ht_e : evalInt env M₀ (.var .tid) = some t := rfl
  have ht0 : evalInt env M₀ t0 = some ((t % 32 : ℕ) : ℤ) := by
    dsimp only [t0]; rw [evalInt_rem_u32 ht_e (by omega) (by decide) (by decide)]; norm_cast
  have ht1 : evalInt env M₀ t1 = some (if t % 4 ≠ 0 then 1 else 0) := by
    dsimp only [t1]
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t0 (.const 3)) = some ((t % 4 : ℕ) : ℤ) := by
      rw [evalInt_and32_b ht0 (by omega) (by omega) (by decide) (by decide)]
      simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 2 ^ 2 - 1 by rfl, nat_and_pow2_sub_one]
      congr 1; omega
    rw [evalInt_setp_s hand (evalInt_const _ _ _)]
    rw [toSigned_eq_self (by omega) (by simp [Width.bits]; omega), toSigned_eq_self (by decide) (by decide)]
    simp only [Cmp.eval, ne_eq, decide_eq_true_eq, Option.some.injEq]
    split_ifs <;> omega
  have ht2 : evalInt env M₀ t2 = some ((t / 32 : ℕ) : ℤ) := by
    dsimp only [t2]; rw [show (5 : ℤ) = (5 : ℕ) from rfl, evalInt_shr32_u (by decide) ht_e, Option.some.injEq]; omega
  have ht3 : evalInt env M₀ t3 = some (((t % 32) / 4 : ℕ) : ℤ) := by
    dsimp only [t3]; rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr32_u (by decide) ht0, Option.some.injEq]; omega
  have ht4 : evalInt env M₀ t4 = some ((cid.x * 64 : ℕ) : ℤ) := by
    dsimp only [t4]; rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shl32 (by decide) hcx_e, Option.some.injEq]; omega
  have ht6 : evalInt env M₀ t6 = some (if 4 ≤ t / 32 then 1 else 0) := by
    dsimp only [t6]
    have h2 := evalInt_setp_s (c := .eq) (w := .w32) ht2 (evalInt_const env M₀ 2)
    have h2n := evalInt_pnot h2
    have h1 := evalInt_setp_s (c := .eq) (w := .w32) ht2 (evalInt_const env M₀ 1)
    have h1n := evalInt_pnot h1
    have h12 := evalInt_pbin_and h2n h1n
    have h0 := evalInt_setp_s (c := .ne) (w := .w32) ht2 (evalInt_const env M₀ 0)
    have h120 := evalInt_pbin_and h12 h0
    have h3 := evalInt_setp_u (c := .gt) (w := .w32) ht2 (evalInt_const env M₀ 3)
    rw [evalInt_pbin_and h120 h3]
    rw [toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (by decide : (0 : ℤ) ≤ 2) (by decide),
        toSigned_eq_self (by decide : (0 : ℤ) ≤ 1) (by decide),
        toSigned_eq_self (by decide : (0 : ℤ) ≤ 0) (by decide)]
    have hw : t / 32 < 8 := by omega
    set w := t / 32
    interval_cases w <;> decide
  have ht5_any : ∃ z, evalInt env M₀ t5 = some z := by
    dsimp only [t5]
    have h1 := evalInt_add32 (bas := .s) ht2 (evalInt_const env M₀ 4294967292)
    have h2 := evalInt_shl32 (bas := .b) (by decide : 4 ≤ 32) h1
    have h3 := evalInt_add32 (bas := .s) h2 ht3
    exact ⟨_, evalInt_add32 (bas := .s) h3 ht4⟩
  have ht13_any : ∃ z, evalInt env M₀ t13 = some z := by
    obtain ⟨z, hz⟩ := ht5_any
    dsimp only [t13]; exact ⟨_, evalInt_add32 (bas := .s) hz (evalInt_const env M₀ 8)⟩
  refine ⟨ht2, ht1, ht6, ht5_any, ht13_any, ?_⟩
  intro hw4 m0
  have ht5 : evalInt env M₀ t5 = some (m0 : ℤ) := by
    dsimp only [t5]
    have hsub : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t2 (.const 4294967292)) = some ((t / 32 - 4 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht2 (evalInt_const env M₀ 4294967292), Option.some.injEq]; omega
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t2 (.const 4294967292)) (.const 4)) = some (((t / 32 - 4) * 16 : ℕ) : ℤ) := by
      rw [show (4 : ℤ) = (4 : ℕ) from rfl, evalInt_shl32 (by decide) hsub, Option.some.injEq]; omega
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t2 (.const 4294967292)) (.const 4)) t3) = some (((t / 32 - 4) * 16 + (t % 32) / 4 : ℕ) : ℤ) := by
      rw [evalInt_add32 hshl ht3, Option.some.injEq]; omega
    rw [evalInt_add32 ha1 ht4, Option.some.injEq]; dsimp [m0]; omega
  have ht13 : evalInt env M₀ t13 = some ((m0 + 8 : ℕ) : ℤ) := by
    dsimp only [t13]; rw [evalInt_add32 ht5 (evalInt_const env M₀ 8), Option.some.injEq]; dsimp [m0]; omega
  have ht7 : evalInt env M₀ t7 = some ((m0 + 64 : ℕ) : ℤ) := by
    dsimp only [t7]
    have hm1 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.sreg .ctaidX)) (.const 64)) = some ((cid.x * 64 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hcx_e (evalInt_const env M₀ 64), Option.some.injEq]; omega
    have hc3 := evalInt_cvt_u32_u64 ht3 (by omega) (by omega)
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.sreg .ctaidX)) (.const 64)) (.app1 (.cvt false .w32 false .w64 .w64) t3)) = some ((cid.x * 64 + (t % 32) / 4 : ℕ) : ℤ) := by
      rw [evalInt_add64 hm1 hc3, Option.some.injEq]; omega
    have hc2 := evalInt_cvt_u32_u64 ht2 (by omega) (by omega)
    have hm2 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) t2) (.const 16)) = some (((t / 32) * 16 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hc2 (evalInt_const env M₀ 16), Option.some.injEq]; omega
    rw [evalInt_add64 ha1 hm2, Option.some.injEq]; dsimp [m0]; omega
  have he0 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w64⟩) t7 (.const 64)) = some (m0 : ℤ) := by
    rw [evalInt_sub64 ht7 (evalInt_const env M₀ 64), Option.some.injEq]; dsimp [m0]; omega
  have he1 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w64⟩) t7 (.const 56)) = some ((m0 + 8 : ℕ) : ℤ) := by
    rw [evalInt_sub64 ht7 (evalInt_const env M₀ 56), Option.some.injEq]; dsimp [m0]; omega
  exact ⟨ht5, ht13, he0, he1⟩

private theorem sqrsum_guard_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (hg : InGrid L summary.ntid cid t)
    {rowTerm : SymTerm} {row : ℕ}
    (hrow_any : ∃ z, evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ rowTerm = some z)
    (hrow_eval : 4 ≤ t / 32 → evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ rowTerm = some (row : ℤ))
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t none 0 none 0) M₀
      (.app2 (.pbin .and) (.app1 .pnot (.app2 (.pbin .or) t1 (.app2 (.setp .ge ⟨.u, .w32⟩) rowTerm (.var (.param 0 .w32))))) t6)) :
    4 ≤ t / 32 ∧ t % 4 = 0 ∧ row < sz.M := by
  set env := cutIterBoxEnv cuts L cid t none 0 none 0
  obtain ⟨_, ht1, ht6, _, _, _⟩ := eval_sqrsum_common F hg
  have hp0_e : evalInt env M₀ (.var (.param 0 .w32)) = some (sz.M : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  obtain ⟨z, hz⟩ := hrow_any
  have hge0 := evalInt_setp_u (c := .ge) (w := .w32) hz hp0_e
  have hor0 := evalInt_pbin_or ht1 hge0
  have hnot0 := evalInt_pnot hor0
  have h10 := (holdsIn_pbin_and_iff hnot0 ht6).mp hgd
  have hw4 : 4 ≤ t / 32 := by have h := h10.2; split_ifs at h <;> omega
  have hge := evalInt_setp_u (c := .ge) (w := .w32) (hrow_eval hw4) hp0_e
  have hor := evalInt_pbin_or ht1 hge
  have hnot := evalInt_pnot hor
  have h1 := (holdsIn_pbin_and_iff hnot ht6).mp hgd
  have hnot1 := h1.1
  simp only [Cmp.eval, decide_eq_true_eq] at hnot1
  by_cases hm : t % 4 = 0
  · by_cases hr : row < sz.M
    · exact ⟨hw4, hm, hr⟩
    · simp [hm, show (sz.M : ℤ) ≤ row by omega] at hnot1
  · simp [hm] at hnot1

private theorem sqrsum_write_lands_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat}
    {rowTerm elemTerm : SymTerm} {row : ℕ}
    (hrow_lt : row < sz.M)
    (hrow_eval : evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ rowTerm = some (row : ℤ))
    (helem_eval : evalInt (cutIterBoxEnv cuts L cid t none 0 none 0) M₀ elemTerm = some (row : ℤ))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t none 0 none 0
    let addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 })
      (SymTerm.var (Var.param 448 (Width.w64)))
      (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) rowTerm (SymTerm.const 4))
    ∃ view : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)),
      layout.outputs[1]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 1, indices := [SymTerm.const 0, elemTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 1 ∧ (widthOfBytes 4).isSome ∧
        (∀ k < 1, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - k * w_t.bytes) % 4 = 0)) := by
  intro env addr
  have hM_lt := F.hM_lt
  dsimp only [MemSpec.of, memSpec, sm100_tf32_hc_prenorm_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [0, (row : ℤ)], ?_, ?_⟩
  · dsimp only [env]; simp [ViewElem.indicesAt, evalInt_const, helem_eval]
  have hp448_e : evalInt env M₀ (.var (.param 448 .w64)) = some (paramInt L 448 .w64) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, F.hload_448]
  have haddr : evalInt env M₀ addr = some ((paramInt L 448 .w64 + (row : ℤ) * 4) % 2 ^ 64) := by
    dsimp only [addr]
    have hm := evalInt_mulWide_u32 hrow_eval (evalInt_const env M₀ 4) (by omega) (by omega) (by decide) (by decide)
    exact evalInt_add64 hp448_e hm
  refine ⟨_, haddr, by decide, by decide, ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
  have hS := F.hS
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨es, em, ⟨⟩⟩
  change [((es : ℕ) : ℤ), ((em : ℕ) : ℤ)] = _ at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨hes, hem⟩ := he
  refine ⟨paramInt L 448 .w64 + (row : ℤ) * 4, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
  dsimp only [memSpec, MemSpec.of]
  have hp0_int : MemRead.intAt? L.param 0 .w32 = some (sz.M : ℤ) := by
    simp [MemRead.intAt?, F.hload_0]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Spec.Shape.at,
    F.hint_448, hp0_int, hes, hem]
  ring

private theorem eval_tma_d_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t box : Nat}
    (hg : InGrid L summary.ntid cid t) (hbox : box < 2048) :
    let env := cutIterBoxEnv cuts L cid t none 0 (some 2048) box
    let nIdx : ℕ := box % 32
    let mIdx : ℕ := cid.x * 64 + box / 32
    evalInt env M₀ t18 = some (nIdx : ℤ) ∧
    evalInt env M₀ t20 = some (mIdx : ℤ) ∧
    evalInt env M₀ t21 = some (nIdx : ℤ) ∧
    (mIdx < 2 ^ 31 → evalInt env M₀ t22 = some (mIdx : ℤ)) := by
  intro env nIdx mIdx
  have hcx_lt : cid.x < (sz.M + 63) / 64 := F.hgx ▸ hg.1
  have hM_lt := F.hM_lt
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some cid.x := rfl
  have hbox_e : evalInt env M₀ (.var .boxElem) = some box := rfl
  have ht4 : evalInt env M₀ t4 = some ((cid.x * 64 : ℕ) : ℤ) := by
    dsimp only [t4]; rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shl32 (by decide) hcx_e]; congr 1; omega
  have ht18 : evalInt env M₀ t18 = some (nIdx : ℤ) := by
    dsimp only [t18]; rw [evalInt_rem_u32 hbox_e (by omega) (by decide) (by decide)]; norm_cast
  have ht19 : evalInt env M₀ t19 = some ((box / 32 : ℕ) : ℤ) := by
    dsimp only [t19]; rw [evalInt_div_u32 hbox_e (by omega) (by omega) (by decide)]; norm_cast
  have ht20 : evalInt env M₀ t20 = some (mIdx : ℤ) := by
    dsimp only [t20]
    have hr : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t19 (.const 64)) = some ((box / 32 : ℕ) : ℤ) := by
      rw [evalInt_rem_u32 ht19 (by omega) (by decide) (by decide)]; congr 1; omega
    rw [evalInt_add32 ht4 hr]; congr 1; dsimp [mIdx]; omega
  have ht21 : evalInt env M₀ t21 = some (nIdx : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht18 (by omega) (by dsimp [nIdx]; omega)
  refine ⟨ht18, ht20, ht21, fun hm31 => evalInt_cvt_s32_s64_of_lt ht20 (by omega) (by omega)⟩

/-! ## 4. Main Structural Theorems (`cuts_hold`, `writes_land`, `one_writer`, `output_places`, `elements_written`) -/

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
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · -- Write 0: sqr_sum (m0)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨_, _, _, ht5_any, _, hm⟩ := eval_sqrsum_common F hg
    have ⟨hw4, _, hm_lt⟩ := sqrsum_guard_facts F hg ht5_any (fun h => (hm h).1) hgd
    obtain ⟨ht5, _, he0, _⟩ := hm hw4
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, hrun⟩ :=
      sqrsum_write_lands_common F hm_lt ht5 he0 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, Or.inl hrun⟩
  · -- Write 1: sqr_sum (m0 + 8)
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit; cases hbox
    obtain ⟨_, _, _, _, ht13_any, hm⟩ := eval_sqrsum_common F hg
    have ⟨hw4, _, hm_lt⟩ := sqrsum_guard_facts F hg ht13_any (fun h => (hm h).2.1) hgd
    obtain ⟨_, ht13, _, he1⟩ := hm hw4
    obtain ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, hrun⟩ :=
      sqrsum_write_lands_common F hm_lt ht13 he1 hlay
    exact ⟨v, hv, fl, hfl, idx, hidx, st, hst, hsp, hwb, Or.inl hrun⟩
  · -- Write 2: TMA tensor_map_d
    refine ⟨trivial, fun iter hit box hbox hgd layout hlay => ?_⟩
    cases hit
    dsimp only [InBox] at hbox
    have hcx_lt : cid.x < (sz.M + 63) / 64 := F.hgx ▸ hg.1
    have hMpos : sz.M > 0 := by omega
    obtain ⟨md, hmd, _, hmd_dims, _, hbase, hM_le, sd0, sd1, hsd, _, hsd0_lt⟩ := F.hmd hMpos
    obtain ⟨ht18, ht20, ht21, ht22_of⟩ := eval_tma_d_coords F hg hbox
    set env := cutIterBoxEnv cuts L cid t none 0 (some 2048) box
    have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some 24 := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have he_nge := evalInt_setp_s (c := .ge) (w := .w32) ht18 (evalInt_const env M₀ 0)
    have he_nlt := evalInt_setp_u (c := .lt) (w := .w32) ht18 hdim0
    have he_n := evalInt_pbin_and he_nge he_nlt
    have he_mge := evalInt_setp_s (c := .ge) (w := .w32) ht20 (evalInt_const env M₀ 0)
    have he_mlt := evalInt_setp_u (c := .lt) (w := .w32) ht20 hdim1
    have he_m := evalInt_pbin_and he_mge he_mlt
    have hgd1 := (holdsIn_pbin_and_iff he_n he_m).mp hgd
    have hgd_n := (holdsIn_pbin_and_iff he_nge he_nlt).mp ((holdsIn_iff_evalInt he_n).mpr hgd1.1)
    have hgd_m := (holdsIn_pbin_and_iff he_mge he_mlt).mp ((holdsIn_iff_evalInt he_m).mpr hgd1.2)
    have hn_lt : box % 32 < 24 := by
      have h := hgd_n.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
    have hm_lt : cid.x * 64 + box / 32 < sz.M := by
      have h := hgd_m.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
    have ht22 := ht22_of (by omega)
    dsimp only [MemSpec.of, memSpec, sm100_tf32_hc_prenorm_gemm_impl_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    refine ⟨_, rfl, _, rfl, [0, ((cid.x * 64 + box / 32 : ℕ) : ℤ), ((box % 32 : ℕ) : ℤ)], ?_, ?_⟩
    · dsimp only [env] at ht21 ht22 ⊢; simp [ViewElem.indicesAt, evalInt_const, ht21, ht22]
    have hbase_e : evalInt env M₀ (.var (.tmapBase 320)) = some (md.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 320 1)) = some (sd0 : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
    have haddr : evalInt env M₀
        (.app2 (.ibin .add ⟨.u, .w64⟩)
          (.app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 320)) (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t21 (.const 4)))
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t22 (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 4)) (.const 4))))
        = some (((md.base : ℤ) + (((cid.x * 64 + box / 32 : ℕ) : ℤ) * (sd0 / 4 : ℕ) + (box % 32 : ℕ)) * 4) % 2 ^ 64) := by
      have hn4 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t21 (.const 4)) = some (((box % 32 : ℕ) : ℤ) * 4) := by
        rw [evalInt_mulLo64 ht21 (evalInt_const env M₀ 4), Option.some.injEq]; omega
      have hb1 := evalInt_add64 (bas := .u) hbase_e hn4
      have hsd_d : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 4)) = some ((sd0 / 4 : ℕ) : ℤ) := by
        rw [evalInt_div_u64 hstr_e (by omega) (by omega) (by decide)]; norm_cast
      have hsd_m : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 4)) (.const 4)) = some (((sd0 / 4 : ℕ) : ℤ) * 4) := by
        rw [evalInt_mulLo64 hsd_d (evalInt_const env M₀ 4), Option.some.injEq]; omega
      have hm_s := evalInt_mulLo64 (bas := .u) ht22 hsd_m
      rw [evalInt_add64 hb1 hm_s, Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring
    refine ⟨_, haddr, by decide, by decide, Or.inl ?_⟩
    intro k hk
    change k < 1 at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
    have hS := F.hS; have hN := F.hN
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
    intro e he
    rcases e with ⟨es, em, en, ⟨⟩⟩
    change [((es : ℕ) : ℤ), ((em : ℕ) : ℤ), ((en : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨hes, hem, hen⟩ := he
    refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_d.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm31sm100_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf_param_3" 0 (.stride 0 4) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at,
      hstr_b, Option.isSome_some, hmd, hsd, hem, hen]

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
  dsimp only [MemSpec.of, memSpec, sm100_tf32_hc_prenorm_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  have hS := F.hS; have hN := F.hN
  rcases hw with rfl | rfl | rfl
  · cases hit; cases hbox; cases ho
    obtain ⟨_, _, _, ht5_any, _, hm⟩ := eval_sqrsum_common F hg
    have ⟨hw4, _, hm_lt⟩ := sqrsum_guard_facts F hg ht5_any (fun h => (hm h).1) hgd
    obtain ⟨_, _, he0, _⟩ := hm hw4
    simp [ViewElem.indicesAt, evalInt_const, he0] at hidx
    subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · cases hit; cases hbox; cases ho
    obtain ⟨_, _, _, _, ht13_any, hm⟩ := eval_sqrsum_common F hg
    have ⟨hw4, _, hm_lt⟩ := sqrsum_guard_facts F hg ht13_any (fun h => (hm h).2.1) hgd
    obtain ⟨_, _, _, he1⟩ := hm hw4
    simp [ViewElem.indicesAt, evalInt_const, he1] at hidx
    subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · cases hit; dsimp only [InBox] at hbox; cases ho
    have hcx_lt : cid.x < (sz.M + 63) / 64 := F.hgx ▸ hg.1
    have hMpos : sz.M > 0 := by omega
    obtain ⟨md, hmd, _, hmd_dims, _, _, hM_le, _⟩ := F.hmd hMpos
    obtain ⟨ht18, ht20, ht21, ht22_of⟩ := eval_tma_d_coords F hg hbox
    set env := cutIterBoxEnv cuts L cid t none 0 (some 2048) box
    have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some 24 := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
        cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have he_nge := evalInt_setp_s (c := .ge) (w := .w32) ht18 (evalInt_const env M₀ 0)
    have he_nlt := evalInt_setp_u (c := .lt) (w := .w32) ht18 hdim0
    have he_n := evalInt_pbin_and he_nge he_nlt
    have he_mge := evalInt_setp_s (c := .ge) (w := .w32) ht20 (evalInt_const env M₀ 0)
    have he_mlt := evalInt_setp_u (c := .lt) (w := .w32) ht20 hdim1
    have he_m := evalInt_pbin_and he_mge he_mlt
    have hgd1 := (holdsIn_pbin_and_iff he_n he_m).mp hgd
    have hgd_n := (holdsIn_pbin_and_iff he_nge he_nlt).mp ((holdsIn_iff_evalInt he_n).mpr hgd1.1)
    have hgd_m := (holdsIn_pbin_and_iff he_mge he_mlt).mp ((holdsIn_iff_evalInt he_m).mpr hgd1.2)
    have hn_lt : box % 32 < 24 := by
      have h := hgd_n.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
    have hm_lt : cid.x * 64 + box / 32 < sz.M := by
      have h := hgd_m.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
    have ht22 := ht22_of (by omega)
    simp [ViewElem.indicesAt, evalInt_const, ht21, ht22] at hidx
    subst hidx
    exact ⟨0, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩

theorem one_writer : summary.BoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  refine summary.boxOneWriter_of_elems_noPadding (memSpec (𝕜 := 𝕜)) (fun sz => ⟨_, rfl⟩) ?_ no_padding
  intro n₁ n₂ h₁ h₂ _
  have hlen : summary.writes.length = 3 := by rw [summary_eq]; rfl
  have h1' : n₁ < 3 := hlen ▸ h₁
  have h2' : n₂ < 3 := hlen ▸ h₂
  apply StructuralSummary.boxOneWriterElems_of_span_one
  · interval_cases n₁ <;> (revert h₁; rw [summary_eq]; intro _; rfl)
  · interval_cases n₂ <;> (revert h₂; rw [summary_eq]; intro _; rfl)
  · interval_cases n₁ <;> interval_cases n₂ <;> (revert h₁ h₂; rw [summary_eq]; intro _ _; rfl)

theorem output_places : summary.BoxOutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.boxOutputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) no_padding

theorem elements_written : summary.BoxElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k _ L M₀ sz s i cuts hL hT hM hSp hpre hcuts layout hlay view hview e
  have F := extract_pre_facts hL hT hSp hpre
  dsimp only [MemSpec.of, memSpec, sm100_tf32_hc_prenorm_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have hS := F.hS; have hN := F.hN; have hM_lt := F.hM_lt
  cases k with
  | zero =>
    -- View 0: output.d[s, m, n] covered by Write 2 (site 781, TMA)
    cases hview
    let es := e.1
    let em := e.2.1
    let en := e.2.2.1
    have hes0 : (es : ℕ) = 0 := by omega
    have hm_lt : (em : ℕ) < sz.M := em.isLt
    have hn_lt : (en : ℕ) < 24 := by omega
    have hMpos : sz.M > 0 := by omega
    obtain ⟨md, hmd, _, hmd_dims, _, _, hM_le, _⟩ := F.hmd hMpos
    let m : ℕ := em.val
    let n : ℕ := en.val
    let cid : Dim3 := ⟨m / 64, 0, 0⟩
    let box : ℕ := (m % 64) * 32 + n
    have htoInts : e.toInts = [0, (m : ℤ), (n : ℤ)] := by
      rcases e with ⟨es', em', en', ⟨⟩⟩
      change [((es' : ℕ) : ℤ), ((em' : ℕ) : ℤ), ((en' : ℕ) : ℤ)] = _
      simp only [List.cons.injEq, Nat.cast_inj, and_true, m, em, n, en]
      omega
    have hgrid : InGrid L summary.ntid cid 0 := by
      rw [summary_ntid]
      refine ⟨?_, ?_, ?_, by decide⟩
      · dsimp [cid]; rw [F.hgx]; omega
      · dsimp [cid]; rw [F.hgy]; decide
      · dsimp [cid]; rw [F.hgz]; decide
    -- Show Write 2 is in summary.writes and matches boxWriterAt
    let w2 : WriteEventSummary :=
      { site := 781
        guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t18) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t18) (SymTerm.var (Var.tmapDim 320 0)))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t20) (SymTerm.var (Var.tmapDim 320 1))))
        addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 320)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 320 1)) (SymTerm.const 4)) (SymTerm.const 4)))
        bytes := 4, span := 1, elem := { view := 0, indices := [SymTerm.const 0, t22, t21] },
        loop := none, boxElems := some 2048, atomic := false,
        writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.const 64))],
        writerThread := SymTerm.const 0, writerInst := [(Var.boxElem, t26)],
        writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 0))) (SymTerm.const 0), SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 2048), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t26) (SymTerm.const 32)) (SymTerm.const 64))), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t26) (SymTerm.const 32)))] }
    have hw2_mem : w2 ∈ summary.writes := by rw [summary_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine ⟨w2, hw2_mem, rfl, cid, 0, 0, box, ?_, hgrid, ?_, ?_, ?_, ?_, ?_⟩
    · -- boxWriterAt = some (cid, 0, 0, box)
      rw [htoInts]
      dsimp only [w2]
      unfold WriteEventSummary.boxWriterAt
      set env := withCutVal cuts (atIndices (launchEnv L) [0, (m : ℤ), (n : ℤ)])
      have ho1 : evalInt env M₀ (.var (.outIndex 1)) = some (m : ℤ) := rfl
      have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (n : ℤ) := rfl
      have ht23 : evalInt env M₀ t23 = some (m : ℤ) := evalInt_cvt_u32_u64 ho1 (by omega) (by omega)
      have ht24 : evalInt env M₀ t24 = some (n : ℤ) := evalInt_cvt_u32_u64 ho2 (by omega) (by omega)
      have hcta : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t23 (.const 64)) = some ((m / 64 : ℕ) : ℤ) := by
        rw [evalInt_div_u64 ht23 (by omega) (by omega) (by decide)]; norm_cast
      have ht25 : evalInt env M₀ t25 = some ((m % 64 : ℕ) : ℤ) := by
        dsimp only [t25]; rw [evalInt_rem_u64 ht23 (by omega) (by decide) (by decide)]; norm_cast
      have ht26 : evalInt env M₀ t26 = some (box : ℤ) := by
        dsimp only [t26]
        have hs24 : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t24 (.const 0)) = some (n : ℤ) := by
          rw [show (0 : ℤ) = (0 : ℕ) from rfl, evalInt_shr64_u (by decide) ht24, Option.some.injEq]; omega
        have ha24 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t24 (.const 0)) (.const 31)) = some (n : ℤ) := by
          rw [evalInt_and64_u hs24 (evalInt_const env M₀ 31) (by omega) (by omega) (by decide) (by decide)]
          simp only [Int.toNat_natCast, show (31 : ℤ).toNat = 2 ^ 5 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]
          omega
        have hl24 : evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t24 (.const 0)) (.const 31)) (.const 0)) = some (n : ℤ) := by
          change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (0 : ℕ))) = _
          rw [evalInt_shl64 (by decide) ha24, Option.some.injEq]; omega
        have ho_a : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t24 (.const 0)) (.const 31)) (.const 0))) = some (n : ℤ) := by
          rw [evalInt_or64_u (evalInt_const env M₀ 0) hl24 (by decide) (by decide) (by omega) (by omega)]
          simp
        have hs25 : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t25 (.const 0)) = some ((m % 64 : ℕ) : ℤ) := by
          rw [show (0 : ℤ) = (0 : ℕ) from rfl, evalInt_shr64_u (by decide) ht25, Option.some.injEq]; omega
        have ha25 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t25 (.const 0)) (.const 63)) = some ((m % 64 : ℕ) : ℤ) := by
          rw [evalInt_and64_u hs25 (evalInt_const env M₀ 63) (by omega) (by omega) (by decide) (by decide)]
          simp only [Int.toNat_natCast, show (63 : ℤ).toNat = 2 ^ 6 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]
          omega
        have hl25 : evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t25 (.const 0)) (.const 63)) (.const 5)) = some (((m % 64) * 32 : ℕ) : ℤ) := by
          change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (5 : ℕ))) = _
          rw [evalInt_shl64 (by decide) ha25, Option.some.injEq]; omega
        have ho_b : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t24 (.const 0)) (.const 31)) (.const 0))) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t25 (.const 0)) (.const 63)) (.const 5))) = some (box : ℤ) := by
          rw [evalInt_or64_u ho_a hl25 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
          simp only [Int.toNat_natCast]
          have hdisj := nat_or_disjoint n (m % 64) 5 (by omega)
          dsimp [box]; exact_mod_cast hdisj
        rw [evalInt_or64_u ho_b (evalInt_const env M₀ 0) (by omega) (by dsimp [box]; omega) (by decide) (by decide)]
        simp
      have hy : (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidX) = false := rfl
      have hz : (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidX) = false := rfl
      simp [List.lookup, hcta, ht26, evalInt_const, cid, hy, hz, Int.toNat_natCast]
      omega
    · dsimp only [w2]; trivial
    · dsimp only [w2, InBox, box]; omega
    · -- guard holds for Write 2
      have hbox_lt : box < 2048 := by dsimp [box]; omega
      obtain ⟨ht18, ht20, _, _⟩ := eval_tma_d_coords (cuts := cuts) F hgrid hbox_lt
      have hn_eq : box % 32 = n := by dsimp [box]; omega
      have hm_eq : cid.x * 64 + box / 32 = m := by dsimp [cid, box]; omega
      rw [hn_eq] at ht18; rw [hm_eq] at ht20
      dsimp only [w2]
      set env := cutIterBoxEnv cuts L cid 0 none 0 (some 2048) box
      have hdim0 : evalInt env M₀ (.var (.tmapDim 320 0)) = some 24 := by
        simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
          cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
      have hdim1 : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
          cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
      have h1 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t18 (.const 0)) = some 1 := by
        rw [evalInt_setp_s ht18 (evalInt_const env M₀ 0),
            toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
            toSigned_eq_self (by decide) (by decide)]
        simp [Cmp.eval]
      have h2 : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t18 (.var (.tmapDim 320 0))) = some 1 := by
        rw [evalInt_setp_u ht18 hdim0]; simp [Cmp.eval, show (n : ℤ) < 24 by omega]
      have h12 : evalInt env M₀ (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) t18 (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) t18 (.var (.tmapDim 320 0)))) = some 1 := by
        rw [evalInt_pbin_and h1 h2]; rfl
      have h3 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t20 (.const 0)) = some 1 := by
        rw [evalInt_setp_s ht20 (evalInt_const env M₀ 0),
            toSigned_eq_self (by omega) (by simp [Width.bits]; dsimp [m]; omega),
            toSigned_eq_self (by decide) (by decide)]
        simp [Cmp.eval]
      have h4 : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t20 (.var (.tmapDim 320 1))) = some 1 := by
        rw [evalInt_setp_u ht20 hdim1]; simp [Cmp.eval, show (m : ℤ) < sz.M by omega]
      have h34 : evalInt env M₀ (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) t20 (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) t20 (.var (.tmapDim 320 1)))) = some 1 := by
        rw [evalInt_pbin_and h3 h4]; rfl
      exact (holdsIn_pbin_and_iff h12 h34).mpr ⟨rfl, rfl⟩
    · dsimp only [w2]; rw [htoInts]; simp [runPos]
    · -- indicesAt = some idx.toInts
      have hbox_lt : box < 2048 := by dsimp [box]; omega
      obtain ⟨_, _, ht21, ht22_of⟩ := eval_tma_d_coords (cuts := cuts) F hgrid hbox_lt
      have hn_eq : box % 32 = n := by dsimp [box]; omega
      have hm_eq : cid.x * 64 + box / 32 = m := by dsimp [cid, box]; omega
      rw [hn_eq] at ht21; rw [hm_eq] at ht22_of
      have ht22 := ht22_of (by dsimp [m]; omega)
      dsimp only [w2]
      rw [htoInts]
      simp [ViewElem.indicesAt, evalInt_const, ht21, ht22, runPos, bumpLast]
  | succ k' =>
    cases k' with
    | zero =>
      -- View 1: output.sqr_sum[s, m] covered by Write 0 (m % 16 < 8) or Write 1 (m % 16 ≥ 8)
      cases hview
      let es := e.1
      let em := e.2.1
      have hes0 : (es : ℕ) = 0 := by omega
      have hm_lt : (em : ℕ) < sz.M := em.isLt
      let m : ℕ := em.val
      let cid : Dim3 := ⟨m / 64, 0, 0⟩
      let tid : ℕ := 128 + ((m % 64) / 16) * 32 + (m % 8) * 4
      have htoInts : e.toInts = [0, (m : ℤ)] := by
        rcases e with ⟨es', em', ⟨⟩⟩
        change [((es' : ℕ) : ℤ), ((em' : ℕ) : ℤ)] = _
        simp only [List.cons.injEq, Nat.cast_inj, and_true, m, em]
        omega
      have hgrid : InGrid L summary.ntid cid tid := by
        rw [summary_ntid]
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp [cid]; rw [F.hgx]; omega
        · dsimp [cid]; rw [F.hgy]; decide
        · dsimp [cid]; rw [F.hgz]; decide
        · dsimp [tid]; omega
      have htid_div : tid / 32 = 4 + (m % 64) / 16 := by dsimp [tid]; omega
      have htid_mod : tid % 32 = (m % 8) * 4 := by dsimp [tid]; omega
      have htid_m4 : tid % 4 = 0 := by dsimp [tid]; omega
      by_cases hm8 : m % 16 < 8
      · -- Covered by Write 0 (site 2709)
        let w0 : WriteEventSummary :=
          { site := 2709
            guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t1) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t5) (SymTerm.var (Var.param 0 (Width.w32)))))) (t6)
            addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 448 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t5) (SymTerm.const 4))
            bytes := 4, span := 1, elem := { view := 1, indices := [SymTerm.const 0, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t7) (SymTerm.const 64)] },
            loop := none, atomic := false, writerCta := [(Var.sreg (SReg.ctaidX), t10)], writerThread := t12, writerInst := [],
            writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t12) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t11) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t12) (SymTerm.const 32)) (SymTerm.const 2))) (SymTerm.const 4)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t12) (SymTerm.const 5))) (SymTerm.const 64)))] }
        have hw0_mem : w0 ∈ summary.writes := by rw [summary_eq]; exact List.mem_cons_self ..
        refine ⟨w0, hw0_mem, rfl, cid, tid, 0, 0, ?_, hgrid, ?_, ?_, ?_, ?_, ?_⟩
        · rw [htoInts]
          dsimp only [w0]
          unfold WriteEventSummary.boxWriterAt
          set env := withCutVal cuts (atIndices (launchEnv L) [0, (m : ℤ)])
          have ho1 : evalInt env M₀ (.var (.outIndex 1)) = some (m : ℤ) := rfl
          have ht8 : evalInt env M₀ t8 = some ((m * 4 : ℕ) : ℤ) := by
            dsimp only [t8]; rw [evalInt_mulLo64 ho1 (evalInt_const env M₀ 4), Option.some.injEq]; omega
          have ht9 : evalInt env M₀ t9 = some ((256 + m * 4 : ℕ) : ℤ) := by
            dsimp only [t9]; rw [evalInt_add64 (evalInt_const env M₀ 256) ht8, Option.some.injEq]; omega
          have ht10 : evalInt env M₀ t10 = some ((m / 64 : ℕ) : ℤ) := by
            dsimp only [t10]
            have hs : evalInt env M₀ (.app2 (.ibin .sub ⟨.u, .w64⟩) t9 (.const 256)) = some ((m * 4 : ℕ) : ℤ) := by
              rw [evalInt_sub64 ht9 (evalInt_const env M₀ 256), Option.some.injEq]; omega
            rw [evalInt_div_u64 hs (by omega) (by omega) (by decide), Option.some.injEq]; omega
          have ht11 : evalInt env M₀ t11 = some ((256 + (m % 64) * 4 : ℕ) : ℤ) := by
            dsimp only [t11]
            have hm1 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t10 (.const 256)) = some (((m / 64) * 256 : ℕ) : ℤ) := by
              rw [evalInt_mulLo64 ht10 (evalInt_const env M₀ 256), Option.some.injEq]; omega
            rw [evalInt_sub64 ht9 hm1, Option.some.injEq]; omega
          have ht12 : evalInt env M₀ t12 = some (tid : ℤ) := by
            dsimp only [t12]
            have hs2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t11 (.const 2)) = some ((64 + m % 64 : ℕ) : ℤ) := by
              rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr64_u (by decide) ht11, Option.some.injEq]; omega
            have ha2 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t11 (.const 2)) (.const 7)) = some ((m % 8 : ℕ) : ℤ) := by
              rw [evalInt_and64_u hs2 (evalInt_const env M₀ 7) (by omega) (by omega) (by decide) (by decide)]
              simp only [Int.toNat_natCast, show (7 : ℤ).toNat = 2 ^ 3 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]
              omega
            have hl2 : evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t11 (.const 2)) (.const 7)) (.const 2)) = some (((m % 8) * 4 : ℕ) : ℤ) := by
              change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (2 : ℕ))) = _
              rw [evalInt_shl64 (by decide) ha2, Option.some.injEq]; omega
            have ho_a : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t11 (.const 2)) (.const 7)) (.const 2))) = some (((m % 8) * 4 : ℕ) : ℤ) := by
              rw [evalInt_or64_u (evalInt_const env M₀ 0) hl2 (by decide) (by decide) (by omega) (by omega), Option.some.injEq]
              simp [Int.toNat_natCast, show (0 : ℤ).toNat = 0 from rfl]; omega
            have hs6 : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t11 (.const 6)) = some ((4 + (m % 64) / 16 : ℕ) : ℤ) := by
              rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shr64_u (by decide) ht11, Option.some.injEq]; omega
            have ha6 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t11 (.const 6)) (.const 3)) = some (((m % 64) / 16 : ℕ) : ℤ) := by
              rw [evalInt_and64_u hs6 (evalInt_const env M₀ 3) (by omega) (by omega) (by decide) (by decide)]
              simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 2 ^ 2 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]
              omega
            have hl6 : evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t11 (.const 6)) (.const 3)) (.const 5)) = some ((((m % 64) / 16) * 32 : ℕ) : ℤ) := by
              change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (5 : ℕ))) = _
              rw [evalInt_shl64 (by decide) ha6, Option.some.injEq]; omega
            have ho_b : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t11 (.const 2)) (.const 7)) (.const 2))) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t11 (.const 6)) (.const 3)) (.const 5))) = some ((((m % 64) / 16) * 32 + (m % 8) * 4 : ℕ) : ℤ) := by
              rw [evalInt_or64_u ho_a hl6 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
              simp only [Int.toNat_natCast]
              have hdisj := nat_or_disjoint ((m % 8) * 4) ((m % 64) / 16) 5 (by omega)
              exact_mod_cast hdisj
            have ho_c : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t11 (.const 2)) (.const 7)) (.const 2))) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t11 (.const 6)) (.const 3)) (.const 5))) (.const 128)) = some (tid : ℤ) := by
              rw [evalInt_or64_u ho_b (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
              simp only [Int.toNat_natCast, show (128 : ℤ).toNat = 1 * 2 ^ 7 by rfl]
              have hdisj := nat_or_disjoint (((m % 64) / 16) * 32 + (m % 8) * 4) 1 7 (by omega)
              rw [hdisj]; dsimp [tid]; omega
            rw [evalInt_or64_u ho_c (evalInt_const env M₀ 0) (by omega) (by dsimp [tid]; omega) (by decide) (by decide)]
            simp
          have hy : (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidX) = false := rfl
          have hz : (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidX) = false := rfl
          simp [List.lookup, ht10, ht12, cid, hy, hz, Int.toNat_natCast]
          omega
        · dsimp only [w0]; trivial
        · dsimp only [w0]; trivial
        · -- guard holds for Write 0
          dsimp only [w0]
          obtain ⟨_, ht1, ht6, _, _, hm⟩ := eval_sqrsum_common (cuts := cuts) F hgrid
          obtain ⟨ht5, _, _, _⟩ := hm (by omega)
          have hm_eq : cid.x * 64 + (tid / 32 - 4) * 16 + tid % 32 / 4 = m := by dsimp [cid]; omega
          rw [hm_eq] at ht5
          set env := cutIterBoxEnv cuts L cid tid none 0 none 0
          have hp0_e : evalInt env M₀ (.var (.param 0 .w32)) = some (sz.M : ℤ) := by
            simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
              cutThreadEnv, withCutVal, threadEnv, F.hload_0]
          have hge : evalInt env M₀ (.app2 (.setp .ge ⟨.u, .w32⟩) t5 (.var (.param 0 .w32))) = some 0 := by
            rw [evalInt_setp_u ht5 hp0_e]; simp [Cmp.eval, show ¬ ((sz.M : ℤ) ≤ m) by omega]
          have ht1_0 : evalInt env M₀ t1 = some 0 := by rw [ht1]; simp [htid_m4]
          have hor : evalInt env M₀ (.app2 (.pbin .or) t1 (.app2 (.setp .ge ⟨.u, .w32⟩) t5 (.var (.param 0 .w32)))) = some 0 := by
            rw [evalInt_pbin_or ht1_0 hge]; rfl
          have hnot : evalInt env M₀ (.app1 .pnot (.app2 (.pbin .or) t1 (.app2 (.setp .ge ⟨.u, .w32⟩) t5 (.var (.param 0 .w32))))) = some 1 := by
            rw [evalInt_pnot hor]; norm_num
          have ht6_1 : evalInt env M₀ t6 = some 1 := by rw [ht6]; simp [show 4 ≤ tid / 32 by omega]
          exact (holdsIn_pbin_and_iff hnot ht6_1).mpr ⟨rfl, rfl⟩
        · dsimp only [w0]; rw [htoInts]; simp [runPos]
        · -- indicesAt = some idx.toInts
          obtain ⟨_, _, _, _, _, hm⟩ := eval_sqrsum_common (cuts := cuts) F hgrid
          obtain ⟨_, _, he0, _⟩ := hm (by omega)
          have hm_eq : cid.x * 64 + (tid / 32 - 4) * 16 + tid % 32 / 4 = m := by dsimp [cid]; omega
          rw [hm_eq] at he0
          dsimp only [w0]
          rw [htoInts]
          simp [ViewElem.indicesAt, evalInt_const, he0, runPos, bumpLast]
      · -- Covered by Write 1 (site 2726)
        let w1 : WriteEventSummary :=
          { site := 2726
            guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t1) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t13) (SymTerm.var (Var.param 0 (Width.w32)))))) (t6)
            addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 448 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t13) (SymTerm.const 4))
            bytes := 4, span := 1, elem := { view := 1, indices := [SymTerm.const 0, SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t7) (SymTerm.const 56)] },
            loop := none, atomic := false, writerCta := [(Var.sreg (SReg.ctaidX), t15)], writerThread := t17, writerInst := [],
            writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t16) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t17) (SymTerm.const 32)) (SymTerm.const 2))) (SymTerm.const 4)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t17) (SymTerm.const 5))) (SymTerm.const 64)))] }
        have hw1_mem : w1 ∈ summary.writes := by rw [summary_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        refine ⟨w1, hw1_mem, rfl, cid, tid, 0, 0, ?_, hgrid, ?_, ?_, ?_, ?_, ?_⟩
        · rw [htoInts]
          dsimp only [w1]
          unfold WriteEventSummary.boxWriterAt
          set env := withCutVal cuts (atIndices (launchEnv L) [0, (m : ℤ)])
          have ho1 : evalInt env M₀ (.var (.outIndex 1)) = some (m : ℤ) := rfl
          have ht8 : evalInt env M₀ t8 = some ((m * 4 : ℕ) : ℤ) := by
            dsimp only [t8]; rw [evalInt_mulLo64 ho1 (evalInt_const env M₀ 4), Option.some.injEq]; omega
          have ht14 : evalInt env M₀ t14 = some ((224 + m * 4 : ℕ) : ℤ) := by
            dsimp only [t14]; rw [evalInt_add64 (evalInt_const env M₀ 224) ht8, Option.some.injEq]; omega
          have ht15 : evalInt env M₀ t15 = some ((m / 64 : ℕ) : ℤ) := by
            dsimp only [t15]
            have hs : evalInt env M₀ (.app2 (.ibin .sub ⟨.u, .w64⟩) t14 (.const 256)) = some (((m - 8) * 4 : ℕ) : ℤ) := by
              rw [evalInt_sub64 ht14 (evalInt_const env M₀ 256), Option.some.injEq]; omega
            rw [evalInt_div_u64 hs (by omega) (by omega) (by decide), Option.some.injEq]; omega
          have ht16 : evalInt env M₀ t16 = some ((256 + (m % 64 - 8) * 4 : ℕ) : ℤ) := by
            dsimp only [t16]
            have hm1 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t15 (.const 256)) = some (((m / 64) * 256 : ℕ) : ℤ) := by
              rw [evalInt_mulLo64 ht15 (evalInt_const env M₀ 256), Option.some.injEq]; omega
            rw [evalInt_sub64 ht14 hm1, Option.some.injEq]; omega
          have ht17 : evalInt env M₀ t17 = some (tid : ℤ) := by
            dsimp only [t17]
            have hs2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t16 (.const 2)) = some ((64 + (m % 64 - 8) : ℕ) : ℤ) := by
              rw [show (2 : ℤ) = (2 : ℕ) from rfl, evalInt_shr64_u (by decide) ht16, Option.some.injEq]; omega
            have ha2 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t16 (.const 2)) (.const 7)) = some ((m % 8 : ℕ) : ℤ) := by
              rw [evalInt_and64_u hs2 (evalInt_const env M₀ 7) (by omega) (by omega) (by decide) (by decide)]
              simp only [Int.toNat_natCast, show (7 : ℤ).toNat = 2 ^ 3 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]
              omega
            have hl2 : evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t16 (.const 2)) (.const 7)) (.const 2)) = some (((m % 8) * 4 : ℕ) : ℤ) := by
              change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (2 : ℕ))) = _
              rw [evalInt_shl64 (by decide) ha2, Option.some.injEq]; omega
            have ho_a : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t16 (.const 2)) (.const 7)) (.const 2))) = some (((m % 8) * 4 : ℕ) : ℤ) := by
              rw [evalInt_or64_u (evalInt_const env M₀ 0) hl2 (by decide) (by decide) (by omega) (by omega), Option.some.injEq]
              simp [Int.toNat_natCast, show (0 : ℤ).toNat = 0 from rfl]; omega
            have hs6 : evalInt env M₀ (.app2 (.shr ⟨.u, .w64⟩) t16 (.const 6)) = some ((4 + (m % 64) / 16 : ℕ) : ℤ) := by
              rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shr64_u (by decide) ht16, Option.some.injEq]; omega
            have ha6 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t16 (.const 6)) (.const 3)) = some (((m % 64) / 16 : ℕ) : ℤ) := by
              rw [evalInt_and64_u hs6 (evalInt_const env M₀ 3) (by omega) (by omega) (by decide) (by decide)]
              simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 2 ^ 2 - 1 by rfl, nat_and_pow2_sub_one, Option.some.injEq]
              omega
            have hl6 : evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t16 (.const 6)) (.const 3)) (.const 5)) = some ((((m % 64) / 16) * 32 : ℕ) : ℤ) := by
              change evalInt env M₀ (.app2 (.shl ⟨.u, .w64⟩) _ (.const (5 : ℕ))) = _
              rw [evalInt_shl64 (by decide) ha6, Option.some.injEq]; omega
            have ho_b : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t16 (.const 2)) (.const 7)) (.const 2))) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t16 (.const 6)) (.const 3)) (.const 5))) = some ((((m % 64) / 16) * 32 + (m % 8) * 4 : ℕ) : ℤ) := by
              rw [evalInt_or64_u ho_a hl6 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
              simp only [Int.toNat_natCast]
              have hdisj := nat_or_disjoint ((m % 8) * 4) ((m % 64) / 16) 5 (by omega)
              exact_mod_cast hdisj
            have ho_c : evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t16 (.const 2)) (.const 7)) (.const 2))) (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) t16 (.const 6)) (.const 3)) (.const 5))) (.const 128)) = some (tid : ℤ) := by
              rw [evalInt_or64_u ho_b (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
              simp only [Int.toNat_natCast, show (128 : ℤ).toNat = 1 * 2 ^ 7 by rfl]
              have hdisj := nat_or_disjoint (((m % 64) / 16) * 32 + (m % 8) * 4) 1 7 (by omega)
              rw [hdisj]; dsimp [tid]; omega
            rw [evalInt_or64_u ho_c (evalInt_const env M₀ 0) (by omega) (by dsimp [tid]; omega) (by decide) (by decide)]
            simp
          have hy : (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidX) = false := rfl
          have hz : (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidX) = false := rfl
          simp [List.lookup, ht15, ht17, cid, hy, hz, Int.toNat_natCast]
          omega
        · dsimp only [w1]; trivial
        · dsimp only [w1]; trivial
        · -- guard holds for Write 1
          dsimp only [w1]
          obtain ⟨_, ht1, ht6, _, _, hm⟩ := eval_sqrsum_common (cuts := cuts) F hgrid
          obtain ⟨_, ht13, _, _⟩ := hm (by omega)
          have hm_eq : cid.x * 64 + (tid / 32 - 4) * 16 + tid % 32 / 4 + 8 = m := by dsimp [cid]; omega
          rw [hm_eq] at ht13
          set env := cutIterBoxEnv cuts L cid tid none 0 none 0
          have hp0_e : evalInt env M₀ (.var (.param 0 .w32)) = some (sz.M : ℤ) := by
            simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
              cutThreadEnv, withCutVal, threadEnv, F.hload_0]
          have hge : evalInt env M₀ (.app2 (.setp .ge ⟨.u, .w32⟩) t13 (.var (.param 0 .w32))) = some 0 := by
            rw [evalInt_setp_u ht13 hp0_e]; simp [Cmp.eval, show ¬ ((sz.M : ℤ) ≤ m) by omega]
          have ht1_0 : evalInt env M₀ t1 = some 0 := by rw [ht1]; simp [htid_m4]
          have hor : evalInt env M₀ (.app2 (.pbin .or) t1 (.app2 (.setp .ge ⟨.u, .w32⟩) t13 (.var (.param 0 .w32)))) = some 0 := by
            rw [evalInt_pbin_or ht1_0 hge]; rfl
          have hnot : evalInt env M₀ (.app1 .pnot (.app2 (.pbin .or) t1 (.app2 (.setp .ge ⟨.u, .w32⟩) t13 (.var (.param 0 .w32))))) = some 1 := by
            rw [evalInt_pnot hor]; norm_num
          have ht6_1 : evalInt env M₀ t6 = some 1 := by rw [ht6]; simp [show 4 ≤ tid / 32 by omega]
          exact (holdsIn_pbin_and_iff hnot ht6_1).mpr ⟨rfl, rfl⟩
        · dsimp only [w1]; rw [htoInts]; simp [runPos]
        · -- indicesAt = some idx.toInts
          obtain ⟨_, _, _, _, _, hm⟩ := eval_sqrsum_common (cuts := cuts) F hgrid
          obtain ⟨_, _, _, he1⟩ := hm (by omega)
          have hm_eq : cid.x * 64 + (tid / 32 - 4) * 16 + tid % 32 / 4 + 8 = m := by dsimp [cid]; omega
          rw [hm_eq] at he1
          dsimp only [w1]
          rw [htoInts]
          simp [ViewElem.indicesAt, evalInt_const, he1, runPos, bumpLast]
    | succ _ => cases hview

/-! ## 5. TMA Input Read Events (`read_events_land`: 4 A-reads + 8 B-reads) -/

private theorem eval_read_k_base {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter : Nat}
    (hiter : iter < 16) (hiter_e : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ)) :
    evalInt env M₀ t27 = some ((iter * 256 + 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t28 = some ((iter * 256 : ℕ) : ℤ) ∧
    evalInt env M₀ t44 = some ((iter * 256 + 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t53 = some ((iter * 256 + 192 : ℕ) : ℤ) ∧
    evalInt env M₀ t36 = some ((iter * 256 : ℕ) : ℤ) ∧
    evalInt env M₀ t46 = some ((iter * 256 + 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t50 = some ((iter * 256 + 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t55 = some ((iter * 256 + 192 : ℕ) : ℤ) := by
  have hm27 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 256)) = some ((iter * 256 : ℕ) : ℤ) := by
    rw [evalInt_mulLo32 hiter_e (evalInt_const env M₀ 256), Option.some.injEq]; omega
  have ht27 : evalInt env M₀ t27 = some ((iter * 256 + 128 : ℕ) : ℤ) := by
    dsimp only [t27]; rw [evalInt_add32 (evalInt_const env M₀ 128) hm27, Option.some.injEq]; omega
  have ht28 : evalInt env M₀ t28 = some ((iter * 256 : ℕ) : ℤ) := by
    dsimp only [t28]; rw [evalInt_add32 ht27 (evalInt_const env M₀ 4294967168), Option.some.injEq]; omega
  have ht44 : evalInt env M₀ t44 = some ((iter * 256 + 64 : ℕ) : ℤ) := by
    dsimp only [t44]; rw [evalInt_add32 ht27 (evalInt_const env M₀ 4294967232), Option.some.injEq]; omega
  have ht53 : evalInt env M₀ t53 = some ((iter * 256 + 192 : ℕ) : ℤ) := by
    dsimp only [t53]; rw [evalInt_add32 ht27 (evalInt_const env M₀ 64), Option.some.injEq]; omega
  have ht36 : evalInt env M₀ t36 = some ((iter * 256 : ℕ) : ℤ) := by
    dsimp only [t36]
    have hc := evalInt_cvt_s32_s64_of_lt hiter_e (by omega) (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 256), Option.some.injEq]; omega
  have ht46 : evalInt env M₀ t46 = some ((iter * 256 + 64 : ℕ) : ℤ) := by
    dsimp only [t46]; rw [evalInt_add64 (evalInt_const env M₀ 64) ht36, Option.some.injEq]; omega
  have ht50 : evalInt env M₀ t50 = some ((iter * 256 + 128 : ℕ) : ℤ) := by
    dsimp only [t50]; rw [evalInt_add64 (evalInt_const env M₀ 128) ht36, Option.some.injEq]; omega
  have ht55 : evalInt env M₀ t55 = some ((iter * 256 + 192 : ℕ) : ℤ) := by
    dsimp only [t55]; rw [evalInt_add64 (evalInt_const env M₀ 192) ht36, Option.some.injEq]; omega
  exact ⟨ht27, ht28, ht44, ht53, ht36, ht46, ht50, ht55⟩

private theorem read_a_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter box : Nat}
    (hg : InGrid L summary.ntid cid t) (hiter : iter < 16) (hbox : box < 4096)
    {kTerm kIdxTerm : SymTerm} {kOff : ℕ} (hkOff : kOff + 64 ≤ 256)
    (hk_eval : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 4096) box) M₀ kTerm = some ((iter * 256 + kOff + box % 64 : ℕ) : ℤ))
    (hki_eval : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 4096) box) M₀ kIdxTerm = some ((iter * 256 + kOff + box % 64 : ℕ) : ℤ))
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 4096) box) M₀
      (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) kTerm (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) kTerm (.var (.tmapDim 64 0)))) t33))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 4096) box
    let addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64))
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) kTerm) (SymTerm.const 2))) t34
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[0]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 0, indices := [t35, kIdxTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 1 ∧
        ∀ j : ℕ, j < 1 → ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 1 * w_t.bytes = 2 ∧
              start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 2 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - j * w_t.bytes) % 2 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  intro env addr
  have hcx_lt : cid.x < (sz.M + 63) / 64 := F.hgx ▸ hg.1
  have hMpos : sz.M > 0 := by omega
  have hM_lt := F.hM_lt
  obtain ⟨ma, hma, _, hma_dims, _, hbase, hM_le, sa, hsa, _, hsa_lt⟩ := F.hma hMpos
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some cid.x := rfl
  have hbox_e : evalInt env M₀ (.var .boxElem) = some box := rfl
  have ht4 : evalInt env M₀ t4 = some ((cid.x * 64 : ℕ) : ℤ) := by
    dsimp only [t4]; rw [show (6 : ℤ) = (6 : ℕ) from rfl, evalInt_shl32 (by decide) hcx_e]; congr 1; omega
  have ht31 : evalInt env M₀ t31 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t31]
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 64)) = some ((box / 64 : ℕ) : ℤ) := by
      rw [evalInt_div_u32 hbox_e (by omega) (by omega) (by decide)]; norm_cast
    rw [evalInt_rem_u32 hd (by omega) (by decide) (by decide)]; congr 1; omega
  have ht32 : evalInt env M₀ t32 = some ((cid.x * 64 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t32]; rw [evalInt_add32 ht4 ht31]; congr 1; omega
  have hdim0 : evalInt env M₀ (.var (.tmapDim 64 0)) = some 4096 := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hma, hma_dims]
  have hdim1 : evalInt env M₀ (.var (.tmapDim 64 1)) = some (sz.M : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hma, hma_dims]
  have he_kge := evalInt_setp_s (c := .ge) (w := .w32) hk_eval (evalInt_const env M₀ 0)
  have he_klt := evalInt_setp_u (c := .lt) (w := .w32) hk_eval hdim0
  have he_k := evalInt_pbin_and he_kge he_klt
  have he_mge := evalInt_setp_s (c := .ge) (w := .w32) ht32 (evalInt_const env M₀ 0)
  have he_mlt := evalInt_setp_u (c := .lt) (w := .w32) ht32 hdim1
  have he_m := evalInt_pbin_and he_mge he_mlt
  have hgd1 := (holdsIn_pbin_and_iff he_k he_m).mp hgd
  have hgd_m := (holdsIn_pbin_and_iff he_mge he_mlt).mp ((holdsIn_iff_evalInt he_m).mpr hgd1.2)
  have hm_lt : cid.x * 64 + box / 64 < sz.M := by
    have h := hgd_m.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
  have ht35 : evalInt env M₀ t35 = some ((cid.x * 64 + box / 64 : ℕ) : ℤ) := by
    dsimp only [t35]
    have hcx64 := evalInt_cvt_s32_s64_of_lt hcx_e (by omega) (by omega)
    have hcm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)) = some ((cid.x * 64 : ℕ) : ℤ) := by
      rw [evalInt_mulLo64 hcx64 (evalInt_const _ _ _)]; congr 1; omega
    have hc31 := evalInt_cvt_s32_s64_of_lt ht31 (by omega) (by omega)
    rw [evalInt_add64 hcm hc31]; congr 1; omega
  dsimp only [MemSpec.of, memSpec, sm100_tf32_hc_prenorm_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [((cid.x * 64 + box / 64 : ℕ) : ℤ), ((iter * 256 + kOff + box % 64 : ℕ) : ℤ)], ?_, ?_⟩
  · dsimp only [env] at ht35 ⊢; simp [ViewElem.indicesAt, ht35, hki_eval]
  have hbase_e : evalInt env M₀ (.var (.tmapBase 64)) = some (ma.base : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hma]
  have hstr_e : evalInt env M₀ (.var (.tmapStride 64 1)) = some (sa : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hma, hsa]
  have haddr : evalInt env M₀ addr = some (((ma.base : ℤ) + (((cid.x * 64 + box / 64 : ℕ) : ℤ) * (sa / 2 : ℕ) + (iter * 256 + kOff + box % 64 : ℕ)) * 2) % 2 ^ 64) := by
    dsimp only [addr, t34]
    have hkc := evalInt_cvt_s32_s64_of_lt hk_eval (by omega) (by omega)
    have hkm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) kTerm) (.const 2)) = some (((iter * 256 + kOff + box % 64 : ℕ) : ℤ) * 2) := by
      rw [evalInt_mulLo64 hkc (evalInt_const _ _ _)]; congr 1; omega
    have hb1 := evalInt_add64 (bas := .u) hbase_e hkm
    have hmc := evalInt_cvt_s32_s64_of_lt ht32 (by omega) (by omega)
    have hsd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 64 1)) (.const 2)) = some ((sa / 2 : ℕ) : ℤ) := by
      rw [evalInt_div_u64 hstr_e (by omega) (by omega) (by decide)]; norm_cast
    have hsm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 64 1)) (.const 2)) (.const 2)) = some (((sa / 2 : ℕ) : ℤ) * 2) := by
      rw [evalInt_mulLo64 hsd (evalInt_const _ _ _)]; congr 1; omega
    have hms := evalInt_mulLo64 (bas := .u) hmc hsm
    rw [evalInt_add64 hb1 hms]
    congr 1
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring
  refine ⟨_, haddr, by decide, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
  have hK := F.hK
  refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨em, ek, ⟨⟩⟩
  change [((em : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨hem, hek⟩ := he
  refine ⟨_, .float .bf16, .w16, ?_, rfl, rfl, rfl, Or.inl trivial⟩
  dsimp only [memSpec, MemSpec.of]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm31sm100_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf_param_1" 0 (.stride 0 2) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at,
    hstr_b, Option.isSome_some, hma, hsa, hem, hek]

private theorem read_b_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter box : Nat}
    (hiter : iter < 16) (hbox : box < 1024)
    {kTerm kIdxTerm : SymTerm} {kOff : ℕ} (hkOff : kOff + 32 ≤ 256)
    (hk_eval : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box) M₀ kTerm = some ((iter * 256 + kOff + box % 32 : ℕ) : ℤ))
    (hki_eval : evalInt (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box) M₀ kIdxTerm = some ((iter * 256 + kOff + box % 32 : ℕ) : ℤ))
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box) M₀
      (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) kTerm (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) kTerm (.var (.tmapDim 192 0)))) t40))
    {layout : Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box
    let addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192))
        (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) kTerm) (SymTerm.const 4))) t42
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[1]? = some view ∧
      ∃ f_layout : view.shape.Tensor Layout.Expr, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 1, indices := [t41, kIdxTerm] } : ViewElem).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ addr = some start ∧ 0 < 1 ∧
        ∀ j : ℕ, j < 1 → ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧ 1 * w_t.bytes = 4 ∧
              start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  intro env addr
  obtain ⟨mb, hmb, _, hmb_dims, _, hbase, sb, hsb, _, hsb_lt⟩ := F.hmb
  have hbox_e : evalInt env M₀ (.var .boxElem) = some box := rfl
  have ht19 : evalInt env M₀ t19 = some ((box / 32 : ℕ) : ℤ) := by
    dsimp only [t19]; rw [evalInt_div_u32 hbox_e (by omega) (by omega) (by decide)]; norm_cast
  have ht39 : evalInt env M₀ t39 = some ((box / 32 : ℕ) : ℤ) := by
    dsimp only [t39]; rw [evalInt_rem_u32 ht19 (by omega) (by decide) (by decide)]; congr 1; omega
  have ht41 : evalInt env M₀ t41 = some ((box / 32 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64_of_lt ht39 (by omega) (by omega)
  have hdim0 : evalInt env M₀ (.var (.tmapDim 192 0)) = some 4096 := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hmb, hmb_dims]
  have hdim1 : evalInt env M₀ (.var (.tmapDim 192 1)) = some 24 := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hmb, hmb_dims]
  have he_kge := evalInt_setp_s (c := .ge) (w := .w32) hk_eval (evalInt_const env M₀ 0)
  have he_klt := evalInt_setp_u (c := .lt) (w := .w32) hk_eval hdim0
  have he_k := evalInt_pbin_and he_kge he_klt
  have he_nge := evalInt_setp_s (c := .ge) (w := .w32) ht39 (evalInt_const env M₀ 0)
  have he_nlt := evalInt_setp_u (c := .lt) (w := .w32) ht39 hdim1
  have he_n := evalInt_pbin_and he_nge he_nlt
  have hgd1 := (holdsIn_pbin_and_iff he_k he_n).mp hgd
  have hgd_n := (holdsIn_pbin_and_iff he_nge he_nlt).mp ((holdsIn_iff_evalInt he_n).mpr hgd1.2)
  have hn_lt : box / 32 < 24 := by
    have h := hgd_n.2; simp only [Cmp.eval, decide_eq_true_eq] at h; split_ifs at h <;> omega
  dsimp only [MemSpec.of, memSpec, sm100_tf32_hc_prenorm_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, [((box / 32 : ℕ) : ℤ), ((iter * 256 + kOff + box % 32 : ℕ) : ℤ)], ?_, ?_⟩
  · dsimp only [env] at ht41 ⊢; simp [ViewElem.indicesAt, ht41, hki_eval]
  have hbase_e : evalInt env M₀ (.var (.tmapBase 192)) = some (mb.base : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hmb]
  have hstr_e : evalInt env M₀ (.var (.tmapStride 192 1)) = some (sb : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutIterBoxEnv, boxEnvAt, cutIterEnv, LoopSummary.envAt,
      cutThreadEnv, withCutVal, threadEnv, hmb, hsb]
  have haddr : evalInt env M₀ addr = some (((mb.base : ℤ) + (((box / 32 : ℕ) : ℤ) * (sb / 4 : ℕ) + (iter * 256 + kOff + box % 32 : ℕ)) * 4) % 2 ^ 64) := by
    dsimp only [addr, t42]
    have hkc := evalInt_cvt_s32_s64_of_lt hk_eval (by omega) (by omega)
    have hkm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) kTerm) (.const 4)) = some (((iter * 256 + kOff + box % 32 : ℕ) : ℤ) * 4) := by
      rw [evalInt_mulLo64 hkc (evalInt_const _ _ _)]; congr 1; omega
    have hb1 := evalInt_add64 (bas := .u) hbase_e hkm
    have hsd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 192 1)) (.const 4)) = some ((sb / 4 : ℕ) : ℤ) := by
      rw [evalInt_div_u64 hstr_e (by omega) (by omega) (by decide)]; norm_cast
    have hsm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 192 1)) (.const 4)) (.const 4)) = some (((sb / 4 : ℕ) : ℤ) * 4) := by
      rw [evalInt_mulLo64 hsd (evalInt_const _ _ _)]; congr 1; omega
    have hns := evalInt_mulLo64 (bas := .u) ht41 hsm
    rw [evalInt_add64 hb1 hns]
    congr 1
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring
  refine ⟨_, haddr, by decide, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero]
  have hN := F.hN; have hK := F.hK
  refine ⟨Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨en, ek, ⟨⟩⟩
  change [((en : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
  obtain ⟨hen, hek⟩ := he
  refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
  dsimp only [memSpec, MemSpec.of]
  have hstr_b : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm31sm100_tf32_hc_prenorm_gemm_implILj24ELj4096ELj64ELj32ELj64ELj1ELj128ELj12ELj128ELj128EEEvj14CUtensorMap_stS1_S1_Pf_param_2" 0 (.stride 0 4) (.int .w64 true)) := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at,
    hstr_b, Option.isSome_some, hmb, hsb, hen, hek]

theorem read_events_land : summary.BoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre hcuts r hr
  have F := extract_pre_facts hL hT hSp hpre
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Read 0 (A, kOff = 0)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 4096) box
    obtain ⟨_, ht28, _, _, ht36, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht29 : evalInt env M₀ t29 = some ((box % 64 : ℕ) : ℤ) := by
      dsimp only [t29]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht30 : evalInt env M₀ t30 = some ((iter * 256 + 0 + box % 64 : ℕ) : ℤ) := by
      dsimp only [t30]; rw [evalInt_add32 ht28 ht29, Option.some.injEq]; omega
    have ht37 : evalInt env M₀ t37 = some ((box % 64 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht29 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t36 t37) = some ((iter * 256 + 0 + box % 64 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht36 ht37, Option.some.injEq]; omega
    exact read_a_lands (s := s) (i := i) F hg hiter hbox (kOff := 0) (by decide) ht30 hki hgd hlay
  · -- Read 1 (B, kOff = 0)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box
    obtain ⟨_, ht28, _, _, ht36, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht18 : evalInt env M₀ t18 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t18]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht38 : evalInt env M₀ t38 = some ((iter * 256 + 0 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t38]; rw [evalInt_add32 ht28 ht18, Option.some.injEq]; omega
    have ht21 : evalInt env M₀ t21 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht18 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t36 t21) = some ((iter * 256 + 0 + box % 32 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht36 ht21, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 0) (by decide) ht38 hki hgd hlay
  · -- Read 2 (B, kOff = 32)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box
    obtain ⟨ht27, _, _, _, ht36, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht18 : evalInt env M₀ t18 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t18]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht43 : evalInt env M₀ t43 = some ((iter * 256 + 32 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t43]
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t27 (.const 4294967200)) = some ((iter * 256 + 32 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht27 (evalInt_const env M₀ 4294967200), Option.some.injEq]; omega
      rw [evalInt_add32 h1 ht18, Option.some.injEq]; omega
    have ht21 : evalInt env M₀ t21 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht18 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 32) t36) t21) = some ((iter * 256 + 32 + box % 32 : ℕ) : ℤ) := by
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 32) t36) = some ((iter * 256 + 32 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const env M₀ 32) ht36, Option.some.injEq]; omega
      rw [evalInt_add64 h1 ht21, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 32) (by decide) ht43 hki hgd hlay
  · -- Read 3 (A, kOff = 64)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 4096) box
    obtain ⟨_, _, ht44, _, _, ht46, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht29 : evalInt env M₀ t29 = some ((box % 64 : ℕ) : ℤ) := by
      dsimp only [t29]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht45 : evalInt env M₀ t45 = some ((iter * 256 + 64 + box % 64 : ℕ) : ℤ) := by
      dsimp only [t45]; rw [evalInt_add32 ht44 ht29, Option.some.injEq]; omega
    have ht37 : evalInt env M₀ t37 = some ((box % 64 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht29 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t46 t37) = some ((iter * 256 + 64 + box % 64 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht46 ht37, Option.some.injEq]; omega
    exact read_a_lands (s := s) (i := i) F hg hiter hbox (kOff := 64) (by decide) ht45 hki hgd hlay
  · -- Read 4 (B, kOff = 64)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box
    obtain ⟨_, _, ht44, _, _, ht46, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht18 : evalInt env M₀ t18 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t18]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht47 : evalInt env M₀ t47 = some ((iter * 256 + 64 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t47]; rw [evalInt_add32 ht44 ht18, Option.some.injEq]; omega
    have ht21 : evalInt env M₀ t21 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht18 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t46 t21) = some ((iter * 256 + 64 + box % 32 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht46 ht21, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 64) (by decide) ht47 hki hgd hlay
  · -- Read 5 (B, kOff = 96)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box
    obtain ⟨ht27, _, _, _, ht36, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht18 : evalInt env M₀ t18 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t18]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht48 : evalInt env M₀ t48 = some ((iter * 256 + 96 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t48]
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t27 (.const 4294967264)) = some ((iter * 256 + 96 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht27 (evalInt_const env M₀ 4294967264), Option.some.injEq]; omega
      rw [evalInt_add32 h1 ht18, Option.some.injEq]; omega
    have ht21 : evalInt env M₀ t21 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht18 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 96) t36) t21) = some ((iter * 256 + 96 + box % 32 : ℕ) : ℤ) := by
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 96) t36) = some ((iter * 256 + 96 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const env M₀ 96) ht36, Option.some.injEq]; omega
      rw [evalInt_add64 h1 ht21, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 96) (by decide) ht48 hki hgd hlay
  · -- Read 6 (A, kOff = 128)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 4096) box
    obtain ⟨ht27, _, _, _, _, _, ht50, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht29 : evalInt env M₀ t29 = some ((box % 64 : ℕ) : ℤ) := by
      dsimp only [t29]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht49 : evalInt env M₀ t49 = some ((iter * 256 + 128 + box % 64 : ℕ) : ℤ) := by
      dsimp only [t49]; rw [evalInt_add32 ht27 ht29, Option.some.injEq]; omega
    have ht37 : evalInt env M₀ t37 = some ((box % 64 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht29 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t50 t37) = some ((iter * 256 + 128 + box % 64 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht50 ht37, Option.some.injEq]; omega
    exact read_a_lands (s := s) (i := i) F hg hiter hbox (kOff := 128) (by decide) ht49 hki hgd hlay
  · -- Read 7 (B, kOff = 128)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box
    obtain ⟨ht27, _, _, _, _, _, ht50, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht18 : evalInt env M₀ t18 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t18]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht51 : evalInt env M₀ t51 = some ((iter * 256 + 128 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t51]; rw [evalInt_add32 ht27 ht18, Option.some.injEq]; omega
    have ht21 : evalInt env M₀ t21 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht18 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t50 t21) = some ((iter * 256 + 128 + box % 32 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht50 ht21, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 128) (by decide) ht51 hki hgd hlay
  · -- Read 8 (B, kOff = 160)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box
    obtain ⟨ht27, _, _, _, ht36, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht18 : evalInt env M₀ t18 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t18]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht52 : evalInt env M₀ t52 = some ((iter * 256 + 160 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t52]
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t27 (.const 32)) = some ((iter * 256 + 160 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht27 (evalInt_const env M₀ 32), Option.some.injEq]; omega
      rw [evalInt_add32 h1 ht18, Option.some.injEq]; omega
    have ht21 : evalInt env M₀ t21 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht18 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 160) t36) t21) = some ((iter * 256 + 160 + box % 32 : ℕ) : ℤ) := by
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 160) t36) = some ((iter * 256 + 160 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const env M₀ 160) ht36, Option.some.injEq]; omega
      rw [evalInt_add64 h1 ht21, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 160) (by decide) ht52 hki hgd hlay
  · -- Read 9 (A, kOff = 192)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 4096) box
    obtain ⟨_, _, _, ht53, _, _, _, ht55⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht29 : evalInt env M₀ t29 = some ((box % 64 : ℕ) : ℤ) := by
      dsimp only [t29]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht54 : evalInt env M₀ t54 = some ((iter * 256 + 192 + box % 64 : ℕ) : ℤ) := by
      dsimp only [t54]; rw [evalInt_add32 ht53 ht29, Option.some.injEq]; omega
    have ht37 : evalInt env M₀ t37 = some ((box % 64 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht29 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t55 t37) = some ((iter * 256 + 192 + box % 64 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht55 ht37, Option.some.injEq]; omega
    exact read_a_lands (s := s) (i := i) F hg hiter hbox (kOff := 192) (by decide) ht54 hki hgd hlay
  · -- Read 10 (B, kOff = 192)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box
    obtain ⟨_, _, _, ht53, _, _, _, ht55⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht18 : evalInt env M₀ t18 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t18]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht56 : evalInt env M₀ t56 = some ((iter * 256 + 192 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t56]; rw [evalInt_add32 ht53 ht18, Option.some.injEq]; omega
    have ht21 : evalInt env M₀ t21 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht18 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t55 t21) = some ((iter * 256 + 192 + box % 32 : ℕ) : ℤ) := by
      rw [evalInt_add64 ht55 ht21, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 192) (by decide) ht56 hki hgd hlay
  · -- Read 11 (B, kOff = 224)
    intro cid t hg; refine ⟨fun _ => rfl, fun iter hit box hbox hgd layout hlay => ?_⟩
    obtain ⟨n, hn, hiter_n⟩ := hit; injection hn with hn; subst hn
    have hiter : iter < 16 := by omega
    dsimp only [InBox] at hbox
    set env := cutIterBoxEnv cuts L cid t (some { depth := 0, trips := SymTerm.const 16, tripsHold := SymTerm.const 1, site := 169, entry := SymTerm.const 1 }) iter (some 1024) box
    obtain ⟨ht27, _, _, _, ht36, _, _, _⟩ := eval_read_k_base (env := env) (M₀ := M₀) hiter rfl
    have ht18 : evalInt env M₀ t18 = some ((box % 32 : ℕ) : ℤ) := by
      dsimp only [t18]; rw [evalInt_rem_u32 (rfl : evalInt env M₀ (.var .boxElem) = some box) (by omega) (by decide) (by decide)]; norm_cast
    have ht57 : evalInt env M₀ t57 = some ((iter * 256 + 224 + box % 32 : ℕ) : ℤ) := by
      dsimp only [t57]
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t27 (.const 96)) = some ((iter * 256 + 224 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht27 (evalInt_const env M₀ 96), Option.some.injEq]; omega
      rw [evalInt_add32 h1 ht18, Option.some.injEq]; omega
    have ht21 : evalInt env M₀ t21 = some ((box % 32 : ℕ) : ℤ) := evalInt_cvt_s32_s64_of_lt ht18 (by omega) (by omega)
    have hki : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 224) t36) t21) = some ((iter * 256 + 224 + box % 32 : ℕ) : ℤ) := by
      have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 224) t36) = some ((iter * 256 + 224 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const env M₀ 224) ht36, Option.some.injEq]; omega
      rw [evalInt_add64 h1 ht21, Option.some.injEq]; omega
    exact read_b_lands (s := s) (i := i) F hiter hbox (kOff := 224) (by decide) ht57 hki hgd hlay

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

end DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Structural
