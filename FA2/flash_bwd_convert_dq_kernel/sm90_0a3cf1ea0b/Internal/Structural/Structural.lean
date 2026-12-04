import FA2.flash_bwd_convert_dq_kernel.sm90_0a3cf1ea0b.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for `flash_bwd_convert_dq_kernel` (`0a3cf1ea0b`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN5flash27flash_bwd_convert_dq_kernelI23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EEEEvNS_16Flash_bwd_paramsEi
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
  (flash_bwd_convert_dq_kernel_spec dqAccumRow dqAccumCol)

namespace FA_2.flash_bwd_convert_dq_kernel.«0a3cf1ea0b».Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0)
private def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4))
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t1) (SymTerm.const 4)
private def t3 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t1)
private def t4 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t2)) (t3))
private def t5 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6)
private def t6 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (t4) (t5))
private def t7 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t7) (SymTerm.const 29))
private def t9 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.const 3))
private def t10 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t9)
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t4) (t5)
private def t12 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t10) (t11)))
private def t13 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t8) (SymTerm.const 536870904))) (SymTerm.const 3)
private def t14 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.var (Var.param 192 (Width.w32))))
private def t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (t14)
private def t16 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t5)
private def t17 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.const 4294967295) (t3)
private def t18 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 4294967295)
private def t19 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t17)
private def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 576 (Width.w64))) (t16)) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t13))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 552 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY))))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 576 (Width.w64))) (t19)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 600 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))))
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 480 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t20) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 576 (Width.w64))) (t9))) (SymTerm.const 1))
private def t22 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t23 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 64)
private def t25 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3))
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t24) (t25)
private def t27 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7))) (SymTerm.const 8)
private def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 2)) (SymTerm.const 2)
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 2)
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.const 128)
private def t32 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4))
private def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 4)) (SymTerm.const (-2)))
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.const 128)
private def t35 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 1)) (SymTerm.const 31)) (SymTerm.const 3)
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t35)) (SymTerm.const 0)
private def t37 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 256)
private def t38 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 2)) (SymTerm.const 0)
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 64)) (SymTerm.const 2)
private def t40 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t39) (SymTerm.const 0)
private def t41 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t36) (SymTerm.const 7))) (SymTerm.const 16))
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t28)
private def t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 8)
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t43) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t35)) (SymTerm.const 0)
private def t45 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 256)
private def t46 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t43) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t44) (SymTerm.const 7))) (SymTerm.const 16))
private def t47 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 64)) (SymTerm.var (Var.param 192 (Width.w32))))
private def t48 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (t47)
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t21) (SymTerm.const 128)
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t28)
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 128)
private def t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t51) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t35)) (SymTerm.const 0)
private def t53 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t52) (SymTerm.const 256)
private def t54 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t51) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t52) (SymTerm.const 7))) (SymTerm.const 16))
private def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 68) (t28)
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 136)
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t56) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t35)) (SymTerm.const 0)
private def t58 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t57) (SymTerm.const 256)
private def t59 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t56) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t57) (SymTerm.const 7))) (SymTerm.const 16))
private def t60 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 32)) (t11)))
private def t61 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t60) (t14)
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 480 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t20) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t9) (SymTerm.const 32)) (SymTerm.var (Var.param 576 (Width.w64))))) (SymTerm.const 1))
private def t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t24)) (t25)
private def t64 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t39) (SymTerm.const 1)
private def t65 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t60) (t47)
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t62) (SymTerm.const 128)
private def t67 : SymTerm := SymTerm.app1 (Fn1.pnot) (t0)
private def t342 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 648 (Width.w32))) (SymTerm.const 1)))
private def t343 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 504 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 640 (Width.w64))) (SymTerm.const 2)))
private def t344 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t0) (SymTerm.const 0) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 128))) (t16)
private def t345 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 96 (Width.w32)))
private def t346 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 204 (Width.w32)))
private def t347 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t344) (t345)) (t346)) (SymTerm.const 2)
private def t348 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 204 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t349 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t348) (SymTerm.const 4)
private def t350 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 204 (Width.w32))) (SymTerm.var (Var.param 96 (Width.w32)))
private def t351 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t7) (SymTerm.const 27))
private def t352 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t350) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t351) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t351) (SymTerm.const 4294967264)))
private def t353 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t352) (SymTerm.const 4)
private def t354 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.param 204 (Width.w32)))
private def t355 : SymTerm := SymTerm.app3 (Fn3.selp) (t18) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 196 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY)))) (t345)) (t346)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t354) (t19))
private def t356 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t355) (SymTerm.const 2)
private def t357 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t343) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t347) (t349)) (t353)) (t356))
private def t358 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 648 (Width.w32)))
private def t359 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t358) (SymTerm.const 1))
private def t360 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t359) (SymTerm.const 1)
private def t361 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t359))) (SymTerm.const 2147483647)
private def t362 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31))
private def t363 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t362) (SymTerm.const 32)
private def t364 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t363) (SymTerm.const 4)
private def t365 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5))
private def t366 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t365) (SymTerm.const 64)
private def t367 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t366) (SymTerm.const 32)
private def t368 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t367) (SymTerm.const 16)
private def t369 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t368) (SymTerm.const 8)
private def t370 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t364) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t367) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t369) (SymTerm.const 2)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t366) (SymTerm.const 32)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t365) (SymTerm.const 64))) (SymTerm.const 64))
private def t371 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t363) (SymTerm.const 4)) (SymTerm.const 2)
private def t372 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t368) (SymTerm.const 8)) (t371)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t369) (SymTerm.const 2)) (SymTerm.const 8))
private def t373 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t362) (SymTerm.const 32)
private def t374 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t373) (SymTerm.const 32)
private def t375 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t350) (SymTerm.const 3)
private def t376 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t375) (SymTerm.const 4)
private def t377 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t343) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t347) (t376)) (t349)) (t353)) (t356))
private def t378 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 8) (t365)
private def t379 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t378) (SymTerm.const 64)
private def t380 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t379) (SymTerm.const 32)
private def t381 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t380) (SymTerm.const 16)
private def t382 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t381) (SymTerm.const 8)
private def t383 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t364) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t380) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t382) (SymTerm.const 2)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t379) (SymTerm.const 32)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t378) (SymTerm.const 64))) (SymTerm.const 64))
private def t384 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t381) (SymTerm.const 8)) (t371)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t382) (SymTerm.const 2)) (SymTerm.const 8))
private def t385 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t350) (SymTerm.const 32)
private def t386 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t355) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t348))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t344) (t354))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t352))) (SymTerm.const 2)
private def t387 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t343) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t385) (t386)) (t376))
private def t388 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t365)
private def t389 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t388) (SymTerm.const 64)
private def t390 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t389) (SymTerm.const 32)
private def t391 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t390) (SymTerm.const 16)
private def t392 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t391) (SymTerm.const 8)
private def t393 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t364) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t390) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t392) (SymTerm.const 2)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t389) (SymTerm.const 32)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t388) (SymTerm.const 64))) (SymTerm.const 64))
private def t394 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t391) (SymTerm.const 8)) (t371)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t392) (SymTerm.const 2)) (SymTerm.const 8))
private def t395 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t387) (t385)
private def t396 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 24) (t365)
private def t397 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t396) (SymTerm.const 64)
private def t398 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t397) (SymTerm.const 32)
private def t399 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t398) (SymTerm.const 16)
private def t400 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t399) (SymTerm.const 8)
private def t401 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t364) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t398) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t400) (SymTerm.const 2)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t397) (SymTerm.const 32)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t396) (SymTerm.const 64))) (SymTerm.const 64))
private def t402 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t399) (SymTerm.const 8)) (t371)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t400) (SymTerm.const 2)) (SymTerm.const 8))
private def t403 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t395) (t385)
private def t404 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t365)
private def t405 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t404) (SymTerm.const 64)
private def t406 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t405) (SymTerm.const 32)
private def t407 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t406) (SymTerm.const 16)
private def t408 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t407) (SymTerm.const 8)
private def t409 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t364) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t406) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t408) (SymTerm.const 2)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t405) (SymTerm.const 32)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t404) (SymTerm.const 64))) (SymTerm.const 64))
private def t410 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t407) (SymTerm.const 8)) (t371)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t408) (SymTerm.const 2)) (SymTerm.const 8))
private def t411 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t403) (t385)
private def t412 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 40) (t365)
private def t413 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t412) (SymTerm.const 64)
private def t414 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t413) (SymTerm.const 32)
private def t415 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t414) (SymTerm.const 16)
private def t416 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t415) (SymTerm.const 8)
private def t417 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t364) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t414) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t416) (SymTerm.const 2)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t413) (SymTerm.const 32)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t412) (SymTerm.const 64))) (SymTerm.const 64))
private def t418 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t415) (SymTerm.const 8)) (t371)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t416) (SymTerm.const 2)) (SymTerm.const 8))
private def t419 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t411) (t385)
private def t420 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t365)
private def t421 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t420) (SymTerm.const 64)
private def t422 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t421) (SymTerm.const 32)
private def t423 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t422) (SymTerm.const 16)
private def t424 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t423) (SymTerm.const 8)
private def t425 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t364) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t422) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t424) (SymTerm.const 2)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t421) (SymTerm.const 32)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t420) (SymTerm.const 64))) (SymTerm.const 64))
private def t426 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t423) (SymTerm.const 8)) (t371)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t424) (SymTerm.const 2)) (SymTerm.const 8))
private def t427 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 56) (t365)
private def t428 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t427) (SymTerm.const 64)
private def t429 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t428) (SymTerm.const 32)
private def t430 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t429) (SymTerm.const 16)
private def t431 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t430) (SymTerm.const 8)
private def t432 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t364) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t429) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t431) (SymTerm.const 2)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t428) (SymTerm.const 32)) (SymTerm.const 32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t427) (SymTerm.const 64))) (SymTerm.const 64))
private def t433 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t430) (SymTerm.const 8)) (t371)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t431) (SymTerm.const 2)) (SymTerm.const 8))
private def t434 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 1) (t373)) (SymTerm.const 32)
private def t435 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t375) (t375)) (SymTerm.const 32)
private def t436 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t343) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t386) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t435) (SymTerm.const 4)))
private def t437 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t435) (t375)
private def t438 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t343) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t386) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t437) (SymTerm.const 4)))
private def t439 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t437) (t375)
private def t440 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t343) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t386) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t439) (SymTerm.const 4)))
private def t441 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t439) (t375)
private def t442 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t343) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t386) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t441) (SymTerm.const 4)))
private def t443 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t441) (t375)
private def t444 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t343) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t386) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t443) (SymTerm.const 4)))
private def t445 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t343) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t386) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t443) (t375)) (SymTerm.const 4)))
private def t446 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 2) (t373)) (SymTerm.const 32)
private def t447 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 3) (t373)) (SymTerm.const 32)
private def t448 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 196 (Width.w32)))
private def t449 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 64) (SymTerm.var (Var.sreg (SReg.ctaidX)))
private def t450 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (SymTerm.var (Var.sreg (SReg.ctaidY)))) (t448)) (t449)) (SymTerm.const 64)
private def t451 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 176 (Width.w32))))) (t448)
private def t452 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (t345)
private def t453 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t452) (t450)
private def t454 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t452) (t451)
private def t455 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (t346)
private def t456 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t455) (t454)
private def t457 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t452) (t346)
private def t458 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.tdiv) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 32)
private def t459 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w64) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 640 (Width.w64)))
private def t460 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (t358)

private theorem summary_eq : summary =
  { ntid := 256
    params := [(224, Width.w64), (180, Width.w32), (648, Width.w32), (504, Width.w64), (640, Width.w64), (96, Width.w32), (204, Width.w32), (196, Width.w32), (192, Width.w32), (480, Width.w64), (576, Width.w64), (552, Width.w64), (600, Width.w64), (176, Width.w32)]
    writes := [
  { site := 368
    guard := t15
    addr := t21
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t22, t26, t27, t28] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t29), (Var.sreg (SReg.ctaidX), t31), (Var.sreg (SReg.ctaidY), t32)]
    writerThread := t36
    writerInst := []
    writerDomain := [t37, t38, t40, t41] },
  { site := 368
    guard := t15
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t21) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t22, t26, t27, t42] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t29), (Var.sreg (SReg.ctaidX), t31), (Var.sreg (SReg.ctaidY), t32)]
    writerThread := t44
    writerInst := []
    writerDomain := [t45, t38, t40, t46] },
  { site := 371
    guard := t48
    addr := t49
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t22, t26, t27, t50] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t29), (Var.sreg (SReg.ctaidX), t31), (Var.sreg (SReg.ctaidY), t32)]
    writerThread := t52
    writerInst := []
    writerDomain := [t53, t38, t40, t54] },
  { site := 371
    guard := t48
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t49) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t22, t26, t27, t55] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t29), (Var.sreg (SReg.ctaidX), t31), (Var.sreg (SReg.ctaidY), t32)]
    writerThread := t57
    writerInst := []
    writerDomain := [t58, t38, t40, t59] },
  { site := 382
    guard := t61
    addr := t62
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t22, t63, t27, t28] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t29), (Var.sreg (SReg.ctaidX), t31), (Var.sreg (SReg.ctaidY), t32)]
    writerThread := t36
    writerInst := []
    writerDomain := [t37, t38, t64, t41] },
  { site := 382
    guard := t61
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t62) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t22, t63, t27, t42] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t29), (Var.sreg (SReg.ctaidX), t31), (Var.sreg (SReg.ctaidY), t32)]
    writerThread := t44
    writerInst := []
    writerDomain := [t45, t38, t64, t46] },
  { site := 385
    guard := t65
    addr := t66
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t22, t63, t27, t50] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t29), (Var.sreg (SReg.ctaidX), t31), (Var.sreg (SReg.ctaidY), t32)]
    writerThread := t52
    writerInst := []
    writerDomain := [t53, t38, t64, t54] },
  { site := 385
    guard := t65
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t66) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t22, t63, t27, t55] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t29), (Var.sreg (SReg.ctaidX), t31), (Var.sreg (SReg.ctaidY), t32)]
    writerThread := t57
    writerInst := []
    writerDomain := [t58, t38, t64, t59] }
  ]
    reads := [
  { site := 11
    guard := t67
    addr := t1
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 13
    guard := t67
    addr := t2
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 162
    guard := t342
    addr := t357
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t370, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t372) (t374)] }) 1
    cells := [] },
  { site := 164
    guard := t342
    addr := t377
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t383, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t384) (t374)] }) 1
    cells := [] },
  { site := 166
    guard := t342
    addr := t387
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t393, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t394) (t374)] }) 1
    cells := [] },
  { site := 168
    guard := t342
    addr := t395
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t401, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t402) (t374)] }) 1
    cells := [] },
  { site := 170
    guard := t342
    addr := t403
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t409, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t410) (t374)] }) 1
    cells := [] },
  { site := 172
    guard := t342
    addr := t411
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t417, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t418) (t374)] }) 1
    cells := [] },
  { site := 174
    guard := t342
    addr := t419
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t425, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t426) (t374)] }) 1
    cells := [] },
  { site := 176
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t419) (t385)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t432, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t433) (t374)] }) 1
    cells := [] },
  { site := 178
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t357) (SymTerm.const 128)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t370, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t372) (t434)] }) 1
    cells := [] },
  { site := 180
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t377) (SymTerm.const 128)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t383, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t384) (t434)] }) 1
    cells := [] },
  { site := 182
    guard := t342
    addr := t436
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t393, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t394) (t434)] }) 1
    cells := [] },
  { site := 184
    guard := t342
    addr := t438
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t401, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t402) (t434)] }) 1
    cells := [] },
  { site := 186
    guard := t342
    addr := t440
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t409, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t410) (t434)] }) 1
    cells := [] },
  { site := 188
    guard := t342
    addr := t442
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t417, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t418) (t434)] }) 1
    cells := [] },
  { site := 190
    guard := t342
    addr := t444
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t425, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t426) (t434)] }) 1
    cells := [] },
  { site := 192
    guard := t342
    addr := t445
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t432, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t433) (t434)] }) 1
    cells := [] },
  { site := 194
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t357) (SymTerm.const 256)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t370, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t372) (t446)] }) 1
    cells := [] },
  { site := 196
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t377) (SymTerm.const 256)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t383, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t384) (t446)] }) 1
    cells := [] },
  { site := 198
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t436) (SymTerm.const 128)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t393, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t394) (t446)] }) 1
    cells := [] },
  { site := 200
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t438) (SymTerm.const 128)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t401, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t402) (t446)] }) 1
    cells := [] },
  { site := 202
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t440) (SymTerm.const 128)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t409, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t410) (t446)] }) 1
    cells := [] },
  { site := 204
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t442) (SymTerm.const 128)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t417, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t418) (t446)] }) 1
    cells := [] },
  { site := 206
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t444) (SymTerm.const 128)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t425, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t426) (t446)] }) 1
    cells := [] },
  { site := 208
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t445) (SymTerm.const 128)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t432, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t433) (t446)] }) 1
    cells := [] },
  { site := 210
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t357) (SymTerm.const 384)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t370, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t372) (t447)] }) 1
    cells := [] },
  { site := 212
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t377) (SymTerm.const 384)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t383, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t384) (t447)] }) 1
    cells := [] },
  { site := 214
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t436) (SymTerm.const 256)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t393, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t394) (t447)] }) 1
    cells := [] },
  { site := 216
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t438) (SymTerm.const 256)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t401, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t402) (t447)] }) 1
    cells := [] },
  { site := 218
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t440) (SymTerm.const 256)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t409, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t410) (t447)] }) 1
    cells := [] },
  { site := 220
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t442) (SymTerm.const 256)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t417, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t418) (t447)] }) 1
    cells := [] },
  { site := 222
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t444) (SymTerm.const 256)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t425, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t426) (t447)] }) 1
    cells := [] },
  { site := 224
    guard := t342
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t445) (SymTerm.const 256)
    bytes := 4
    loop := some { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), t22, t432, t27, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t433) (t447)] }) 1
    cells := [] }
  ]
    cutLines := [
  { site := 109
    width := Width.w32
    call := t376
    runs := t342
    rawVals := [t376]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t450) (t451)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t453) (t454))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t455) (t453)) (t456))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 1))) (t346)) (t457))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t458) (SymTerm.const 1))) (t457)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 8) (t457)))) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t449) (SymTerm.const 2147483648))) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t455) (SymTerm.var (Var.sreg (SReg.ctaidZ)))) (SymTerm.const 2147483648))) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t457) (t458)) (SymTerm.app2 (Fn2.zbin (ZBin.tmod) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 32))) (SymTerm.const 2147483648))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t459) (t456)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t460) (t459)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t460) (t456)))))] }
  ]
    cutFacts := [] }
 := rfl

private theorem summary_ntid : summary.ntid = 256 := by
  rw [summary_eq]

/-! ## 2. Pure Finite Bijection & Tile Periodicity for `dqAccumRow` / `dqAccumCol` -/

private def dqAccumRowZ (i d : ℤ) : ℤ :=
  i.tdiv 64 * 64 + ((i.tmod 64).tdiv 16).tmod 2 + 2 * ((d.tdiv 8).tmod (Int.tdiv 8 2)) + 8 * d.tmod 2
    + 16 * (((i.tmod 64).tdiv 8).tmod 2) + 32 * (i.tmod 64).tdiv 32

private def dqAccumColZ (i d : ℤ) : ℤ :=
  4 * ((i.tmod 64).tmod 8) + (d.tdiv 2).tmod 4 + 32 * d.tdiv (8 * Int.tdiv 8 2)

private def readRowBase (q t : Nat) : ℤ :=
  let w := (8 * q + t / 32) % 64
  ((t % 32) / 4 + ((w % 32) / 16) * 8 + ((w % 8) % 2) * 16 + (w / 32) * 32 : Nat)

private def readColVal (q g t : Nat) : ℤ :=
  let w := (8 * q + t / 32) % 16
  (w / 8 + ((t % 32) % 4) * 2 + ((w % 8) / 2) * 8 + 32 * g : Nat)

private theorem dqAccum_bijection_check :
    ((List.range 8).all fun q =>
      (List.range 4).all fun g =>
        (List.range 256).all fun t =>
          let m := readRowBase q t
          let n := readColVal q g t
          (0 ≤ m) && (m < 64) && (0 ≤ n) && (n < 128) &&
          (dqAccumRowZ m n == (8 * q + t / 32 : Nat)) &&
          (dqAccumColZ m n == (32 * g + t % 32 : Nat))) = true := rfl

private theorem dqAccum_bijection (q g t : Nat) (hq : q < 8) (hg : g < 4) (ht : t < 256) :
    0 ≤ readRowBase q t ∧ readRowBase q t < 64 ∧
    0 ≤ readColVal q g t ∧ readColVal q g t < 128 ∧
    dqAccumRowZ (readRowBase q t) (readColVal q g t) = (8 * q + t / 32 : Nat) ∧
    dqAccumColZ (readRowBase q t) (readColVal q g t) = (32 * g + t % 32 : Nat) := by
  have h1 := List.all_eq_true.mp dqAccum_bijection_check q (List.mem_range.mpr hq)
  have h2 := List.all_eq_true.mp h1 g (List.mem_range.mpr hg)
  have h3 := List.all_eq_true.mp h2 t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
  exact ⟨h3.1.1.1.1.1, h3.1.1.1.1.2, h3.1.1.1.2, h3.1.1.2, h3.1.2, h3.2⟩

private theorem dqAccumRowZ_tile (cx m n : ℤ) (hcx : 0 ≤ cx) (hm0 : 0 ≤ m) (hm64 : m < 64) :
    dqAccumRowZ (64 * cx + m) n = 64 * cx + dqAccumRowZ m n := by
  unfold dqAccumRowZ
  have hpos : 0 ≤ 64 * cx + m := by omega
  rw [Int.tdiv_eq_ediv_of_nonneg hpos, Int.tmod_eq_emod_of_nonneg hpos,
      Int.tdiv_eq_ediv_of_nonneg hm0, Int.tmod_eq_emod_of_nonneg hm0]
  have hd1 : (64 * cx + m) / 64 = cx := by omega
  have hm1 : (64 * cx + m) % 64 = m := by omega
  have hd0 : m / 64 = 0 := by omega
  have hm0' : m % 64 = m := by omega
  rw [hd1, hm1, hd0, hm0']
  omega

private theorem dqAccumColZ_tile (cx m n : ℤ) (hcx : 0 ≤ cx) (hm0 : 0 ≤ m) (hm64 : m < 64) :
    dqAccumColZ (64 * cx + m) n = dqAccumColZ m n := by
  unfold dqAccumColZ
  have hpos : 0 ≤ 64 * cx + m := by omega
  rw [Int.tmod_eq_emod_of_nonneg hpos, Int.tmod_eq_emod_of_nonneg hm0]
  have hm1 : (64 * cx + m) % 64 = m := by omega
  have hm0' : m % 64 = m := by omega
  rw [hm1, hm0']

private theorem nat_and_31_eq_mod (r : Nat) (hr : r < 64) : r &&& 31 = r % 32 := by
  have hc : ((List.range 64).all fun x => (x &&& 31) == x % 32) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp hc r (List.mem_range.mpr hr))

private theorem nat_and_7_of_lt8 (u : Nat) (hu : u < 8) : u &&& 7 = u := by
  have hc : ((List.range 8).all fun x => (x &&& 7) == x) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp hc u (List.mem_range.mpr hu))

private theorem toSigned_w64_eq_zero_iff {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) :
    toSigned .w64 x = 0 ↔ x = 0 := by
  unfold toSigned
  simp only [Width.bits, Nat.reduceSub, Int.reducePow]
  split_ifs <;> omega

private theorem dq_addr_mod8 {p sb sr sh b r h m colOff k : ℤ}
    (hp : p % 16 = 0) (hsb : sb % 8 = 0) (hsr : sr % 8 = 0) (hsh : sh % 8 = 0) (hc : colOff % 4 = 0) :
    ((p + (b * sb + r * sr + h * sh + (m * 8 + colOff + k)) * 2) - k * 2) % 8 = 0 := by
  obtain ⟨qp, rfl⟩ : 16 ∣ p := Int.dvd_of_emod_eq_zero hp
  obtain ⟨qb, rfl⟩ : 8 ∣ sb := Int.dvd_of_emod_eq_zero hsb
  obtain ⟨qr, rfl⟩ : 8 ∣ sr := Int.dvd_of_emod_eq_zero hsr
  obtain ⟨qh, rfl⟩ : 8 ∣ sh := Int.dvd_of_emod_eq_zero hsh
  obtain ⟨qc, rfl⟩ : 4 ∣ colOff := Int.dvd_of_emod_eq_zero hc
  have heq : (16 * qp + (b * (8 * qb) + r * (8 * qr) + h * (8 * qh) + (m * 8 + 4 * qc + k)) * 2) - k * 2 =
      8 * (2 * qp + 2 * b * qb + 2 * r * qr + 2 * h * qh + 2 * m + qc) := by ring
  rw [heq, Int.mul_emod_right]

/-! ## 3. Lowered Precondition & View Layout Projections (DP Base) -/

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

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
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"params.cu_seqlens_q", _, 224, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_q", _, 180, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"nsplits", _, 0, .int .w32 true, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dq_accum_ptr", _, 504, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dq_accum_split_stride", _, 640, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.h", _, 96, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.d_rounded", _, 204, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_q_rounded", _, 196, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.d", _, 192, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dq_ptr", _, 480, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dq_row_stride", _, 576, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dq_batch_stride", _, 552, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dq_head_stride", _, 600, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.b", _, 176, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact ⟨rfl, by
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Option.all,
        Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
      norm_num⟩

private theorem signedBits_eq_of_nonneg {w : Width} {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ w.bits) (hy : 0 ≤ y) (heq : signedBits w x = y) :
    x < 2 ^ (w.bits - 1) ∧ x = y := by
  unfold signedBits at heq
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs at heq <;> omega

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hntid : L.ntid = some ⟨256, 1, 1⟩
  hgx : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 63) / 64
  hgy : L.nctaid.y = sz.B
  hgz : L.nctaid.z = sz.H
  hB_lt : sz.B < 65536
  hH_lt : sz.H < 65536
  hload_224 : MemRead.load L.param 224 .w64 = some (.int (paramInt L 224 .w64))
  hint_224  : MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64)
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hint_180  : MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32)
  hload_648 : MemRead.load L.param 648 .w32 = some (.int (paramInt L 648 .w32))
  hint_648  : MemRead.intAt? L.param 648 .w32 = some (paramInt L 648 .w32)
  hload_504 : MemRead.load L.param 504 .w64 = some (.int (paramInt L 504 .w64))
  hint_504  : MemRead.intAt? L.param 504 .w64 = some (paramInt L 504 .w64)
  hload_640 : MemRead.load L.param 640 .w64 = some (.int (paramInt L 640 .w64))
  hint_640  : MemRead.intAt? L.param 640 .w64 = some (paramInt L 640 .w64)
  hload_96  : MemRead.load L.param 96 .w32 = some (.int (paramInt L 96 .w32))
  hint_96   : MemRead.intAt? L.param 96 .w32 = some (paramInt L 96 .w32)
  hload_204 : MemRead.load L.param 204 .w32 = some (.int (paramInt L 204 .w32))
  hint_204  : MemRead.intAt? L.param 204 .w32 = some (paramInt L 204 .w32)
  hload_196 : MemRead.load L.param 196 .w32 = some (.int (paramInt L 196 .w32))
  hint_196  : MemRead.intAt? L.param 196 .w32 = some (paramInt L 196 .w32)
  hload_192 : MemRead.load L.param 192 .w32 = some (.int (paramInt L 192 .w32))
  hint_192  : MemRead.intAt? L.param 192 .w32 = some (paramInt L 192 .w32)
  hload_480 : MemRead.load L.param 480 .w64 = some (.int (paramInt L 480 .w64))
  hint_480  : MemRead.intAt? L.param 480 .w64 = some (paramInt L 480 .w64)
  hload_576 : MemRead.load L.param 576 .w64 = some (.int (paramInt L 576 .w64))
  hint_576  : MemRead.intAt? L.param 576 .w64 = some (paramInt L 576 .w64)
  hload_552 : MemRead.load L.param 552 .w64 = some (.int (paramInt L 552 .w64))
  hint_552  : MemRead.intAt? L.param 552 .w64 = some (paramInt L 552 .w64)
  hload_600 : MemRead.load L.param 600 .w64 = some (.int (paramInt L 600 .w64))
  hint_600  : MemRead.intAt? L.param 600 .w64 = some (paramInt L 600 .w64)
  hload_176 : MemRead.load L.param 176 .w32 = some (.int (paramInt L 176 .w32))
  hint_176  : MemRead.intAt? L.param 176 .w32 = some (paramInt L 176 .w32)
  hNsplit   : 1 ≤ sz.Nsplit ∧ sz.Nsplit ≤ 132
  h_nsplits : paramInt L 648 .w32 = (sz.Nsplit : ℤ)
  h_b       : paramInt L 176 .w32 = (sz.B : ℤ)
  h_h       : paramInt L 96 .w32 = (sz.H : ℤ)
  h_d       : paramInt L 192 .w32 = (sz.D : ℤ)
  hD_bounds : 96 < sz.D ∧ sz.D ≤ 128 ∧ sz.D % 8 = 0
  h_drnd    : paramInt L 204 .w32 = 128
  hlq       : 0 < paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31
  hlqrnd    : paramInt L 196 .w32 = (paramInt L 180 .w32 + 127) / 128 * 128 ∧
              0 < paramInt L 196 .w32 ∧ paramInt L 196 .w32 < 2 ^ 31
  hp_cu_fit : 0 ≤ paramInt L 224 .w64 ∧ paramInt L 224 .w64 < 2 ^ 64
  hp_dq     : 0 ≤ paramInt L 480 .w64 ∧ paramInt L 480 .w64 < 2 ^ 64 ∧ paramInt L 480 .w64 % 16 = 0
  hp_dqa    : 0 ≤ paramInt L 504 .w64 ∧ paramInt L 504 .w64 < 2 ^ 64 ∧ paramInt L 504 .w64 % 16 = 0
  hs_dq_b   : 0 ≤ paramInt L 552 .w64 ∧ paramInt L 552 .w64 < 2 ^ 63 ∧ paramInt L 552 .w64 % 8 = 0
  hs_dq_r   : 0 ≤ paramInt L 576 .w64 ∧ paramInt L 576 .w64 < 2 ^ 63 ∧ paramInt L 576 .w64 % 8 = 0
  hs_dq_h   : 0 ≤ paramInt L 600 .w64 ∧ paramInt L 600 .w64 < 2 ^ 63 ∧ paramInt L 600 .w64 % 8 = 0
  hs_dqa_s_fit : 0 ≤ paramInt L 640 .w64 ∧ paramInt L 640 .w64 < 2 ^ 64
  h_cu_zero : paramInt L 224 .w64 = 0 →
    0 ≤ paramInt L 640 .w64 ∧ paramInt L 640 .w64 < 2 ^ 63 ∧
    (∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32) ∧
    (paramInt L 640 .w64 = (sz.B : ℤ) * paramInt L 196 .w32 * (sz.H : ℤ) * 128 ∨
      (sz.Nsplit = 1 ∧ paramInt L 640 .w64 = 0)) ∧
    paramInt L 504 .w64 + 4 * ((sz.Nsplit : ℤ) * ((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128) ≤ 2 ^ 64
  h_cu_nz : paramInt L 224 .w64 ≠ 0 →
    0 < paramInt L 224 .w64 ∧
    paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) ≤ 2 ^ 64 ∧
    ∃ tq_raw : ℤ, MemRead.intAt? L.param 212 .w32 = some tq_raw ∧
      ((0 < sz.B → 0 ≤ paramInt L 640 .w64 ∧ paramInt L 640 .w64 < 2 ^ 63 ∧
         (paramInt L 640 .w64 = (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128 ∨
           (sz.Nsplit = 1 ∧ paramInt L 640 .w64 = 0))) ∧
       paramInt L 504 .w64 + 4 * ((sz.Nsplit : ℤ) * (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128) ≤ 2 ^ 64 ∧
       ∀ b : Fin sz.B, ∃ cu_b cu_b1 : ℤ,
         MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some cu_b ∧
         MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu_b) ∧
         MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some cu_b1 ∧
         MemRead.load M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some (.int cu_b1) ∧
         0 ≤ cu_b ∧ cu_b ≤ cu_b1 ∧ cu_b1 < 2 ^ 31 ∧
         cu_b1 ≤ signedBits .w32 tq_raw ∧
         cu_b1 - cu_b = (sz.seqlen_q b : ℤ) ∧
         (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32)

private theorem lq_pos_of_nctaid_pos {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpos : 0 < L.nctaid.x) :
    0 < signedBits .w32 (paramInt L 180 .w32) := by
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p176 := hL.intParam_facts (off := 176) (w := .w32) (by decide) (by decide)
  have p96  := hL.intParam_facts (off := 96)  (w := .w32) (by decide) (by decide)
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_convert_dq_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_grid, _, _, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p180.2.1, p176.2.1, p96.2.1] at h_grid
  by_contra hle
  have h1 : (signedBits .w32 (paramInt L 180 .w32) + 64 - 1).tdiv 64 ≤ 0 := by
    cases hx : signedBits .w32 (paramInt L 180 .w32) + 64 - 1 with
    | ofNat n =>
      have hn : n < 64 := by
        rw [Int.ofNat_eq_natCast] at hx
        omega
      simp only [Int.tdiv, Int.ofNat_eq_natCast]
      omega
    | negSucc n =>
      simp only [Int.tdiv, Int.ofNat_eq_natCast]
      omega
  omega

set_option maxHeartbeats 2000000 in
private theorem lq_pos_of_elem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (b_f : Fin sz.B) (hi : 0 < sz.seqlen_q b_f) :
    0 < signedBits .w32 (paramInt L 180 .w32) := by
  have p224 := hL.intParam_facts (off := 224) (w := .w64) (by decide) (by decide)
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_convert_dq_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, h_seqq, _, _, _, _, _, h_cu_ok, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hsb := h_seqq ⟨b_f, ()⟩
  have hok := h_cu_ok ⟨b_f, ()⟩
  clear h_seqq h_cu_ok hL
  by_cases hcu : paramInt L 224 .w64 = 0
  · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      p224.2.1, p180.2.1, hcu] at hsb
    omega
  · have hp224 := p224.2.2
    simp only [Width.bits, Int.reducePow] at hp224
    have hp0 : ¬ (paramInt L 224 .w64 + (b_f : ℤ) * 4 < 0) := by omega
    have hp1 : ¬ (paramInt L 224 .w64 + ↑((b_f : ℕ) + 1) * 4 < 0) := by push_cast; omega
    have heq1 : (paramInt L 224 .w64 + ↑((b_f : ℕ) + 1) * 4).toNat =
        (paramInt L 224 .w64 + ((b_f : ℤ) + 1) * 4).toNat := by push_cast; rfl
    rcases hcb0 : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b_f : ℤ) * 4).toNat .w32 with _ | cu_b
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0] at hsb
      rcases hcb1 : MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b_f : ℤ) + 1) * 4).toNat .w32 with _ | cu_b1 <;>
        simp [hcb1] at hsb
    · rcases hcb1 : MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b_f : ℤ) + 1) * 4).toNat .w32 with _ | cu_b1
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0, hcb1] at hsb
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0, hcb1] at hsb
        rcases h212 : MemRead.intAt? L.param 212 .w32 with _ | tq_raw
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0, hcb1, h212] at hok
          clear p224 p180 hp224 hp0 hp1 heq1 hcb0 hcb1 h212 hsb hi hcu
          rcases hok with hok | ⟨r, hok, _⟩ <;> split_ifs at hok <;> simp_all
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0, hcb1, h212] at hok
          have hok4 : signedBits .w32 cu_b1 - signedBits .w32 cu_b ≤ signedBits .w32 (paramInt L 180 .w32) := by
            clear p224 p180 hp224 hp0 hp1 heq1 hcb0 hcb1 h212 hsb hi hcu
            rcases hok with hok | ⟨r, hok, _⟩ <;> split_ifs at hok <;> simp_all
          omega

set_option maxHeartbeats 8000000 in
private theorem launch_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (h_lq_pos : 0 < signedBits .w32 (paramInt L 180 .w32)) :
    PreFacts L M₀ sz := by
  have p224 := hL.intParam_facts (off := 224) (w := .w64) (by decide) (by decide)
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p648 := hL.intParam_facts (off := 648) (w := .w32) (by decide) (by decide)
  have p504 := hL.intParam_facts (off := 504) (w := .w64) (by decide) (by decide)
  have p640 := hL.intParam_facts (off := 640) (w := .w64) (by decide) (by decide)
  have p96  := hL.intParam_facts (off := 96)  (w := .w32) (by decide) (by decide)
  have p204 := hL.intParam_facts (off := 204) (w := .w32) (by decide) (by decide)
  have p196 := hL.intParam_facts (off := 196) (w := .w32) (by decide) (by decide)
  have p192 := hL.intParam_facts (off := 192) (w := .w32) (by decide) (by decide)
  have p480 := hL.intParam_facts (off := 480) (w := .w64) (by decide) (by decide)
  have p576 := hL.intParam_facts (off := 576) (w := .w64) (by decide) (by decide)
  have p552 := hL.intParam_facts (off := 552) (w := .w64) (by decide) (by decide)
  have p600 := hL.intParam_facts (off := 600) (w := .w64) (by decide) (by decide)
  have p176 := hL.intParam_facts (off := 176) (w := .w32) (by decide) (by decide)
  rcases hL with ⟨hntid, _, hcx_lim, hcy_lim, hcz_lim, _⟩
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_convert_dq_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hntid hpre
  rcases hpre with ⟨⟨_, ⟨_, _⟩, hN1, hN2⟩, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_h_dqa, h_seqq, _h_scale, h_nsplit, h_b, h_h, h_d, h_cu_ok,
    h_drnd, h_lqrnd, _h_ns_rng, h_det, h_cu_b_le, h_cu_mem, h_align16,
    h_dqa_mem, h_stride_mod8, h_stride_nonneg, h_grid, _h_kt1, h_kt2, _h_blk⟩
  clear _h_dqa _h_scale _h_ns_rng _h_kt1 _h_blk
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    params, Spec.Layout.ElemType.srcType, Spec.Layout.ElemType.f32,
    p180.2.1, p648.2.1, p504.2.1, p640.2.1, p96.2.1, p204.2.1,
    p196.2.1, p192.2.1, p480.2.1, p576.2.1, p552.2.1, p600.2.1, p176.2.1] at h_nsplit h_b h_h h_d h_lqrnd h_align16 h_stride_mod8 h_stride_nonneg h_grid h_kt2
  have p224_b := p224.2.2; have p180_b := p180.2.2; have p648_b := p648.2.2
  have p504_b := p504.2.2; have p640_b := p640.2.2; have p96_b  := p96.2.2
  have p204_b := p204.2.2; have p196_b := p196.2.2; have p192_b := p192.2.2
  have p480_b := p480.2.2; have p576_b := p576.2.2; have p552_b := p552.2.2
  have p600_b := p600.2.2; have p176_b := p176.2.2
  simp only [Width.bits, Int.reducePow] at p224_b p180_b p648_b p504_b p640_b p96_b p204_b p196_b p192_b p480_b p576_b p552_b p600_b p176_b
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h_nsplit h_b h_h h_d h_lqrnd h_lq_pos h_align16 h_stride_mod8 h_stride_nonneg h_grid h_kt2
  have h_nsplits_eq : paramInt L 648 .w32 = (sz.Nsplit : ℤ) := by omega
  have h_b_eq : paramInt L 176 .w32 = (sz.B : ℤ) := by omega
  have h_h_eq : paramInt L 96 .w32 = (sz.H : ℤ) := by omega
  have h_d_eq : paramInt L 192 .w32 = (sz.D : ℤ) := by omega
  have hD_lt31 : (sz.D : ℤ) < 2147483648 := by omega
  have hD_b : 96 < sz.D ∧ sz.D ≤ 128 ∧ sz.D % 8 = 0 := by
    rw [h_d_eq] at h_kt2
    simp only [hD_lt31, ↓reduceIte, Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg sz.D)] at h_kt2
    omega
  have hs192_v : signedBits .w32 (paramInt L 192 .w32) = (sz.D : ℤ) := by
    rw [h_d_eq]; exact signedBits_w32_of_lt hD_lt31
  have h_drnd_eq : paramInt L 204 .w32 = 128 := by
    have hD_le128 : (sz.D : ℤ) ≤ 128 := by omega
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      p204.2.1, p192.2.1, hs192_v, hD_le128] at h_drnd
    have hdiv128 : ((sz.D : ℤ) + 31).tdiv 32 * 32 = 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (sz.D : ℤ) + 31)]
      omega
    rw [hdiv128] at h_drnd
    exact (signedBits_eq_of_nonneg p204.2.2.1 p204.2.2.2 (by decide) h_drnd).2
  have hlq_b : 0 < paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31 := by omega
  have hlqrnd_b : paramInt L 196 .w32 = (paramInt L 180 .w32 + 127) / 128 * 128 ∧
      0 < paramInt L 196 .w32 ∧ paramInt L 196 .w32 < 2 ^ 31 := by
    have h180_lt : paramInt L 180 .w32 < 2147483648 := hlq_b.2
    simp only [h180_lt, ↓reduceIte,
      Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ paramInt L 180 .w32 + 127)] at h_lqrnd
    omega
  have hgx_eq : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 63) / 64 := by
    have h180_lt : paramInt L 180 .w32 < 2147483648 := hlq_b.2
    simp only [h180_lt, ↓reduceIte,
      Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ paramInt L 180 .w32 + 64 - 1)] at h_grid
    omega
  have hgy_eq : L.nctaid.y = sz.B := by omega
  have hgz_eq : L.nctaid.z = sz.H := by omega
  have hs_dq_b_b : 0 ≤ paramInt L 552 .w64 ∧ paramInt L 552 .w64 < 2 ^ 63 ∧ paramInt L 552 .w64 % 8 = 0 := by
    have hlt : paramInt L 552 .w64 < 9223372036854775808 := by omega
    simp only [hlt, ↓reduceIte] at h_stride_mod8
    try simp only [Int.tmod_eq_emod_of_nonneg p552_b.1] at h_stride_mod8
    exact ⟨p552_b.1, hlt, by omega⟩
  have hs_dq_r_b : 0 ≤ paramInt L 576 .w64 ∧ paramInt L 576 .w64 < 2 ^ 63 ∧ paramInt L 576 .w64 % 8 = 0 := by
    have hlt : paramInt L 576 .w64 < 9223372036854775808 := by omega
    simp only [hlt, ↓reduceIte] at h_stride_mod8
    try simp only [Int.tmod_eq_emod_of_nonneg p576_b.1] at h_stride_mod8
    exact ⟨p576_b.1, hlt, by omega⟩
  have hs_dq_h_b : 0 ≤ paramInt L 600 .w64 ∧ paramInt L 600 .w64 < 2 ^ 63 ∧ paramInt L 600 .w64 % 8 = 0 := by
    have hlt : paramInt L 600 .w64 < 9223372036854775808 := by omega
    simp only [hlt, ↓reduceIte] at h_stride_mod8
    try simp only [Int.tmod_eq_emod_of_nonneg p600_b.1] at h_stride_mod8
    exact ⟨p600_b.1, hlt, by omega⟩
  have hp_dq_b : 0 ≤ paramInt L 480 .w64 ∧ paramInt L 480 .w64 < 2 ^ 64 ∧ paramInt L 480 .w64 % 16 = 0 := by
    try simp only [Int.tmod_eq_emod_of_nonneg p480_b.1] at h_align16
    exact ⟨p480_b.1, p480_b.2, by omega⟩
  have hp_dqa_b : 0 ≤ paramInt L 504 .w64 ∧ paramInt L 504 .w64 < 2 ^ 64 ∧ paramInt L 504 .w64 % 16 = 0 := by
    try simp only [Int.tmod_eq_emod_of_nonneg p504_b.1] at h_align16
    exact ⟨p504_b.1, p504_b.2, by omega⟩
  have hs648_v : signedBits .w32 (paramInt L 648 .w32) = (sz.Nsplit : ℤ) := by
    rw [h_nsplits_eq]; exact signedBits_w32_of_lt (by omega)
  have hs176_v : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    rw [h_b_eq]; exact signedBits_w32_of_lt (by omega)
  have hs196_v : signedBits .w32 (paramInt L 196 .w32) = paramInt L 196 .w32 :=
    signedBits_w32_of_lt hlqrnd_b.2.2
  have hs96_v : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
    rw [h_h_eq]; exact signedBits_w32_of_lt (by omega)
  have hs204_v : signedBits .w32 (paramInt L 204 .w32) = 128 := by
    rw [h_drnd_eq]; decide
  have hs180_v : signedBits .w32 (paramInt L 180 .w32) = paramInt L 180 .w32 :=
    signedBits_w32_of_lt hlq_b.2
  have h_cu_zero_p : paramInt L 224 .w64 = 0 →
      0 ≤ paramInt L 640 .w64 ∧ paramInt L 640 .w64 < 2 ^ 63 ∧
      (∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32) ∧
      (paramInt L 640 .w64 = (sz.B : ℤ) * paramInt L 196 .w32 * (sz.H : ℤ) * 128 ∨
        (sz.Nsplit = 1 ∧ paramInt L 640 .w64 = 0)) ∧
      paramInt L 504 .w64 + 4 * ((sz.Nsplit : ℤ) * ((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128) ≤ 2 ^ 64 := by
    intro hcu
    have hseq_all : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 := by
      intro b
      have hsb := h_seqq ⟨b, ()⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, p180.2.1, hcu, hs180_v] at hsb
      omega
    have hdet_split : paramInt L 640 .w64 < 2 ^ 63 ∧
        (paramInt L 640 .w64 = (sz.B : ℤ) * paramInt L 196 .w32 * (sz.H : ℤ) * 128 ∨
          (sz.Nsplit = 1 ∧ paramInt L 640 .w64 = 0)) := by
      rcases h632 : MemRead.intAt? L.param 632 .w8 with _ | det_raw
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          p224.2.1, p648.2.1, p640.2.1, p96.2.1, p204.2.1, p196.2.1, p176.2.1,
          hcu, h632, hs648_v, hs176_v, hs196_v, hs96_v, hs204_v] at h_det
        obtain ⟨h640_lt, h640_0⟩ := signedBits_eq_of_nonneg p640.2.2.1 p640.2.2.2 (le_refl 0) h_det.2
        simp only [Width.bits, Nat.reduceSub, Int.reducePow] at h640_lt
        exact ⟨h640_lt, Or.inr ⟨by omega, h640_0⟩⟩
      · by_cases hdz : det_raw = 0
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            p224.2.1, p648.2.1, p640.2.1, p96.2.1, p204.2.1, p196.2.1, p176.2.1,
            hcu, h632, hdz, hs648_v, hs176_v, hs196_v, hs96_v, hs204_v] at h_det
          obtain ⟨h640_lt, h640_0⟩ := signedBits_eq_of_nonneg p640.2.2.1 p640.2.2.2 (le_refl 0) h_det.2
          simp only [Width.bits, Nat.reduceSub, Int.reducePow] at h640_lt
          exact ⟨h640_lt, Or.inr ⟨by omega, h640_0⟩⟩
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            p224.2.1, p648.2.1, p640.2.1, p96.2.1, p204.2.1, p196.2.1, p176.2.1,
            hcu, h632, hdz, hs648_v, hs176_v, hs196_v, hs96_v, hs204_v] at h_det
          have h196_nn : 0 ≤ paramInt L 196 .w32 := le_of_lt hlqrnd_b.2.1
          have hprod_nn : 0 ≤ (sz.B : ℤ) * paramInt L 196 .w32 * (sz.H : ℤ) * 128 :=
            mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h196_nn) (Nat.cast_nonneg _)) (by decide)
          obtain ⟨h640_lt, h640_eq⟩ := signedBits_eq_of_nonneg p640.2.2.1 p640.2.2.2 hprod_nn h_det
          simp only [Width.bits, Nat.reduceSub, Int.reducePow] at h640_lt
          exact ⟨h640_lt, Or.inl h640_eq⟩
    have hdqa_bound : paramInt L 504 .w64 + 4 * ((sz.Nsplit : ℤ) * ((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128) ≤ 2 ^ 64 := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.Layout.ElemType.srcType, Spec.Layout.ElemType.f32,
        p224.2.1, p648.2.1, p504.2.1, p96.2.1, p204.2.1, p196.2.1, p176.2.1,
        hcu, hs648_v, hs176_v, hs196_v, hs96_v, hs204_v] at h_dqa_mem
      linarith
    exact ⟨p640_b.1, hdet_split.1, hseq_all, hdet_split.2, hdqa_bound⟩
  have h_cu_nz_p : paramInt L 224 .w64 ≠ 0 →
      0 < paramInt L 224 .w64 ∧
      paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) ≤ 2 ^ 64 ∧
      ∃ tq_raw : ℤ, MemRead.intAt? L.param 212 .w32 = some tq_raw ∧
        ((0 < sz.B → 0 ≤ paramInt L 640 .w64 ∧ paramInt L 640 .w64 < 2 ^ 63 ∧
           (paramInt L 640 .w64 = (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128 ∨
             (sz.Nsplit = 1 ∧ paramInt L 640 .w64 = 0))) ∧
         paramInt L 504 .w64 + 4 * ((sz.Nsplit : ℤ) * (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128) ≤ 2 ^ 64 ∧
         ∀ b : Fin sz.B, ∃ cu_b cu_b1 : ℤ,
           MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some cu_b ∧
           MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu_b) ∧
           MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some cu_b1 ∧
           MemRead.load M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some (.int cu_b1) ∧
           0 ≤ cu_b ∧ cu_b ≤ cu_b1 ∧ cu_b1 < 2 ^ 31 ∧
           cu_b1 ≤ signedBits .w32 tq_raw ∧
           cu_b1 - cu_b = (sz.seqlen_q b : ℤ) ∧
           (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32) := by
    intro hcu
    have hcu_pos : 0 < paramInt L 224 .w64 := by omega
    have hcu_mem_b : paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) ≤ 2 ^ 64 := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        p224.2.1, p176.2.1, hcu, hs176_v] at h_cu_mem
      linarith
    rcases h212 : MemRead.intAt? L.param 212 .w32 with _ | tq_raw
    · exfalso
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        p224.2.1, p176.2.1, hcu, hs176_v, h212] at h_cu_b_le
      have hpos_b : ¬ (paramInt L 224 .w64 + (sz.B : ℤ) * 4 < 0) := by omega
      rcases hcub_end : MemRead.intAt? M₀ (paramInt L 224 .w64 + (sz.B : ℤ) * 4).toNat .w32 with _ | cub_end <;>
        simp [hpos_b, hcub_end] at h_cu_b_le
    · have hdqa_bound : paramInt L 504 .w64 + 4 * ((sz.Nsplit : ℤ) * (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128) ≤ 2 ^ 64 := by
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          Spec.Layout.ElemType.srcType, Spec.Layout.ElemType.f32,
          p224.2.1, p648.2.1, p504.2.1, p96.2.1, p204.2.1, p176.2.1,
          hcu, h212, hs648_v, hs176_v, hs96_v, hs204_v] at h_dqa_mem
        linarith
      have h_all_b : ∀ b : Fin sz.B, ∃ cu_b cu_b1 : ℤ,
          MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some cu_b ∧
          MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu_b) ∧
          MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some cu_b1 ∧
          MemRead.load M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some (.int cu_b1) ∧
          0 ≤ cu_b ∧ cu_b ≤ cu_b1 ∧ cu_b1 < 2 ^ 31 ∧
          cu_b1 ≤ signedBits .w32 tq_raw ∧
          cu_b1 - cu_b = (sz.seqlen_q b : ℤ) ∧
          (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32 := by
        intro b
        have hsb := h_seqq ⟨b, ()⟩
        have hok := h_cu_ok ⟨b, ()⟩
        have hp0 : ¬ (paramInt L 224 .w64 + (b : ℤ) * 4 < 0) := by omega
        have hp1 : ¬ (paramInt L 224 .w64 + ↑((b : ℕ) + 1) * 4 < 0) := by push_cast; omega
        have heq1 : (paramInt L 224 .w64 + ↑((b : ℕ) + 1) * 4).toNat = (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat := by push_cast; rfl
        rcases hcb0 : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 with _ | cu_b
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0] at hsb
          rcases hcb1 : MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 with _ | cu_b1 <;>
            simp [hp0, hp1, heq1, hcb0, hcb1] at hsb
        · rcases hcb1 : MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 with _ | cu_b1
          · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0, hcb1] at hsb
          · obtain ⟨hl0, hc0_lo, hc0_hi⟩ := load_of_intAt?_fits hM hcb0
            obtain ⟨hl1, hc1_lo, hc1_hi⟩ := load_of_intAt?_fits hM hcb1
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              p224.2.1, p180.2.1, hcu, h212, hs180_v, hp0, hp1, heq1, hcb0, hcb1] at hsb hok
            have hok4 : 0 ≤ signedBits .w32 cu_b ∧ signedBits .w32 cu_b ≤ signedBits .w32 cu_b1 ∧
                signedBits .w32 cu_b1 ≤ signedBits .w32 tq_raw ∧
                signedBits .w32 cu_b1 - signedBits .w32 cu_b ≤ paramInt L 180 .w32 := by
              rcases hok with hok | ⟨r, hok, _⟩ <;> split_ifs at hok <;> simp_all
            obtain ⟨hcb_lt31, hcb_eq⟩ := (signedBits_nonneg_iff_of_fits hc0_lo hc0_hi).mp hok4.1
            obtain ⟨hcb1_lt31, hcb1_eq⟩ := (signedBits_nonneg_iff_of_fits hc1_lo hc1_hi).mp (by linarith [hok4.1, hok4.2.1])
            simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hcb_lt31 hcb1_lt31
            exact ⟨cu_b, cu_b1, rfl, hl0, rfl, hl1, hc0_lo, by omega, hcb1_lt31, by omega, by omega, by omega⟩
      have hdet_nz : 0 < sz.B → 0 ≤ paramInt L 640 .w64 ∧ paramInt L 640 .w64 < 2 ^ 63 ∧
          (paramInt L 640 .w64 = (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128 ∨
            (sz.Nsplit = 1 ∧ paramInt L 640 .w64 = 0)) := by
        intro hBpos
        obtain ⟨cb0, cb1, _, _, _, _, _, _, _, _, _, _⟩ := h_all_b ⟨0, hBpos⟩
        have htq_nn : 0 ≤ signedBits .w32 tq_raw + 128 * (sz.B : ℤ) := by omega
        have hprod_nn : 0 ≤ (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128 :=
          mul_nonneg (mul_nonneg htq_nn (Nat.cast_nonneg _)) (by decide)
        rcases h632 : MemRead.intAt? L.param 632 .w8 with _ | det_raw
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            p224.2.1, p648.2.1, p640.2.1, p96.2.1, p204.2.1, p176.2.1,
            hcu, h212, h632, hs648_v, hs176_v, hs96_v, hs204_v] at h_det
          obtain ⟨h640_lt, h640_0⟩ := signedBits_eq_of_nonneg p640.2.2.1 p640.2.2.2 (le_refl 0) h_det.2
          simp only [Width.bits, Nat.reduceSub, Int.reducePow] at h640_lt
          exact ⟨p640_b.1, h640_lt, Or.inr ⟨by omega, h640_0⟩⟩
        · by_cases hdz : det_raw = 0
          · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              p224.2.1, p648.2.1, p640.2.1, p96.2.1, p204.2.1, p176.2.1,
              hcu, h212, h632, hdz, hs648_v, hs176_v, hs96_v, hs204_v] at h_det
            obtain ⟨h640_lt, h640_0⟩ := signedBits_eq_of_nonneg p640.2.2.1 p640.2.2.2 (le_refl 0) h_det.2
            simp only [Width.bits, Nat.reduceSub, Int.reducePow] at h640_lt
            exact ⟨p640_b.1, h640_lt, Or.inr ⟨by omega, h640_0⟩⟩
          · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              p224.2.1, p648.2.1, p640.2.1, p96.2.1, p204.2.1, p176.2.1,
              hcu, h212, h632, hdz, hs648_v, hs176_v, hs96_v, hs204_v] at h_det
            obtain ⟨h640_lt, h640_eq⟩ := signedBits_eq_of_nonneg p640.2.2.1 p640.2.2.2 hprod_nn h_det
            simp only [Width.bits, Nat.reduceSub, Int.reducePow] at h640_lt
            exact ⟨p640_b.1, h640_lt, Or.inl h640_eq⟩
      exact ⟨hcu_pos, hcu_mem_b, tq_raw, rfl, hdet_nz, hdqa_bound, h_all_b⟩
  exact {
    hntid := hntid, hgx := hgx_eq, hgy := hgy_eq, hgz := hgz_eq,
    hB_lt := by omega, hH_lt := by omega,
    hload_224 := p224.1, hint_224 := p224.2.1,
    hload_180 := p180.1, hint_180 := p180.2.1,
    hload_648 := p648.1, hint_648 := p648.2.1,
    hload_504 := p504.1, hint_504 := p504.2.1,
    hload_640 := p640.1, hint_640 := p640.2.1,
    hload_96  := p96.1,  hint_96  := p96.2.1,
    hload_204 := p204.1, hint_204 := p204.2.1,
    hload_196 := p196.1, hint_196 := p196.2.1,
    hload_192 := p192.1, hint_192 := p192.2.1,
    hload_480 := p480.1, hint_480 := p480.2.1,
    hload_576 := p576.1, hint_576 := p576.2.1,
    hload_552 := p552.1, hint_552 := p552.2.1,
    hload_600 := p600.1, hint_600 := p600.2.1,
    hload_176 := p176.1, hint_176 := p176.2.1,
    hNsplit := ⟨hN1, hN2⟩, h_nsplits := h_nsplits_eq,
    h_b := h_b_eq, h_h := h_h_eq, h_d := h_d_eq,
    hD_bounds := hD_b, h_drnd := h_drnd_eq,
    hlq := hlq_b, hlqrnd := hlqrnd_b,
    hp_cu_fit := p224_b, hp_dq := hp_dq_b, hp_dqa := hp_dqa_b,
    hs_dq_b := hs_dq_b_b, hs_dq_r := hs_dq_r_b, hs_dq_h := hs_dq_h_b,
    hs_dqa_s_fit := p640_b,
    h_cu_zero := h_cu_zero_p, h_cu_nz := h_cu_nz_p
  }

set_option maxHeartbeats 8000000 in
private theorem eval_dq_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.outputs[0]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ bi ii hi di : ℤ,
        view.shape.InShape [bi, ii, hi, di] ↔
          ∃ hb : 0 ≤ bi ∧ bi < sz.B,
            (0 ≤ ii ∧ ii < sz.seqlen_q ⟨bi.toNat, by omega⟩) ∧
            (0 ≤ hi ∧ hi < sz.H) ∧ (0 ≤ di ∧ di < sz.D)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (bi ii hi di : ℤ),
        Spec.Shape.Index.toInts e = [bi, ii, hi, di] →
        (paramInt L 224 .w64 = 0 →
          eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
            some (.pointer (paramInt L 480 .w64 +
              (bi * paramInt L 552 .w64 + ii * paramInt L 576 .w64 + hi * paramInt L 600 .w64 + di) * 2)
              (.float .bf16))) ∧
        (∀ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 → 0 ≤ cu_b → cu_b < 2 ^ 31 →
          MemRead.intAt? M₀ (paramInt L 224 .w64 + bi * 4).toNat .w32 = some cu_b →
          eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
            some (.pointer (paramInt L 480 .w64 +
              (cu_b * paramInt L 576 .w64 + ii * paramInt L 576 .w64 + hi * paramInt L 600 .w64 + di) * 2)
              (.float .bf16)))) := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro bi ii hi di
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
    exact ⟨fun ⟨hb, hi_b, hh_b, hd_b⟩ => ⟨hb, hi_b, hh_b, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd_b⟩,
           fun ⟨hb, hi_b, hh_b, hd_b⟩ => ⟨hb, hi_b, hh_b, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd_b⟩⟩
  · intro e bi ii hi di he
    rcases e with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
    rcases he with ⟨rfl, rfl, rfl, rfl⟩
    have hs552 : signedBits .w64 (paramInt L 552 .w64) = paramInt L 552 .w64 :=
      signedBits_w64_of_lt F.hs_dq_b.2.1
    have hs576 : signedBits .w64 (paramInt L 576 .w64) = paramInt L 576 .w64 :=
      signedBits_w64_of_lt F.hs_dq_r.2.1
    have hs600 : signedBits .w64 (paramInt L 600 .w64) = paramInt L 600 .w64 :=
      signedBits_w64_of_lt F.hs_dq_h.2.1
    constructor
    · intro hcu
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_480, F.hint_224, F.hint_552, F.hint_576, F.hint_600, hcu, hs552, hs576, hs600]
    · intro cu_b hcu hcu0 hcu31 hmem
      have hp : ¬ (paramInt L 224 .w64 + (b_f : ℤ) * 4 < 0) := by
        have := F.hp_cu_fit.1; omega
      have hsc : signedBits .w32 cu_b = cu_b := signedBits_w32_of_lt hcu31
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_480, F.hint_224, F.hint_552, F.hint_576, F.hint_600, hcu, hp, hmem, hsc, hs576, hs600]

set_option maxHeartbeats 8000000 in
private theorem eval_dq_accum_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.inputs[0]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (paramInt L 224 .w64 = 0 →
        view.hasBuffer binding params L = true ∧
        (∀ c : ℤ, 0 ≤ c → c < (sz.Nsplit : ℤ) * ((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128 →
          view.BufferCell params binding L (paramInt L 504 .w64 + c * 4) .w32) ∧
        (∀ (e : Spec.Shape.Index view.shape) (si bi ii hi di : ℤ),
          Spec.Shape.Index.toInts e = [si, bi, ii, hi, di] →
          eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
            some (.pointer (paramInt L 504 .w64 +
              (si * paramInt L 640 .w64 + (bi * paramInt L 196 .w32 + dqAccumRowZ ii di) * ((sz.H : ℤ) * 128)
                + hi * 128 + dqAccumColZ ii di) * 4)
              (.float .fp32)))) ∧
      (∀ tq_raw : ℤ, paramInt L 224 .w64 ≠ 0 → 0 < sz.B →
        MemRead.intAt? L.param 212 .w32 = some tq_raw →
        view.hasBuffer binding params L = true ∧
        (∀ c : ℤ, 0 ≤ c → c < (sz.Nsplit : ℤ) * (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128 →
          view.BufferCell params binding L (paramInt L 504 .w64 + c * 4) .w32) ∧
        (∀ (e : Spec.Shape.Index view.shape) (si bi ii hi di cu_b : ℤ),
          Spec.Shape.Index.toInts e = [si, bi, ii, hi, di] →
          0 ≤ cu_b → cu_b < 2 ^ 31 →
          MemRead.intAt? M₀ (paramInt L 224 .w64 + bi * 4).toNat .w32 = some cu_b →
          eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
            some (.pointer (paramInt L 504 .w64 +
              (si * paramInt L 640 .w64 + ((cu_b + 128 * bi) + dqAccumRowZ ii di) * ((sz.H : ℤ) * 128)
                + hi * 128 + dqAccumColZ ii di) * 4)
              (.float .fp32)))) := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro hcu
    obtain ⟨_, hs640_lt, _, _, _⟩ := F.h_cu_zero hcu
    have hs640 : signedBits .w64 (paramInt L 640 .w64) = paramInt L 640 .w64 := signedBits_w64_of_lt hs640_lt
    have hs648 : signedBits .w32 (paramInt L 648 .w32) = (sz.Nsplit : ℤ) := by
      rw [F.h_nsplits]; exact signedBits_w32_of_lt (by have := F.hNsplit.2; omega)
    have hs176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
      rw [F.h_b]; exact signedBits_w32_of_lt (by have := F.hB_lt; omega)
    have hs196 : signedBits .w32 (paramInt L 196 .w32) = paramInt L 196 .w32 := signedBits_w32_of_lt F.hlqrnd.2.2
    have hs96 : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
      rw [F.h_h]; exact signedBits_w32_of_lt (by have := F.hH_lt; omega)
    have hs204 : signedBits .w32 (paramInt L 204 .w32) = 128 := by
      rw [F.h_drnd]; decide
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_648, F.hint_224, F.hint_176, F.hint_196, F.hint_96, F.hint_204,
        hcu, hs648, hs176, hs196, hs96, hs204]
      rfl
    · intro c hc0 hcn
      refine Or.inr ⟨paramInt L 504 .w64, SrcType.float .fp32,
        (sz.Nsplit : ℤ) * ((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128, ?_, rfl, c, hc0, hcn, rfl⟩
      dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_648, F.hint_224, F.hint_176, F.hint_196, F.hint_96, F.hint_204,
        hcu, hs648, hs176, hs196, hs96, hs204]
    · intro e si bi ii hi di he
      rcases e with ⟨s_f, b_f, i_f, h_f, d_f, ⟨⟩⟩
      simp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl, rfl⟩
      dsimp only [Spec.TensorLayout.withAllocation, dqAccumRow, dqAccumCol, dqAccumRowZ, dqAccumColZ]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_640, F.hint_224, F.hint_196, F.hint_96, F.hint_204,
        hcu, hs640, hs196, hs96, hs204,
        show ¬ (Int.tdiv 8 2 = 0) by decide, show ¬ ((8 : ℤ) * Int.tdiv 8 2 = 0) by decide]
  · intro tq_raw hcu hBpos h212
    obtain ⟨_, _, tq_r, h212', hdet_nz, _, _⟩ := F.h_cu_nz hcu
    rw [h212] at h212'; injection h212' with htq_eq; subst htq_eq
    obtain ⟨_, hs640_lt, _⟩ := hdet_nz hBpos
    have hs640 : signedBits .w64 (paramInt L 640 .w64) = paramInt L 640 .w64 := signedBits_w64_of_lt hs640_lt
    have hs648 : signedBits .w32 (paramInt L 648 .w32) = (sz.Nsplit : ℤ) := by
      rw [F.h_nsplits]; exact signedBits_w32_of_lt (by have := F.hNsplit.2; omega)
    have hs176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
      rw [F.h_b]; exact signedBits_w32_of_lt (by have := F.hB_lt; omega)
    have hs96 : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
      rw [F.h_h]; exact signedBits_w32_of_lt (by have := F.hH_lt; omega)
    have hs204 : signedBits .w32 (paramInt L 204 .w32) = 128 := by
      rw [F.h_drnd]; decide
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_648, F.hint_224, F.hint_176, F.hint_96, F.hint_204,
        h212, hcu, hs648, hs176, hs96, hs204]
      rfl
    · intro c hc0 hcn
      refine Or.inr ⟨paramInt L 504 .w64, SrcType.float .fp32,
        (sz.Nsplit : ℤ) * (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128, ?_, rfl, c, hc0, hcn, rfl⟩
      dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_648, F.hint_224, F.hint_176, F.hint_96, F.hint_204,
        h212, hcu, hs648, hs176, hs96, hs204]
    · intro e si bi ii hi di cu_b he hcu0 hcu31 hmem
      rcases e with ⟨s_f, b_f, i_f, h_f, d_f, ⟨⟩⟩
      simp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hp : ¬ (paramInt L 224 .w64 + (b_f : ℤ) * 4 < 0) := by
        have := F.hp_cu_fit.1; omega
      have hsc : signedBits .w32 cu_b = cu_b := signedBits_w32_of_lt hcu31
      dsimp only [Spec.TensorLayout.withAllocation, dqAccumRow, dqAccumCol, dqAccumRowZ, dqAccumColZ]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_640, F.hint_224, F.hint_96, F.hint_204,
        hcu, hp, hmem, hsc, hs640, hs96, hs204,
        show ¬ (Int.tdiv 8 2 = 0) by decide, show ¬ ((8 : ℤ) * Int.tdiv 8 2 = 0) by decide]

/-! ## 4. Shared PTX `SymTerm` DAG Evaluation Lemmas -/

private structure EnvAgrees (L : Launch 𝕜) (cid : Dim3) (t : Nat) (env : Var → Option (Val 𝕜)) : Prop where
  htid : env .tid = some (.int t)
  hcx  : env (.sreg .ctaidX) = some (.int cid.x)
  hcy  : env (.sreg .ctaidY) = some (.int cid.y)
  hcz  : env (.sreg .ctaidZ) = some (.int cid.z)
  hpar : ∀ off w, env (.param off w) = MemRead.load L.param off w

private theorem envAgrees_cutThreadEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat) :
    EnvAgrees L cid t (cutThreadEnv cuts L cid t) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem envAgrees_cutIterEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (iter : Nat) :
    EnvAgrees L cid t (cutIterEnv cuts L cid t l? iter) := by
  cases l? <;> exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem evalInt_env_param {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (M : Mem 𝕜) {off : Nat} {w : Width} {z : ℤ}
    (hl : MemRead.load L.param off w = some (.int z)) :
    evalInt env M (.var (.param off w)) = some z := by
  simp [evalInt, SymTerm.evalVal, he.hpar off w, hl]

private theorem evalInt_initCell {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {w : Width} {a : SymTerm} {addr v : ℤ}
    (ha : evalInt env M a = some addr) (h0 : 0 ≤ addr) (hl : M.load addr.toNat w = some (.int v)) :
    evalInt env M (.app1 (.initCell w) a) = some v := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_initCell, ite_of_cond h0, hl]

private theorem evalInt_setp_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp c ⟨.s, .w64⟩) a b) =
      some (if c.eval (toSigned .w64 x) (toSigned .w64 y) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, ↓reduceIte, Option.map_some]

private theorem evalInt_setp_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp c ⟨.s, .w32⟩) a b) =
      some (if c.eval (toSigned .w32 x) (toSigned .w32 y) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, ↓reduceIte, Option.map_some]

private theorem evalInt_shl64_lit {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a : SymTerm} {x : ℤ}
    (c : ℤ) (k : Nat) (hc : c = (k : ℤ)) (hk : k ≤ 64) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shl ⟨bas, .w64⟩) a (.const c)) = some ((x * 2 ^ k) % 2 ^ 64) := by
  subst hc; exact evalInt_shl64 hk ha

private theorem evalInt_shl32_lit {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a : SymTerm} {x : ℤ}
    (c : ℤ) (k : Nat) (hc : c = (k : ℤ)) (hk : k ≤ 32) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shl ⟨bas, .w32⟩) a (.const c)) = some ((x * 2 ^ k) % 2 ^ 32) := by
  subst hc; exact evalInt_shl32 hk ha

private theorem evalInt_shr_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (c : ℤ) (k : Nat) (hc : c = (k : ℤ)) (hk : k ≤ 64) (ha : evalInt env M a = some x)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) :
    evalInt env M (.app2 (.shr ⟨.u, .w64⟩) a (.const c)) = some (x / 2 ^ k) := by
  subst hc
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hpos : (0 : ℤ) < 2 ^ k := by positivity
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (le_of_lt hpos)) (lt_of_le_of_lt (Int.ediv_le_self _ hx0) hx1)

private theorem evalInt_and_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} (m : ℤ)
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hm0 : 0 ≤ m) (hm1 : m < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .and ⟨.u, .w64⟩) a (.const m)) = some ((x.toNat &&& m.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hm0 hm1]
  have hlt : (x.toNat &&& m.toNat) < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_or_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .or ⟨.u, .w64⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hy0 hy1]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_max_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 63) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 63) :
    evalInt env M (.app2 (.ibin .max ⟨.s, .w64⟩) a b) = some (Max.max x y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    Width.bits, Option.map_some, Option.some.injEq]
  have hx_lt : x < 9223372036854775808 := by omega
  have hy_lt : y < 9223372036854775808 := by omega
  rw [toSigned_w64_of_lt hx_lt, toSigned_w64_of_lt hy_lt]
  exact Int.emod_eq_of_lt (le_max_of_le_left hx0) (max_lt (by omega) (by omega))

private theorem evalInt_cvt_s32_64_nonneg {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {sd : Bool} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 sd .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1,
      Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_cvt_w64_id {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) :
    evalInt env M (.app1 (.cvt true .w64 true .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [toSigned_emod]
  simp only [Width.bits, Int.emod_emod]
  exact Int.emod_eq_of_lt hx0 hx1

private theorem evalInt_mulWide_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.mulWide ⟨.s, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_of_lt hx1, toSigned_w32_of_lt hy1]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) (by nlinarith)

private theorem evalInt_add32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x + y) (h1 : x + y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some (x + y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_add, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_sub32_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) = some ((x - y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some]

private theorem evalInt_mulLo32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x * y) (h1 : x * y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_mulLo, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_madLo32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z)
    (h0 : 0 ≤ x * y + z) (h1 : x * y + z < 2 ^ 32) :
    evalInt env M (.app3 (.madLo ⟨bas, .w32⟩) a b c) = some (x * y + z) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madLo, Fn3.eval, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_div_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} (d : ℤ)
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hd0 : 0 < d) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w64⟩) a (.const d)) = some (x / d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, false_and, or_false,
    show ¬ (d = 0) by omega, ↓reduceIte, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by omega)) (lt_of_le_of_lt (Int.ediv_le_self d hx0) hx1)

private theorem evalInt_rem_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} (d : ℤ)
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hd0 : 0 < d) (hd1 : d ≤ 2 ^ 64) :
    evalInt env M (.app2 (.ibin .rem ⟨.u, .w64⟩) a (.const d)) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, false_and, or_false,
    show ¬ (d = 0) by omega, ↓reduceIte, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  exact Int.emod_eq_of_lt (Int.emod_nonneg x (by omega)) (lt_of_lt_of_le (Int.emod_lt_of_pos x hd0) hd1)

private theorem evalInt_pnot {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 .pnot a) = some (1 - x) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some, fn1_evalVal_pnot, Fn1.eval, Option.map_some]

private theorem evalInt_pbin_and {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.pbin .and) a b) = some (if x = 1 ∧ y = 1 then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, fn2_evalVal_pbin, Fn2.eval]

private theorem evalInt_pbin_or {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.pbin .or) a b) = some (if x = 1 ∨ y = 1 then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, fn2_evalVal_pbin, Fn2.eval]

private theorem evalInt_zbin_mul {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zbin .mul .int) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds]

private theorem evalInt_zbin_add {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zbin .add .int) a b) = some (x + y) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds]

private theorem evalInt_zbin_tdiv {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} (d : ℤ)
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hd : d ≠ 0) :
    evalInt env M (.app2 (.zbin .tdiv .int) a (.const d)) = some (x / d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    hd, ↓reduceIte, Option.map_some, Option.some.injEq]
  exact Int.tdiv_eq_ediv_of_nonneg hx0

private theorem evalInt_zbin_tmod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} (d : ℤ)
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hd : d ≠ 0) :
    evalInt env M (.app2 (.zbin .tmod .int) a (.const d)) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    hd, ↓reduceIte, Option.map_some, Option.some.injEq]
  exact Int.tmod_eq_emod_of_nonneg hx0

private theorem evalInt_zcmp_any {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zcmp c) a b) = some (if c.eval x y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some, fn2_evalVal_zcmp]

private theorem evalInt_zcmp_le {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (h : x ≤ y) :
    evalInt env M (.app2 (.zcmp .le) a b) = some 1 := by
  rw [evalInt_zcmp_any ha hb]; simp [Cmp.eval, h]

private theorem evalInt_zcmp_lt {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (h : x < y) :
    evalInt env M (.app2 (.zcmp .lt) a b) = some 1 := by
  rw [evalInt_zcmp_any ha hb]; simp [Cmp.eval, h]

private theorem evalInt_zcmp_eq {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zcmp .eq) a b) = some (if x = y then 1 else 0) := by
  rw [evalInt_zcmp_any ha hb]; simp [Cmp.eval]

private theorem indicesAt_4_eq {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : Nat}
    {a b c d : SymTerm} {va vb vc vd : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hc : evalInt env M₀ c = some vc) (hd : evalInt env M₀ d = some vd) :
    (ViewElem.mk v [a, b, c, d]).indicesAt env M₀ = some [va, vb, vc, vd] := by
  simp [ViewElem.indicesAt, ha, hb, hc, hd]

-- Tid-only reflective evaluations (256 threads, `rfl`, 0 axioms)
private theorem eval_t9 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t9 = some ((t / 8 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => ((tid / 8 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t10 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t10 = some ((t / 8 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => ((tid / 8 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t13 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t13 = some (((t % 8) * 8 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t25 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t25 = some ((t / 8 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => ((tid / 8 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t28 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t28 = some (((t % 8) * 8 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t42 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t42 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t50 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t50 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t55 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t55 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t362 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t362 = some ((t % 32 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => ((tid % 32 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t364 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t364 = some (((t % 32) / 4 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 32) / 4 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t365 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t365 = some ((t / 32 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => ((tid / 32 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t371 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t371 = some ((((t % 32) % 4) * 2 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => ((((tid % 32) % 4) * 2 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t374 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t374 = some 0 :=
  evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl

private theorem eval_t434 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t434 = some 32 :=
  evalInt_tid_of_check (f := fun _ => 32) he.htid ht rfl rfl

private theorem eval_t446 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t446 = some 64 :=
  evalInt_tid_of_check (f := fun _ => 64) he.htid ht rfl rfl

private theorem eval_t447 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t447 = some 96 :=
  evalInt_tid_of_check (f := fun _ => 96) he.htid ht rfl rfl

private theorem eval_t351_shr {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩) t351 (.const 5)) = some ((t / 32 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => ((tid / 32 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t351_rem {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid) (.app2 (.ibin .and ⟨.b, .w32⟩) t351 (.const 4294967264))) =
      some ((t % 32 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => ((tid % 32 : ℕ) : ℤ)) he.htid ht rfl rfl

-- Shared CTA / param / varlen evaluations
private theorem ctaidX_mul64_lt31 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cx : Nat} (hcx : cx < L.nctaid.x) :
    0 ≤ 64 * (cx : ℤ) ∧ 64 * (cx : ℤ) < 2 ^ 31 := by
  have h1 := F.hgx
  have h2 := F.hlq
  omega

private theorem eval_t0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) :
    evalInt env M₀ t0 = some (if paramInt L 224 .w64 = 0 then 1 else 0) := by
  unfold t0
  have hp := evalInt_env_param he M₀ F.hload_224
  rw [evalInt_setp_s64 hp (evalInt_const env M₀ 0)]
  simp only [Cmp.eval, decide_eq_true_eq, show toSigned .w64 0 = 0 by decide,
    toSigned_w64_eq_zero_iff F.hp_cu_fit.1 F.hp_cu_fit.2]

private theorem eval_t4 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcy : cid.y < sz.B) :
    evalInt env M₀ t4 = some (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧
    (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ≤ paramInt L 180 .w32 := by
  unfold t4
  have ht0 := eval_t0 F he
  by_cases hcu : paramInt L 224 .w64 = 0
  · simp only [hcu, ↓reduceIte] at ht0
    rw [evalInt, evalVal_selp_true (evalVal_of_evalInt ht0), ← evalInt]
    rw [evalInt_env_param he M₀ F.hload_180]
    have hseq := (F.h_cu_zero hcu).2.2.1 ⟨cid.y, hcy⟩
    exact ⟨by rw [hseq], by omega⟩
  · simp only [hcu, ↓reduceIte] at ht0
    rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht0), ← evalInt]
    obtain ⟨hcu_pos, hcu_mem, tq_raw, _, _, _, hall_b⟩ := F.h_cu_nz hcu
    obtain ⟨cu_b, cu_b1, _, hl0, _, hl1, hc0, hle, hc1_31, _, hdiff, hseq_le⟩ := hall_b ⟨cid.y, hcy⟩
    simp only [Fin.val_mk] at hl0 hl1
    have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
      simp [evalInt, SymTerm.evalVal, he.hcy]
    have hB_lt := F.hB_lt
    have hmwide := evalInt_mulWide_s32 hcy_v (evalInt_const env M₀ 4) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    have ht1 : evalInt env M₀ t1 = some (paramInt L 224 .w64 + (cid.y : ℤ) * 4) := by
      unfold t1
      rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_224) hmwide,
          Int.emod_eq_of_lt (by omega) (by omega)]
    have ht2 : evalInt env M₀ t2 = some (paramInt L 224 .w64 + ((cid.y : ℤ) + 1) * 4) := by
      unfold t2
      rw [evalInt_add64 (bas := .b) ht1 (evalInt_const env M₀ 4),
          show paramInt L 224 .w64 + (cid.y : ℤ) * 4 + 4 = paramInt L 224 .w64 + ((cid.y : ℤ) + 1) * 4 by ring,
          Int.emod_eq_of_lt (by omega) (by omega)]
    have ht3 : evalInt env M₀ t3 = some cu_b := evalInt_initCell ht1 (by omega) hl0
    have hc2 : evalInt env M₀ (.app1 (.initCell .w32) t2) = some cu_b1 := evalInt_initCell ht2 (by omega) hl1
    rw [evalInt_sub32_mod (bas := .s) hc2 ht3, hdiff, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := F.hlq.2; omega)]
    exact ⟨rfl, hseq_le⟩

private theorem eval_t5 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) :
    evalInt env M₀ t5 = some (64 * (cid.x : ℤ)) := by
  unfold t5
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, he.hcx]
  have hb := ctaidX_mul64_lt31 F hcx
  rw [evalInt_shl32_lit (bas := .b) 6 6 (by decide) (by decide) hcx_v,
      show (cid.x : ℤ) * 2 ^ 6 = 64 * (cid.x : ℤ) by ring,
      Int.emod_eq_of_lt hb.1 (by omega)]

private theorem eval_t6 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) :
    evalInt env M₀ t6 = some (if 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) then 1 else 0) := by
  unfold t6
  obtain ⟨ht4, hseq_le⟩ := eval_t4 F he hcy
  have ht5 := eval_t5 F he hcx
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hseq_31 : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) < 2147483648 := by
    have := F.hlq.2; omega
  have hb5_31 : 64 * (cid.x : ℤ) < 2147483648 := by omega
  have hsetp : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w32⟩) t4 t5) =
      some (if (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ≤ 64 * (cid.x : ℤ) then 1 else 0) := by
    rw [evalInt_setp_s32 ht4 ht5]
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hseq_31, toSigned_w32_of_lt hb5_31]
  rw [evalInt_pnot hsetp]
  congr 1; split_ifs <;> omega

private theorem eval_t22_t23_t24_t26_t27_t63 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256) :
    evalInt env M₀ t22 = some (cid.y : ℤ) ∧
    evalInt env M₀ t23 = some (cid.x : ℤ) ∧
    evalInt env M₀ t24 = some (64 * (cid.x : ℤ)) ∧
    evalInt env M₀ t26 = some (64 * (cid.x : ℤ) + (t / 8 : ℕ)) ∧
    evalInt env M₀ t27 = some (cid.z : ℤ) ∧
    evalInt env M₀ t63 = some (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) := by
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hB := F.hB_lt; have hH := F.hH_lt
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy]
  have hcz_v : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcz]
  have ht22 : evalInt env M₀ t22 = some (cid.y : ℤ) := evalInt_cvt_s32_64_nonneg hcy_v (Nat.cast_nonneg _) (by omega)
  have ht23 : evalInt env M₀ t23 = some (cid.x : ℤ) := evalInt_cvt_s32_64_nonneg hcx_v (Nat.cast_nonneg _) (by omega)
  have ht27 : evalInt env M₀ t27 = some (cid.z : ℤ) := evalInt_cvt_s32_64_nonneg hcz_v (Nat.cast_nonneg _) (by omega)
  have ht24 : evalInt env M₀ t24 = some (64 * (cid.x : ℤ)) := by
    unfold t24
    rw [evalInt_mulLo64 (bas := .s) ht23 (evalInt_const env M₀ 64), show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  have ht25 := eval_t25 M₀ he ht
  have ht26 : evalInt env M₀ t26 = some (64 * (cid.x : ℤ) + (t / 8 : ℕ)) := by
    unfold t26
    rw [evalInt_add64 (bas := .s) ht24 ht25, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht63 : evalInt env M₀ t63 = some (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) := by
    unfold t63
    have h32 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 32) t24) = some (32 + 64 * (cid.x : ℤ)) := by
      rw [evalInt_add64 (bas := .s) (evalInt_const env M₀ 32) ht24, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [evalInt_add64 (bas := .s) h32 ht25, show 32 + 64 * (cid.x : ℤ) + ↑(t / 8) = 64 * (cid.x : ℤ) + 32 + ↑(t / 8) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨ht22, ht23, ht24, ht26, ht27, ht63⟩

private theorem holdsIn_write_guards {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (ht : t < 256) :
    (HoldsIn env M₀ t15 ↔ 64 * (cid.x : ℤ) + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ ((t % 8) * 8 : ℕ) < (sz.D : ℤ)) ∧
    (HoldsIn env M₀ t48 ↔ 64 * (cid.x : ℤ) + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ ((t % 8) * 8 + 64 : ℕ) < (sz.D : ℤ)) ∧
    (HoldsIn env M₀ t61 ↔ 64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ ((t % 8) * 8 : ℕ) < (sz.D : ℤ)) ∧
    (HoldsIn env M₀ t65 ↔ 64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ ((t % 8) * 8 + 64 : ℕ) < (sz.D : ℤ)) := by
  obtain ⟨ht4, hseq_le⟩ := eval_t4 F he hcy
  have ht5 := eval_t5 F he hcx
  have ht6 := eval_t6 F he hcx hcy
  have ht10 := eval_t10 M₀ he ht
  have ht13 := eval_t13 M₀ he ht
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hseq_31 : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) < 2 ^ 31 := lt_of_le_of_lt hseq_le F.hlq.2
  have hD_b := F.hD_bounds
  have hD_31 : (sz.D : ℤ) < 2147483648 := by omega
  have hp192 : evalInt env M₀ (.var (.param 192 .w32)) = some (sz.D : ℤ) := by
    rw [← F.h_d]; exact evalInt_env_param he M₀ F.hload_192
  have ht11 : evalInt env M₀ t11 = some (((sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ)) % 2 ^ 32) :=
    evalInt_sub32_mod (bas := .s) ht4 ht5
  have ht13_lt31 : (((t % 8) * 8 : ℕ) : ℤ) < 2147483648 := by omega
  have ht13_64_lt31 : (((t % 8) * 8 : ℕ) : ℤ) + 64 < 2147483648 := by omega
  have ht14 : evalInt env M₀ t14 = some (if ((t % 8) * 8 : ℕ) < (sz.D : ℤ) then 1 else 0) := by
    unfold t14
    have hsp := evalInt_setp_s32 (c := .ge) ht13 hp192
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt ht13_lt31, toSigned_w32_of_lt hD_31] at hsp
    rw [evalInt_pnot hsp]; congr 1; split_ifs <;> omega
  have ht47 : evalInt env M₀ t47 = some (if ((t % 8) * 8 + 64 : ℕ) < (sz.D : ℤ) then 1 else 0) := by
    unfold t47
    have hadd := evalInt_add32_exact (bas := .s) ht13 (evalInt_const env M₀ 64) (by omega) (by omega)
    have hsp := evalInt_setp_s32 (c := .ge) hadd hp192
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt ht13_64_lt31, toSigned_w32_of_lt hD_31] at hsp
    rw [evalInt_pnot hsp]; congr 1; split_ifs <;> omega
  have ht12 : evalInt env M₀ t12 = some (if 64 * (cid.x : ℤ) + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) then 1 else 0) := by
    unfold t12
    have hsp := evalInt_setp_s32 (c := .ge) ht10 ht11
    have hpnot := evalInt_pnot hsp
    rw [evalInt_pbin_and ht6 hpnot]
    congr 1
    by_cases hlt : 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ)
    · have hdm : ((sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ)) % 2 ^ 32 =
          (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by linarith [hseq_31, hb5.1])
      simp only [Cmp.eval, decide_eq_true_eq, hlt, ↓reduceIte, true_and, hdm,
        toSigned_w32_of_lt (by linarith [hseq_31, hb5.1] : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ) < 2147483648),
        toSigned_w32_of_lt (by omega : ((t / 8 : ℕ) : ℤ) < 2147483648)]
      split_ifs <;> omega
    · simp only [hlt, ↓reduceIte, reduceCtorEq, false_and]
      split_ifs <;> omega
  have ht60 : evalInt env M₀ t60 = some (if 64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) then 1 else 0) := by
    unfold t60
    have hadd10 := evalInt_add32_exact (bas := .s) ht10 (evalInt_const env M₀ 32) (by omega) (by omega)
    have hsp := evalInt_setp_s32 (c := .ge) hadd10 ht11
    have hpnot := evalInt_pnot hsp
    rw [evalInt_pbin_and ht6 hpnot]
    congr 1
    by_cases hlt : 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ)
    · have hdm : ((sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ)) % 2 ^ 32 =
          (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by linarith [hseq_31, hb5.1])
      simp only [Cmp.eval, decide_eq_true_eq, hlt, ↓reduceIte, true_and, hdm,
        toSigned_w32_of_lt (by linarith [hseq_31, hb5.1] : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ) < 2147483648),
        toSigned_w32_of_lt (by omega : ((t / 8 : ℕ) : ℤ) + 32 < 2147483648)]
      split_ifs <;> omega
    · simp only [hlt, ↓reduceIte, reduceCtorEq, false_and]
      split_ifs <;> omega
  have h15 := evalInt_pbin_and ht12 ht14
  have h48 := evalInt_pbin_and ht12 ht47
  have h61 := evalInt_pbin_and ht60 ht14
  have h65 := evalInt_pbin_and ht60 ht47
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold t15; rw [holdsIn_iff_evalInt h15]; split_ifs <;> omega
  · unfold t48; rw [holdsIn_iff_evalInt h48]; split_ifs <;> omega
  · unfold t61; rw [holdsIn_iff_evalInt h61]; split_ifs <;> omega
  · unfold t65; rw [holdsIn_iff_evalInt h65]; split_ifs <;> omega

private theorem eval_t18_t19 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcy : cid.y < sz.B) :
    (paramInt L 224 .w64 = 0 → evalInt env M₀ t18 = some 1) ∧
    (paramInt L 224 .w64 ≠ 0 → ∃ cu_b cu_b1 : ℤ,
      MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
      MemRead.intAt? M₀ (paramInt L 224 .w64 + ((cid.y : ℤ) + 1) * 4).toNat .w32 = some cu_b1 ∧
      0 ≤ cu_b ∧ cu_b ≤ cu_b1 ∧ cu_b1 < 2 ^ 31 ∧
      cu_b1 - cu_b = (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧
      evalInt env M₀ t18 = some 0 ∧ evalInt env M₀ t19 = some cu_b) := by
  have ht0 := eval_t0 F he
  constructor
  · intro hcu
    simp only [hcu, ↓reduceIte] at ht0
    have ht17 : evalInt env M₀ t17 = some 4294967295 := by
      unfold t17
      rw [evalInt, evalVal_selp_true (evalVal_of_evalInt ht0)]; rfl
    unfold t18
    rw [evalInt_setp_s32 ht17 (evalInt_const env M₀ 4294967295)]
    decide
  · intro hcu
    simp only [hcu, ↓reduceIte] at ht0
    obtain ⟨hcu_pos, hcu_mem, tq_raw, _, _, _, hall_b⟩ := F.h_cu_nz hcu
    obtain ⟨cu_b, cu_b1, hint0, hl0, hint1, _, hc0, hle, hc1_31, _, hdiff, _⟩ := hall_b ⟨cid.y, hcy⟩
    simp only [Fin.val_mk] at hint0 hl0 hint1
    have hB_lt := F.hB_lt
    have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy]
    have hmwide := evalInt_mulWide_s32 hcy_v (evalInt_const env M₀ 4) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    have ht1 : evalInt env M₀ t1 = some (paramInt L 224 .w64 + (cid.y : ℤ) * 4) := by
      unfold t1
      rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_224) hmwide, Int.emod_eq_of_lt (by omega) (by omega)]
    have ht3 : evalInt env M₀ t3 = some cu_b := evalInt_initCell ht1 (by omega) hl0
    have ht17 : evalInt env M₀ t17 = some cu_b := by
      unfold t17
      rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht0), ← evalInt, ht3]
    have ht18 : evalInt env M₀ t18 = some 0 := by
      unfold t18
      rw [evalInt_setp_s32 ht17 (evalInt_const env M₀ 4294967295)]
      simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : cu_b < 2147483648),
        show toSigned .w32 4294967295 = -1 by decide, show ¬ (cu_b = -1) by omega, ↓reduceIte]
    have ht19 : evalInt env M₀ t19 = some cu_b := evalInt_cvt_u32_u64 ht17 hc0 (by omega)
    exact ⟨cu_b, cu_b1, hint0, hint1, hc0, hle, hc1_31, hdiff, ht18, ht19⟩

private theorem eval_write_addrs {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {batchBase : ℤ}
    (hbatch : (paramInt L 224 .w64 = 0 ∧ batchBase = (cid.y : ℤ) * paramInt L 552 .w64) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        batchBase = cu_b * paramInt L 576 .w64)) :
    let base0 := paramInt L 480 .w64 + (batchBase + (64 * (cid.x : ℤ) + (t / 8 : ℕ)) * paramInt L 576 .w64 + (cid.z : ℤ) * paramInt L 600 .w64 + ((t % 8) * 8 : ℕ)) * 2
    let base1 := paramInt L 480 .w64 + (batchBase + (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) * paramInt L 576 .w64 + (cid.z : ℤ) * paramInt L 600 .w64 + ((t % 8) * 8 : ℕ)) * 2
    evalInt env M₀ t21 = some (base0 % 2 ^ 64) ∧
    evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t21 (.const 8)) = some ((base0 + 8) % 2 ^ 64) ∧
    evalInt env M₀ t49 = some ((base0 + 128) % 2 ^ 64) ∧
    evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t49 (.const 8)) = some ((base0 + 136) % 2 ^ 64) ∧
    evalInt env M₀ t62 = some (base1 % 2 ^ 64) ∧
    evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t62 (.const 8)) = some ((base1 + 8) % 2 ^ 64) ∧
    evalInt env M₀ t66 = some ((base1 + 128) % 2 ^ 64) ∧
    evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t66 (.const 8)) = some ((base1 + 136) % 2 ^ 64) := by
  dsimp only
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hB := F.hB_lt; have hH := F.hH_lt
  have ht5 := eval_t5 F he hcx
  have ht16 : evalInt env M₀ t16 = some (64 * (cid.x : ℤ)) := evalInt_cvt_s32_64_nonneg ht5 hb5.1 hb5.2
  have ht13 := eval_t13 M₀ he ht
  have ht13_64 : evalInt env M₀ (.app1 (.cvt true .w32 true .w64 .w64) t13) = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_cvt_s32_64_nonneg ht13 (Nat.cast_nonneg _) (by omega)
  have ht9 := eval_t9 M₀ he ht
  have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy]
  have hcz_v : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcz]
  have hcy_64 : evalInt env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY))) = some (cid.y : ℤ) :=
    evalInt_cvt_s32_64_nonneg hcy_v (Nat.cast_nonneg _) (by omega)
  have hcz_64 : evalInt env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ))) = some (cid.z : ℤ) :=
    evalInt_cvt_s32_64_nonneg hcz_v (Nat.cast_nonneg _) (by omega)
  have hp480 := evalInt_env_param he M₀ F.hload_480
  have hp552 := evalInt_env_param he M₀ F.hload_552
  have hp576 := evalInt_env_param he M₀ F.hload_576
  have hp600 := evalInt_env_param he M₀ F.hload_600
  have hsel_batch : evalInt env M₀ (.app3 .selp t18
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 552 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY))))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 576 .w64)) t19)) = some (batchBase % 2 ^ 64) := by
    obtain ⟨h18_z, h18_nz⟩ := eval_t18_t19 F he hcy
    rcases hbatch with ⟨hcu, rfl⟩ | ⟨cu_b, hcu, _, _, hint0, rfl⟩
    · rw [evalInt, evalVal_selp_true (evalVal_of_evalInt (h18_z hcu)), ← evalInt,
          evalInt_mulLo64 (bas := .s) hp552 hcy_64, mul_comm]
    · obtain ⟨cu_b', _, hint0', _, _, _, _, _, ht18, ht19⟩ := h18_nz hcu
      rw [hint0] at hint0'; injection hint0' with hceq; subst hceq
      rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht18), ← evalInt,
          evalInt_mulLo64 (bas := .s) hp576 ht19, mul_comm]
  have ht20 : evalInt env M₀ t20 = some ((paramInt L 576 .w64 * (64 * (cid.x : ℤ)) + ((t % 8) * 8 : ℕ) + batchBase + paramInt L 600 .w64 * (cid.z : ℤ)) % 2 ^ 64) := by
    unfold t20
    have hm1 := evalInt_mulLo64 (bas := .s) hp576 ht16
    have ha1 := evalInt_add64 (bas := .s) hm1 ht13_64
    have ha2 := evalInt_add64 (bas := .s) ha1 hsel_batch
    have hm2 := evalInt_mulLo64 (bas := .s) hp600 hcz_64
    rw [evalInt_add64 (bas := .s) ha2 hm2]
    congr 1
    simp only [Int.emod_add_emod, Int.add_emod_emod]
  let base0 := paramInt L 480 .w64 + (batchBase + (64 * (cid.x : ℤ) + (t / 8 : ℕ)) * paramInt L 576 .w64 + (cid.z : ℤ) * paramInt L 600 .w64 + ((t % 8) * 8 : ℕ)) * 2
  let base1 := paramInt L 480 .w64 + (batchBase + (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) * paramInt L 576 .w64 + (cid.z : ℤ) * paramInt L 600 .w64 + ((t % 8) * 8 : ℕ)) * 2
  have ht21 : evalInt env M₀ t21 = some (base0 % 2 ^ 64) := by
    unfold t21
    have hm9 := evalInt_mulLo64 (bas := .s) hp576 ht9
    have ha := evalInt_add64 (bas := .s) ht20 hm9
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 (by decide) (by decide) ha
    rw [evalInt_add64 (bas := .s) hp480 hsh]
    congr 1
    simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left, base0]
    congr 1; ring
  have ht62 : evalInt env M₀ t62 = some (base1 % 2 ^ 64) := by
    unfold t62
    have ha9 := evalInt_add64 (bas := .s) ht9 (evalInt_const env M₀ 32)
    have hm9 := evalInt_mulLo64 (bas := .s) ha9 hp576
    have ha := evalInt_add64 (bas := .s) ht20 hm9
    have hsh := evalInt_shl64_lit (bas := .b) 1 1 (by decide) (by decide) ha
    rw [evalInt_add64 (bas := .s) hp480 hsh]
    congr 1
    simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left, base1]
    congr 1; ring
  have ht21_8 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t21 (.const 8)) = some ((base0 + 8) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) ht21 (evalInt_const env M₀ 8), Int.emod_add_emod]
  have ht49 : evalInt env M₀ t49 = some ((base0 + 128) % 2 ^ 64) := by
    unfold t49; rw [evalInt_add64 (bas := .b) ht21 (evalInt_const env M₀ 128), Int.emod_add_emod]
  have ht49_8 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t49 (.const 8)) = some ((base0 + 136) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) ht49 (evalInt_const env M₀ 8), Int.emod_add_emod, add_assoc]; norm_num
  have ht62_8 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t62 (.const 8)) = some ((base1 + 8) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) ht62 (evalInt_const env M₀ 8), Int.emod_add_emod]
  have ht66 : evalInt env M₀ t66 = some ((base1 + 128) % 2 ^ 64) := by
    unfold t66; rw [evalInt_add64 (bas := .b) ht62 (evalInt_const env M₀ 128), Int.emod_add_emod]
  have ht66_8 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t66 (.const 8)) = some ((base1 + 136) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) ht66 (evalInt_const env M₀ 8), Int.emod_add_emod, add_assoc]; norm_num
  exact ⟨ht21, ht21_8, ht49, ht49_8, ht62, ht62_8, ht66, ht66_8⟩

/-! ## 5. Proof of `cuts_hold` -/

private theorem holdsIn_t342 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) :
    HoldsIn env M₀ t342 ↔ 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) := by
  unfold t342
  have ht6 := eval_t6 F he hcx hcy
  have hp648 : evalInt env M₀ (.var (.param 648 .w32)) = some (sz.Nsplit : ℤ) := by
    rw [← F.h_nsplits]; exact evalInt_env_param he M₀ F.hload_648
  have hN := F.hNsplit
  have hlt1 : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) (.var (.param 648 .w32)) (.const 1)) = some 0 := by
    rw [evalInt_setp_lt_s32 hp648 (evalInt_const env M₀ 1),
        toSigned_w32_of_lt (by omega : (sz.Nsplit : ℤ) < 2147483648),
        show toSigned .w32 1 = 1 by decide]
    congr 1; split_ifs <;> omega
  have hpnot := evalInt_pnot hlt1
  have hand := evalInt_pbin_and ht6 hpnot
  rw [holdsIn_iff_evalInt hand]
  split_ifs <;> omega

private theorem cta_tile_le_lqrnd {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cx : Nat} {b : Fin sz.B} (hguard : 64 * (cx : ℤ) < (sz.seqlen_q b : ℤ)) :
    64 * (cx : ℤ) + 64 ≤ paramInt L 196 .w32 := by
  have hseq_le : (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32 := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · rw [(F.h_cu_zero hcu).2.2.1 b]
    · obtain ⟨_, _, _, _, _, _, hall⟩ := F.h_cu_nz hcu
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hle⟩ := hall b
      exact hle
  have hlqr := F.hlqrnd.1
  omega

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hM _ hpre _ cl hcl
  have hntid_eq := summary_ntid
  rw [summary_eq] at hcl
  simp only [List.mem_singleton] at hcl
  subst hcl
  intro cid t hg hruns
  rw [hntid_eq] at hg
  obtain ⟨hcx, hcy_raw, hcz_raw, ht⟩ := hg
  have F := launch_pre_facts hL hM hpre (lq_pos_of_nctaid_pos hL hpre (by omega))
  have hcy : cid.y < sz.B := F.hgy ▸ hcy_raw
  have hcz : cid.z < sz.H := F.hgz ▸ hcz_raw
  let env := cutThreadEnv cuts L cid t
  have he : EnvAgrees L cid t env := envAgrees_cutThreadEnv cuts L cid t
  have htile_lt : 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) := (holdsIn_t342 F he hcx hcy).mp hruns
  have htile_rnd := cta_tile_le_lqrnd F htile_lt
  constructor
  · intro hv; exact Bool.noConfusion hv
  · intro h hh
    simp only [List.mem_singleton] at hh
    subst hh
    have hb5 := ctaidX_mul64_lt31 F hcx
    have hB := F.hB_lt; have hH := F.hH_lt; have hN := F.hNsplit; have hlqr := F.hlqrnd
    have hlqr_nn : 0 ≤ paramInt L 196 .w32 := le_of_lt hlqr.2.1
    have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := rfl
    have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := rfl
    have hcz_v : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := rfl
    have htid_v : evalInt env M₀ (.var .tid) = some (t : ℤ) := rfl
    have ht448 : evalInt env M₀ t448 = some (paramInt L 196 .w32) :=
      evalInt_cvt_s32_64_nonneg (evalInt_env_param he M₀ F.hload_196) hlqr_nn hlqr.2.2
    have hp96 : evalInt env M₀ (.var (.param 96 .w32)) = some (sz.H : ℤ) := by
      rw [← F.h_h]; exact evalInt_env_param he M₀ F.hload_96
    have hp204 : evalInt env M₀ (.var (.param 204 .w32)) = some 128 := by
      rw [← F.h_drnd]; exact evalInt_env_param he M₀ F.hload_204
    have hp648 : evalInt env M₀ (.var (.param 648 .w32)) = some (sz.Nsplit : ℤ) := by
      rw [← F.h_nsplits]; exact evalInt_env_param he M₀ F.hload_648
    have hp176 : evalInt env M₀ (.var (.param 176 .w32)) = some (sz.B : ℤ) := by
      rw [← F.h_b]; exact evalInt_env_param he M₀ F.hload_176
    have ht345 : evalInt env M₀ t345 = some (sz.H : ℤ) :=
      evalInt_cvt_s32_64_nonneg hp96 (Nat.cast_nonneg _) (by omega)
    have ht346 : evalInt env M₀ t346 = some 128 :=
      evalInt_cvt_s32_64_nonneg hp204 (by decide) (by decide)
    have ht358 : evalInt env M₀ t358 = some (sz.Nsplit : ℤ) :=
      evalInt_cvt_s32_64_nonneg hp648 (Nat.cast_nonneg _) (by omega)
    have hb_cvt : evalInt env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 176 .w32))) = some (sz.B : ℤ) :=
      evalInt_cvt_s32_64_nonneg hp176 (Nat.cast_nonneg _) (by omega)
    have ht459 : evalInt env M₀ t459 = some (paramInt L 640 .w64) :=
      evalInt_cvt_w64_id (evalInt_env_param he M₀ F.hload_640) F.hs_dqa_s_fit.1 F.hs_dqa_s_fit.2
    -- Stepwise DAG evaluation of t449..t460 (O(1) size per step, zero tree blowup)
    have ht449 : evalInt env M₀ t449 = some (64 * (cid.x : ℤ)) :=
      evalInt_zbin_mul (evalInt_const env M₀ 64) hcx_v
    have ht450 : evalInt env M₀ t450 = some ((1 * (cid.y : ℤ)) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + 64) :=
      evalInt_zbin_add (evalInt_zbin_add (evalInt_zbin_mul (evalInt_zbin_mul (evalInt_const env M₀ 1) hcy_v) ht448) ht449) (evalInt_const env M₀ 64)
    have ht451 : evalInt env M₀ t451 = some ((1 * (sz.B : ℤ)) * paramInt L 196 .w32) :=
      evalInt_zbin_mul (evalInt_zbin_mul (evalInt_const env M₀ 1) hb_cvt) ht448
    have ht452 : evalInt env M₀ t452 = some (1 * (sz.H : ℤ)) :=
      evalInt_zbin_mul (evalInt_const env M₀ 1) ht345
    have ht453 : evalInt env M₀ t453 = some ((1 * (sz.H : ℤ)) * ((1 * (cid.y : ℤ)) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + 64)) :=
      evalInt_zbin_mul ht452 ht450
    have ht454 : evalInt env M₀ t454 = some ((1 * (sz.H : ℤ)) * ((1 * (sz.B : ℤ)) * paramInt L 196 .w32)) :=
      evalInt_zbin_mul ht452 ht451
    have ht455 : evalInt env M₀ t455 = some (1 * 128) :=
      evalInt_zbin_mul (evalInt_const env M₀ 1) ht346
    have ht456 : evalInt env M₀ t456 = some ((1 * 128) * ((1 * (sz.H : ℤ)) * ((1 * (sz.B : ℤ)) * paramInt L 196 .w32))) :=
      evalInt_zbin_mul ht455 ht454
    have ht457 : evalInt env M₀ t457 = some ((1 * (sz.H : ℤ)) * 128) :=
      evalInt_zbin_mul ht452 ht346
    have ht458 : evalInt env M₀ t458 = some ((t / 32 : ℕ) : ℤ) := by
      unfold t458
      rw [evalInt_zbin_tdiv 32 htid_v (Nat.cast_nonneg t) (by decide)]
      exact_mod_cast rfl
    have ht_tmod32 : evalInt env M₀ (.app2 (.zbin .tmod .int) (.var .tid) (.const 32)) = some ((t % 32 : ℕ) : ℤ) := by
      rw [evalInt_zbin_tmod 32 htid_v (Nat.cast_nonneg t) (by decide)]
      exact_mod_cast rfl
    have ht460 : evalInt env M₀ t460 = some (1 * (sz.Nsplit : ℤ)) :=
      evalInt_zbin_mul (evalInt_const env M₀ 1) ht358
    have ht_div_le7 : ((t / 32 : ℕ) : ℤ) ≤ 7 := by omega
    have ht_mod_lt32 : ((t % 32 : ℕ) : ℤ) < 32 := by omega
    have hc1_le : (1 * (cid.y : ℤ)) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + 64 ≤ (1 * (sz.B : ℤ)) * paramInt L 196 .w32 := by
      have hcy1 : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by omega
      nlinarith
    have hc2_le : (1 * (sz.H : ℤ)) * ((1 * (cid.y : ℤ)) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + 64) ≤
        (1 * (sz.H : ℤ)) * ((1 * (sz.B : ℤ)) * paramInt L 196 .w32) :=
      mul_le_mul_of_nonneg_left hc1_le (by have : (0 : ℤ) ≤ sz.H := Nat.cast_nonneg _; omega)
    have hc1 := evalInt_zcmp_le ht450 ht451 hc1_le
    have hc2 := evalInt_zcmp_le ht453 ht454 hc2_le
    have hc3 := evalInt_zcmp_le (evalInt_zbin_mul ht455 ht453) ht456 (by linarith)
    have hc4 := evalInt_zcmp_le
      (evalInt_zbin_mul (evalInt_zbin_mul (evalInt_const env M₀ 1) (evalInt_zbin_add hcz_v (evalInt_const env M₀ 1))) ht346)
      ht457 (by omega)
    have hc5 := evalInt_zcmp_le
      (evalInt_zbin_mul (evalInt_zbin_mul (evalInt_const env M₀ 1) (evalInt_zbin_add ht458 (evalInt_const env M₀ 1))) ht457)
      (evalInt_zbin_mul (evalInt_const env M₀ 8) ht457)
      (mul_le_mul_of_nonneg_right (by omega) (by have : (0 : ℤ) ≤ sz.H := Nat.cast_nonneg _; omega))
    have hc6 := evalInt_zcmp_lt ht449 (evalInt_const env M₀ 2147483648) hb5.2
    have hc7 := evalInt_zcmp_lt (evalInt_zbin_mul ht455 hcz_v) (evalInt_const env M₀ 2147483648) (by omega)
    have hc8 := evalInt_zcmp_lt (evalInt_zbin_add (evalInt_zbin_mul ht457 ht458) ht_tmod32) (evalInt_const env M₀ 2147483648)
      (by have : (0 : ℤ) ≤ sz.H := Nat.cast_nonneg _; have : (0 : ℤ) ≤ (t / 32 : ℕ) := Nat.cast_nonneg _; nlinarith)
    have hc9 : evalInt env M₀ (.app2 (.pbin .or)
        (.app1 .pnot (.app2 (.zcmp .eq) (.var (.param 224 .w64)) (.const 0)))
        (.app2 (.pbin .and)
          (.app2 (.zcmp .le) t459 t456)
          (.app2 (.zcmp .le) (.app2 (.zbin .mul .int) t460 t459) (.app2 (.zbin .mul .int) t460 t456)))) = some 1 := by
      have hp224 := evalInt_env_param he M₀ F.hload_224
      have hzeq := evalInt_pnot (evalInt_zcmp_eq hp224 (evalInt_const env M₀ 0))
      by_cases hcu : paramInt L 224 .w64 = 0
      · simp only [hcu, ↓reduceIte] at hzeq
        obtain ⟨_, _, _, hsplit, _⟩ := F.h_cu_zero hcu
        have hs_le : paramInt L 640 .w64 ≤ (1 * 128) * ((1 * (sz.H : ℤ)) * ((1 * (sz.B : ℤ)) * paramInt L 196 .w32)) := by
          rcases hsplit with heq | ⟨_, h0⟩
          · rw [heq]; linarith
          · rw [h0]; have : (0 : ℤ) ≤ sz.H := Nat.cast_nonneg _; have : (0 : ℤ) ≤ sz.B := Nat.cast_nonneg _; positivity
        have hns_le : (1 * (sz.Nsplit : ℤ)) * paramInt L 640 .w64 ≤
            (1 * (sz.Nsplit : ℤ)) * ((1 * 128) * ((1 * (sz.H : ℤ)) * ((1 * (sz.B : ℤ)) * paramInt L 196 .w32))) :=
          mul_le_mul_of_nonneg_left hs_le (by omega)
        have hr1 := evalInt_zcmp_le ht459 ht456 hs_le
        have hr2 := evalInt_zcmp_le (evalInt_zbin_mul ht460 ht459) (evalInt_zbin_mul ht460 ht456) hns_le
        have hrand := evalInt_pbin_and hr1 hr2
        rw [evalInt_pbin_or hzeq hrand]; rfl
      · simp only [hcu, ↓reduceIte] at hzeq
        have hvr1 := evalInt_zcmp_any (c := .le) ht459 ht456
        have hvr2 := evalInt_zcmp_any (c := .le) (evalInt_zbin_mul ht460 ht459) (evalInt_zbin_mul ht460 ht456)
        have hrand := evalInt_pbin_and hvr1 hvr2
        rw [evalInt_pbin_or hzeq hrand]
        simp
    have ha12 := evalInt_pbin_and hc1 hc2
    have ha13 := evalInt_pbin_and ha12 hc3
    have ha14 := evalInt_pbin_and ha13 hc4
    have ha15 := evalInt_pbin_and ha14 hc5
    have ha16 := evalInt_pbin_and ha15 hc6
    have ha17 := evalInt_pbin_and ha16 hc7
    have ha18 := evalInt_pbin_and ha17 hc8
    have ha19 := evalInt_pbin_and ha18 hc9
    exact (holdsIn_iff_evalInt ha19).mpr rfl

/-! ## 6. Proof of `writes_land`, `one_writer`, and `output_places` -/

private theorem write_lands_helper {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) (cuts : CutVal) (w : WriteEventSummary)
    (hloop : w.loop = none) (hview : w.elem.view = 0) (hspan : w.span = 4) (hbytes : w.bytes = 8)
    (ri : Nat) (_hri : ri = 0 ∨ ri = 1)
    (colOff : Nat) (hcolOff : colOff = 0 ∨ colOff = 4 ∨ colOff = 64 ∨ colOff = 68)
    (hguard : ∀ cid t (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (ht : t < 256),
      HoldsIn (cutIterEnv cuts L cid t w.loop 0) M₀ w.guard →
      64 * (cid.x : ℤ) + 32 * (ri : ℤ) + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧
      ((t % 8) * 8 + colOff : ℕ) + 4 ≤ sz.D)
    (hidx : ∀ cid t (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256),
      w.elem.indicesAt (cutIterEnv cuts L cid t w.loop 0) M₀ =
        some [(cid.y : ℤ), 64 * (cid.x : ℤ) + 32 * (ri : ℤ) + (t / 8 : ℕ), (cid.z : ℤ), (((t % 8) * 8 + colOff : ℕ) : ℤ)])
    (haddr : ∀ cid t (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256) (batchBase : ℤ),
      ((paramInt L 224 .w64 = 0 ∧ batchBase = (cid.y : ℤ) * paramInt L 552 .w64) ∨
        (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
          MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
          batchBase = cu_b * paramInt L 576 .w64)) →
      evalInt (cutIterEnv cuts L cid t w.loop 0) M₀ w.addr =
        some ((paramInt L 480 .w64 + (batchBase + (64 * (cid.x : ℤ) + 32 * (ri : ℤ) + (t / 8 : ℕ)) * paramInt L 576 .w64 +
          (cid.z : ℤ) * paramInt L 600 .w64 + ((t % 8) * 8 + colOff : ℕ)) * 2) % 2 ^ 64)) :
    summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  intro cid t hg
  rw [summary_ntid] at hg
  obtain ⟨hcx, hcy_raw, hcz_raw, ht⟩ := hg
  have hcy : cid.y < sz.B := F.hgy ▸ hcy_raw
  have hcz : cid.z < sz.H := F.hgz ▸ hcz_raw
  have hcol_mod4 : (colOff : ℤ) % 4 = 0 := by rcases hcolOff with rfl | rfl | rfl | rfl <;> decide
  refine ⟨by rw [hloop]; trivial, ?_⟩
  intro iter hiter hgd layout hlay
  have hiter0 : iter = 0 := by simpa [hloop, LoopSummary.InIteration] using hiter
  subst hiter0
  obtain ⟨hrow_lt, hcol_le⟩ := hguard cid t hcx hcy ht hgd
  obtain ⟨view, hv0, f_layout, hfl, hinShape, heval_dq⟩ := eval_dq_view F hlay
  refine ⟨view, hview ▸ hv0, f_layout, hfl, _, hidx cid t hcx hcy hcz ht, ?_⟩
  by_cases hcu : paramInt L 224 .w64 = 0
  · refine ⟨_, haddr cid t hcx hcy hcz ht ((cid.y : ℤ) * paramInt L 552 .w64) (Or.inl ⟨hcu, rfl⟩),
      by omega, by rw [hbytes]; decide, Or.inl ?_⟩
    intro k hk
    rw [hspan] at hk
    simp only [bumpLast]
    refine ⟨?_, ?_⟩
    · rw [hinShape]
      refine ⟨⟨Nat.cast_nonneg _, by exact_mod_cast hcy⟩, ⟨by omega, ?_⟩, ⟨Nat.cast_nonneg _, by exact_mod_cast hcz⟩, ⟨by omega, by omega⟩⟩
      simpa using hrow_lt
    · intro e he
      have hev := (heval_dq e (cid.y : ℤ) (64 * (cid.x : ℤ) + 32 * (ri : ℤ) + (t / 8 : ℕ)) (cid.z : ℤ)
        ((((t % 8) * 8 + colOff : ℕ) : ℤ) + k) he).1 hcu
      refine ⟨_, .float .bf16, .w16, hev, rfl, by simp only [hspan, hbytes, Width.bytes], ?_, Or.inr ?_⟩
      · congr 1; simp only [Width.bytes]; ring
      · simp only [hbytes, Width.bytes]; push_cast
        exact dq_addr_mod8 F.hp_dq.2.2 F.hs_dq_b.2.2 F.hs_dq_r.2.2 F.hs_dq_h.2.2 hcol_mod4
  · obtain ⟨_, _, _, _, _, _, hall_b⟩ := F.h_cu_nz hcu
    obtain ⟨cu_b, cu_b1, hint0, _, _, _, hc0, hle_cu, hc1_31, _, _, _⟩ := hall_b ⟨cid.y, hcy⟩
    simp only [Fin.val_mk] at hint0
    have hcu_31 : cu_b < 2 ^ 31 := by omega
    refine ⟨_, haddr cid t hcx hcy hcz ht (cu_b * paramInt L 576 .w64) (Or.inr ⟨cu_b, hcu, hc0, hcu_31, hint0, rfl⟩),
      by omega, by rw [hbytes]; decide, Or.inl ?_⟩
    intro k hk
    rw [hspan] at hk
    simp only [bumpLast]
    refine ⟨?_, ?_⟩
    · rw [hinShape]
      refine ⟨⟨Nat.cast_nonneg _, by exact_mod_cast hcy⟩, ⟨by omega, ?_⟩, ⟨Nat.cast_nonneg _, by exact_mod_cast hcz⟩, ⟨by omega, by omega⟩⟩
      simpa using hrow_lt
    · intro e he
      have hev := (heval_dq e (cid.y : ℤ) (64 * (cid.x : ℤ) + 32 * (ri : ℤ) + (t / 8 : ℕ)) (cid.z : ℤ)
        ((((t % 8) * 8 + colOff : ℕ) : ℤ) + k) he).2 cu_b hcu hc0 hcu_31 hint0
      refine ⟨_, .float .bf16, .w16, hev, rfl, by simp only [hspan, hbytes, Width.bytes], ?_, Or.inr ?_⟩
      · congr 1; simp only [Width.bytes]; ring
      · simp only [hbytes, Width.bytes]; push_cast
        exact dq_addr_mod8 F.hp_dq.2.2 F.hs_dq_r.2.2 F.hs_dq_r.2.2 F.hs_dq_h.2.2 hcol_mod4

theorem writes_land : summary.WritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hM _ hpre _ w hw
  by_cases hnx : 0 < L.nctaid.x
  swap
  · intro cid t hgrid; exact absurd hgrid.1 (by omega)
  have F := launch_pre_facts hL hM hpre (lq_pos_of_nctaid_pos hL hpre hnx)
  have hD_mod8 := F.hD_bounds.2.2
  have hw_cases : w ∈ summary.writes := hw
  rw [summary_eq] at hw_cases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_cases
  rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine write_lands_helper F cuts _ rfl rfl rfl rfl 0 (Or.inl rfl) 0 (Or.inl rfl) ?_ ?_ ?_
    · intro cid t hcx hcy ht hgd
      obtain ⟨hr, hc⟩ := (holdsIn_write_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).1.mp hgd
      exact ⟨by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht
      have he := envAgrees_cutIterEnv cuts L cid t none 0
      obtain ⟨ht22, _, _, ht26, ht27, _⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz ht
      simpa using indicesAt_4_eq (v := 0) ht22 ht26 ht27 (eval_t28 M₀ he ht)
    · intro cid t hcx hcy hcz ht bb hbb
      simpa using (eval_write_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hbb).1
  · refine write_lands_helper F cuts _ rfl rfl rfl rfl 0 (Or.inl rfl) 4 (Or.inr (Or.inl rfl)) ?_ ?_ ?_
    · intro cid t hcx hcy ht hgd
      obtain ⟨hr, hc⟩ := (holdsIn_write_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).1.mp hgd
      exact ⟨by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht
      have he := envAgrees_cutIterEnv cuts L cid t none 0
      obtain ⟨ht22, _, _, ht26, ht27, _⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz ht
      simpa using indicesAt_4_eq (v := 0) ht22 ht26 ht27 (eval_t42 M₀ he ht)
    · intro cid t hcx hcy hcz ht bb hbb
      have ha := (eval_write_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hbb).2.1
      rw [ha]; congr 1; congr 1; push_cast; ring
  · refine write_lands_helper F cuts _ rfl rfl rfl rfl 0 (Or.inl rfl) 64 (Or.inr (Or.inr (Or.inl rfl))) ?_ ?_ ?_
    · intro cid t hcx hcy ht hgd
      obtain ⟨hr, hc⟩ := (holdsIn_write_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.1.mp hgd
      exact ⟨by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht
      have he := envAgrees_cutIterEnv cuts L cid t none 0
      obtain ⟨ht22, _, _, ht26, ht27, _⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz ht
      simpa using indicesAt_4_eq (v := 0) ht22 ht26 ht27 (eval_t50 M₀ he ht)
    · intro cid t hcx hcy hcz ht bb hbb
      have ha := (eval_write_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hbb).2.2.1
      rw [ha]; congr 1; congr 1; push_cast; ring
  · refine write_lands_helper F cuts _ rfl rfl rfl rfl 0 (Or.inl rfl) 68 (Or.inr (Or.inr (Or.inr rfl))) ?_ ?_ ?_
    · intro cid t hcx hcy ht hgd
      obtain ⟨hr, hc⟩ := (holdsIn_write_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.1.mp hgd
      exact ⟨by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht
      have he := envAgrees_cutIterEnv cuts L cid t none 0
      obtain ⟨ht22, _, _, ht26, ht27, _⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz ht
      simpa using indicesAt_4_eq (v := 0) ht22 ht26 ht27 (eval_t55 M₀ he ht)
    · intro cid t hcx hcy hcz ht bb hbb
      have ha := (eval_write_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hbb).2.2.2.1
      rw [ha]; congr 1; congr 1; push_cast; ring
  · refine write_lands_helper F cuts _ rfl rfl rfl rfl 1 (Or.inr rfl) 0 (Or.inl rfl) ?_ ?_ ?_
    · intro cid t hcx hcy ht hgd
      obtain ⟨hr, hc⟩ := (holdsIn_write_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.1.mp hgd
      exact ⟨by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht
      have he := envAgrees_cutIterEnv cuts L cid t none 0
      obtain ⟨ht22, _, _, _, ht27, ht63⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz ht
      exact indicesAt_4_eq (v := 0) ht22 ht63 ht27 (eval_t28 M₀ he ht)
    · intro cid t hcx hcy hcz ht bb hbb
      simpa using (eval_write_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hbb).2.2.2.2.1
  · refine write_lands_helper F cuts _ rfl rfl rfl rfl 1 (Or.inr rfl) 4 (Or.inr (Or.inl rfl)) ?_ ?_ ?_
    · intro cid t hcx hcy ht hgd
      obtain ⟨hr, hc⟩ := (holdsIn_write_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.1.mp hgd
      exact ⟨by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht
      have he := envAgrees_cutIterEnv cuts L cid t none 0
      obtain ⟨ht22, _, _, _, ht27, ht63⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz ht
      exact indicesAt_4_eq (v := 0) ht22 ht63 ht27 (eval_t42 M₀ he ht)
    · intro cid t hcx hcy hcz ht bb hbb
      have ha := (eval_write_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hbb).2.2.2.2.2.1
      rw [ha]; congr 1; congr 1; push_cast; ring
  · refine write_lands_helper F cuts _ rfl rfl rfl rfl 1 (Or.inr rfl) 64 (Or.inr (Or.inr (Or.inl rfl))) ?_ ?_ ?_
    · intro cid t hcx hcy ht hgd
      obtain ⟨hr, hc⟩ := (holdsIn_write_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.mp hgd
      exact ⟨by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht
      have he := envAgrees_cutIterEnv cuts L cid t none 0
      obtain ⟨ht22, _, _, _, ht27, ht63⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz ht
      exact indicesAt_4_eq (v := 0) ht22 ht63 ht27 (eval_t50 M₀ he ht)
    · intro cid t hcx hcy hcz ht bb hbb
      have ha := (eval_write_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hbb).2.2.2.2.2.2.1
      rw [ha]; congr 1; congr 1; push_cast; ring
  · refine write_lands_helper F cuts _ rfl rfl rfl rfl 1 (Or.inr rfl) 68 (Or.inr (Or.inr (Or.inr rfl))) ?_ ?_ ?_
    · intro cid t hcx hcy ht hgd
      obtain ⟨hr, hc⟩ := (holdsIn_write_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.mp hgd
      exact ⟨by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht
      have he := envAgrees_cutIterEnv cuts L cid t none 0
      obtain ⟨ht22, _, _, _, ht27, ht63⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz ht
      exact indicesAt_4_eq (v := 0) ht22 ht63 ht27 (eval_t55 M₀ he ht)
    · intro cid t hcx hcy hcz ht bb hbb
      have ha := (eval_write_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hbb).2.2.2.2.2.2.2
      rw [ha]; congr 1; congr 1; push_cast; ring

private theorem indicesAt_four {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b c d : SymTerm} {idx : List ℤ} {vd : ℤ}
    (hd : evalInt env M₀ d = some vd)
    (h : (ViewElem.mk 0 [a, b, c, d]).indicesAt env M₀ = some idx) :
    idx ≠ [] ∧ idx.getLastD 0 = vd := by
  cases ha : evalInt env M₀ a
  · simp [ViewElem.indicesAt, ha] at h
  · rename_i za
    cases hb : evalInt env M₀ b
    · simp [ViewElem.indicesAt, ha, hb] at h
    · rename_i zb
      cases hc : evalInt env M₀ c
      · simp [ViewElem.indicesAt, ha, hb, hc] at h
      · rename_i zc
        rw [indicesAt_4_eq ha hb hc hd, Option.some.injEq] at h
        subst h
        exact ⟨List.cons_ne_nil _ _, rfl⟩

private theorem write_aligned_run {w : WriteEventSummary} (hw : w ∈ summary.writes) :
    w.span = 4 ∧ w.bytes = 8 ∧
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) (cid : Dim3) (t iter : Nat) (idx : List ℤ),
      InGrid L summary.ntid cid t → summary.CutValSatisfies L M₀ cuts →
      LoopSummary.InIteration w.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter →
      HoldsIn (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ w.guard →
      w.elem.indicesAt (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ = some idx →
      idx ≠ [] ∧ (4 : ℤ) ∣ idx.getLastD 0 := by
  have hntid_eq := summary_ntid
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx => ?_⟩
    obtain ⟨hne, hl⟩ := indicesAt_four (eval_t28 M₀ (envAgrees_cutIterEnv cuts L cid t none iter) (hntid_eq ▸ hg).2.2.2) hidx
    exact ⟨hne, by rw [hl]; omega⟩
  · refine ⟨rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx => ?_⟩
    obtain ⟨hne, hl⟩ := indicesAt_four (eval_t42 M₀ (envAgrees_cutIterEnv cuts L cid t none iter) (hntid_eq ▸ hg).2.2.2) hidx
    exact ⟨hne, by rw [hl]; omega⟩
  · refine ⟨rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx => ?_⟩
    obtain ⟨hne, hl⟩ := indicesAt_four (eval_t50 M₀ (envAgrees_cutIterEnv cuts L cid t none iter) (hntid_eq ▸ hg).2.2.2) hidx
    exact ⟨hne, by rw [hl]; omega⟩
  · refine ⟨rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx => ?_⟩
    obtain ⟨hne, hl⟩ := indicesAt_four (eval_t55 M₀ (envAgrees_cutIterEnv cuts L cid t none iter) (hntid_eq ▸ hg).2.2.2) hidx
    exact ⟨hne, by rw [hl]; omega⟩
  · refine ⟨rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx => ?_⟩
    obtain ⟨hne, hl⟩ := indicesAt_four (eval_t28 M₀ (envAgrees_cutIterEnv cuts L cid t none iter) (hntid_eq ▸ hg).2.2.2) hidx
    exact ⟨hne, by rw [hl]; omega⟩
  · refine ⟨rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx => ?_⟩
    obtain ⟨hne, hl⟩ := indicesAt_four (eval_t42 M₀ (envAgrees_cutIterEnv cuts L cid t none iter) (hntid_eq ▸ hg).2.2.2) hidx
    exact ⟨hne, by rw [hl]; omega⟩
  · refine ⟨rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx => ?_⟩
    obtain ⟨hne, hl⟩ := indicesAt_four (eval_t50 M₀ (envAgrees_cutIterEnv cuts L cid t none iter) (hntid_eq ▸ hg).2.2.2) hidx
    exact ⟨hne, by rw [hl]; omega⟩
  · refine ⟨rfl, rfl, fun L M₀ cuts cid t iter idx hg _ _ _ hidx => ?_⟩
    obtain ⟨hne, hl⟩ := indicesAt_four (eval_t55 M₀ (envAgrees_cutIterEnv cuts L cid t none iter) (hntid_eq ▸ hg).2.2.2) hidx
    exact ⟨hne, by rw [hl]; omega⟩

theorem write_nopad {w : WriteEventSummary} (hw : w ∈ summary.writes) :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ (cid : Dim3) (t iter : Nat), InGrid L summary.ntid cid t →
      LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard →
      ∀ idx, w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx →
      ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  intro L M₀ sz _ _ cuts hL hM _ hpre _ layout hlay o ho cid t iter hg _ hgd idx hidx
  have F := launch_pre_facts hL hM hpre (lq_pos_of_nctaid_pos hL hpre (by exact lt_of_le_of_lt (Nat.zero_le _) hg.1))
  have hD_mod8 := F.hD_bounds.2.2
  rw [summary_ntid] at hg
  obtain ⟨hcx, hcy_raw, hcz_raw, ht⟩ := hg
  have hcy : cid.y < sz.B := F.hgy ▸ hcy_raw
  have hcz : cid.z < sz.H := F.hgz ▸ hcz_raw
  obtain ⟨view, hv0, _, _, hinShape, _⟩ := eval_dq_view F hlay
  have he := envAgrees_cutIterEnv cuts L cid t none iter
  obtain ⟨ht22, _, _, ht26, ht27, ht63⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz ht
  obtain ⟨hg15, hg48, hg61, hg65⟩ := holdsIn_write_guards F he hcx hcy ht
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  have hmk : ∀ (ri colOff : Nat),
      64 * (cid.x : ℤ) + 32 * (ri : ℤ) + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) →
      ((t % 8) * 8 + colOff : ℕ) < sz.D →
      idx = [(cid.y : ℤ), 64 * (cid.x : ℤ) + 32 * (ri : ℤ) + (t / 8 : ℕ), (cid.z : ℤ), (((t % 8) * 8 + colOff : ℕ) : ℤ)] →
      view.shape.InShape (bumpLast idx 0) := by
    intro ri colOff hrow hcol hidx_eq
    subst hidx_eq
    simp only [bumpLast, Nat.cast_zero, add_zero, hinShape]
    exact ⟨⟨Nat.cast_nonneg _, by exact_mod_cast hcy⟩, ⟨by omega, by simpa using hrow⟩,
      ⟨Nat.cast_nonneg _, by exact_mod_cast hcz⟩, ⟨Nat.cast_nonneg _, by exact_mod_cast hcol⟩⟩
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hv0] at ho; injection ho with heq; subst heq
    obtain ⟨hr, hc⟩ := hg15.mp hgd
    rw [indicesAt_4_eq ht22 ht26 ht27 (eval_t28 M₀ he ht), Option.some.injEq] at hidx
    exact ⟨0, by decide, hmk 0 0 (by simpa using hr) (by omega) (by simpa using hidx.symm)⟩
  · rw [hv0] at ho; injection ho with heq; subst heq
    obtain ⟨hr, hc⟩ := hg15.mp hgd
    rw [indicesAt_4_eq ht22 ht26 ht27 (eval_t42 M₀ he ht), Option.some.injEq] at hidx
    exact ⟨0, by decide, hmk 0 4 (by simpa using hr) (by omega) (by simpa using hidx.symm)⟩
  · rw [hv0] at ho; injection ho with heq; subst heq
    obtain ⟨hr, hc⟩ := hg48.mp hgd
    rw [indicesAt_4_eq ht22 ht26 ht27 (eval_t50 M₀ he ht), Option.some.injEq] at hidx
    exact ⟨0, by decide, hmk 0 64 (by simpa using hr) (by omega) (by simpa using hidx.symm)⟩
  · rw [hv0] at ho; injection ho with heq; subst heq
    obtain ⟨hr, hc⟩ := hg48.mp hgd
    rw [indicesAt_4_eq ht22 ht26 ht27 (eval_t55 M₀ he ht), Option.some.injEq] at hidx
    exact ⟨0, by decide, hmk 0 68 (by simpa using hr) (by omega) (by simpa using hidx.symm)⟩
  · rw [hv0] at ho; injection ho with heq; subst heq
    obtain ⟨hr, hc⟩ := hg61.mp hgd
    rw [indicesAt_4_eq ht22 ht63 ht27 (eval_t28 M₀ he ht), Option.some.injEq] at hidx
    exact ⟨0, by decide, hmk 1 0 (by simpa using hr) (by omega) (by simpa using hidx.symm)⟩
  · rw [hv0] at ho; injection ho with heq; subst heq
    obtain ⟨hr, hc⟩ := hg61.mp hgd
    rw [indicesAt_4_eq ht22 ht63 ht27 (eval_t42 M₀ he ht), Option.some.injEq] at hidx
    exact ⟨0, by decide, hmk 1 4 (by simpa using hr) (by omega) (by simpa using hidx.symm)⟩
  · rw [hv0] at ho; injection ho with heq; subst heq
    obtain ⟨hr, hc⟩ := hg65.mp hgd
    rw [indicesAt_4_eq ht22 ht63 ht27 (eval_t50 M₀ he ht), Option.some.injEq] at hidx
    exact ⟨0, by decide, hmk 1 64 (by simpa using hr) (by omega) (by simpa using hidx.symm)⟩
  · rw [hv0] at ho; injection ho with heq; subst heq
    obtain ⟨hr, hc⟩ := hg65.mp hgd
    rw [indicesAt_4_eq ht22 ht63 ht27 (eval_t55 M₀ he ht), Option.some.injEq] at hidx
    exact ⟨0, by decide, hmk 1 68 (by simpa using hr) (by omega) (by simpa using hidx.symm)⟩

theorem one_writer : summary.OneWriter (memSpec (𝕜 := 𝕜)) := by
  apply summary.oneWriter_of_elems_noPadding (memSpec (𝕜 := 𝕜))
  · intro sz; exact ⟨_, rfl⟩
  · intro n₁ n₂ h₁ h₂ _
    obtain ⟨hsp₁, hb₁, hal₁⟩ := write_aligned_run (𝕜 := 𝕜) (List.getElem_mem h₁)
    obtain ⟨hsp₂, hb₂, hal₂⟩ := write_aligned_run (𝕜 := 𝕜) (List.getElem_mem h₂)
    exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) hsp₁ hsp₂ hb₁ hb₂ hal₁ hal₂
  · intro w hw; exact write_nopad hw

theorem output_places : summary.OutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.outputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) fun w hw => write_nopad hw

/-! ## 7. Proof of `read_events_land` -/

private def mkWarpRow (wTerm : SymTerm) : SymTerm :=
  let r64 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) wTerm (.const 64)
  let r32 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) r64 (.const 32)
  let r16 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) r32 (.const 16)
  let r8  := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) r16 (.const 8)
  SymTerm.app2 (.ibin .add ⟨.u, .w64⟩)
    (SymTerm.app2 (.ibin .add ⟨.u, .w64⟩)
      (SymTerm.app2 (.ibin .add ⟨.u, .w64⟩)
        (SymTerm.app2 (.ibin .add ⟨.u, .w64⟩) t364
          (SymTerm.app2 (.ibin .mulLo ⟨.u, .w64⟩) (SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) r32 (.const 16)) (.const 8)))
        (SymTerm.app2 (.ibin .mulLo ⟨.u, .w64⟩) (SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) r8 (.const 2)) (.const 16)))
      (SymTerm.app2 (.ibin .mulLo ⟨.u, .w64⟩) (SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) r64 (.const 32)) (.const 32)))
    (SymTerm.app2 (.ibin .mulLo ⟨.u, .w64⟩)
      (SymTerm.app2 (.ibin .add ⟨.u, .w64⟩) t23 (SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) wTerm (.const 64))) (.const 64))

private def mkWarpCol (wTerm colGrp : SymTerm) : SymTerm :=
  let r64 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) wTerm (.const 64)
  let r32 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) r64 (.const 32)
  let r16 := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) r32 (.const 16)
  let r8  := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) r16 (.const 8)
  let base := SymTerm.app2 (.ibin .add ⟨.u, .w64⟩)
    (SymTerm.app2 (.ibin .add ⟨.u, .w64⟩) (SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) r16 (.const 8)) t371)
    (SymTerm.app2 (.ibin .mulLo ⟨.u, .w64⟩) (SymTerm.app2 (.ibin .div ⟨.u, .w64⟩) r8 (.const 2)) (.const 8))
  SymTerm.app2 (.ibin .add ⟨.u, .w64⟩) base colGrp

private theorem eval_mkWarpRow_mkWarpCol {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {q g : Nat} (hq : q < 8) (hg : g < 4) {wTerm colGrp : SymTerm}
    (hw : evalInt env M₀ wTerm = some ((8 * q + t / 32 : ℕ) : ℤ))
    (hcg : evalInt env M₀ colGrp = some ((32 * g : ℕ) : ℤ)) :
    evalInt env M₀ (mkWarpRow wTerm) = some (64 * (cid.x : ℤ) + readRowBase q t) ∧
    evalInt env M₀ (mkWarpCol wTerm colGrp) = some (readColVal q g t) := by
  have hb5 := ctaidX_mul64_lt31 F hcx
  obtain ⟨_, ht23, _, _, _, _⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz ht
  have ht364 := eval_t364 M₀ he ht
  have ht371 := eval_t371 M₀ he ht
  set w : ℕ := 8 * q + t / 32
  have hw_lt : w < 64 := by omega
  have hr64 := evalInt_rem_u64 64 hw (Nat.cast_nonneg w) (by decide) (by decide)
  have hr32 := evalInt_rem_u64 32 hr64 (Int.emod_nonneg _ (by decide)) (by decide) (by decide)
  have hr16 := evalInt_rem_u64 16 hr32 (Int.emod_nonneg _ (by decide)) (by decide) (by decide)
  have hr8  := evalInt_rem_u64 8  hr16 (Int.emod_nonneg _ (by decide)) (by decide) (by decide)
  have hw64 : ((w : ℤ) % 64) = ((w % 64 : ℕ) : ℤ) := by exact_mod_cast rfl
  have hw32 : (((w : ℤ) % 64) % 32) = (((w % 64) % 32 : ℕ) : ℤ) := by rw [hw64]; exact_mod_cast rfl
  have hw16 : ((((w : ℤ) % 64) % 32) % 16) = (((w % 16) : ℕ) : ℤ) := by
    rw [hw32]; norm_cast; omega
  have hw8  : (((((w : ℤ) % 64) % 32) % 16) % 8) = (((w % 8) : ℕ) : ℤ) := by
    rw [hw16]; norm_cast; omega
  rw [hw64] at hr64; rw [hw32] at hr32; rw [hw16] at hr16; rw [hw8] at hr8
  have hd_w64 := evalInt_div_u64 64 hw (Nat.cast_nonneg w) (by omega) (by decide)
  have hw_div64 : (w : ℤ) / 64 = 0 := by omega
  rw [hw_div64] at hd_w64
  have hd_r32 := evalInt_div_u64 16 hr32 (Nat.cast_nonneg _) (by omega) (by decide)
  have hr_r8  := evalInt_rem_u64 2  hr8  (Nat.cast_nonneg _) (by decide) (by decide)
  have hd_r64 := evalInt_div_u64 32 hr64 (Nat.cast_nonneg _) (by omega) (by decide)
  have hd_r16 := evalInt_div_u64 8  hr16 (Nat.cast_nonneg _) (by omega) (by decide)
  have hd_r8  := evalInt_div_u64 2  hr8  (Nat.cast_nonneg _) (by omega) (by decide)
  constructor
  · unfold mkWarpRow
    have hm1 := evalInt_mulLo64 (bas := .u) hd_r32 (evalInt_const env M₀ 8)
    have ha1 := evalInt_add64 (bas := .u) ht364 hm1
    have hm2 := evalInt_mulLo64 (bas := .u) hr_r8 (evalInt_const env M₀ 16)
    have ha2 := evalInt_add64 (bas := .u) ha1 hm2
    have hm3 := evalInt_mulLo64 (bas := .u) hd_r64 (evalInt_const env M₀ 32)
    have ha3 := evalInt_add64 (bas := .u) ha2 hm3
    have ha4 := evalInt_add64 (bas := .u) ht23 hd_w64
    have hm4 := evalInt_mulLo64 (bas := .u) ha4 (evalInt_const env M₀ 64)
    rw [evalInt_add64 (bas := .u) ha3 hm4]
    congr 1
    simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left, readRowBase]
    have hloc : (((t % 32) / 4 : ℕ) : ℤ) + (((w % 64 % 32 : ℕ) : ℤ) / 16 * 8) +
        (((w % 8 : ℕ) : ℤ) % 2 * 16) + (((w % 64 : ℕ) : ℤ) / 32 * 32) + ((cid.x : ℤ) + 0) * 64 =
        64 * (cid.x : ℤ) + ((((t % 32) / 4 + ((w % 64 % 32) / 16) * 8 + ((w % 8) % 2) * 16 + ((w % 64) / 32) * 32 : ℕ)) : ℤ) := by
      omega
    rw [hloc, Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only [w]; congr 1; omega
  · unfold mkWarpCol
    have ha1 := evalInt_add64 (bas := .u) hd_r16 ht371
    have hm2 := evalInt_mulLo64 (bas := .u) hd_r8 (evalInt_const env M₀ 8)
    have ha2 := evalInt_add64 (bas := .u) ha1 hm2
    rw [evalInt_add64 (bas := .u) ha2 hcg]
    congr 1
    simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left, readColVal]
    have hcol : (((w % 16 : ℕ) : ℤ) / 8 + (((t % 32) % 4 * 2 : ℕ) : ℤ) + (((w % 8 : ℕ) : ℤ) / 2 * 8) + ((32 * g : ℕ) : ℤ)) =
        (((w % 16) / 8 + ((t % 32) % 4) * 2 + ((w % 8) / 2) * 8 + 32 * g : ℕ) : ℤ) := by
      omega
    rw [hcol, Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only [w]; congr 1; omega

private def readLoopSummary : LoopSummary :=
  { depth := 0, trips := t360, tripsHold := t361, site := 148, entry := t342 }

private theorem eval_read_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t : Nat) :
    evalInt (cutThreadEnv cuts L cid t) M₀ t360 = some (sz.Nsplit : ℤ) ∧
    LoopSummary.TripsCounted (some readLoopSummary) (cutThreadEnv cuts L cid t) M₀ := by
  have he := envAgrees_cutThreadEnv cuts L cid t
  have hN := F.hNsplit
  have ht358 : evalInt (cutThreadEnv cuts L cid t) M₀ t358 = some (sz.Nsplit : ℤ) := by
    unfold t358
    have hp648 : evalInt (cutThreadEnv cuts L cid t) M₀ (.var (.param 648 .w32)) = some (sz.Nsplit : ℤ) := by
      rw [← F.h_nsplits]; exact evalInt_env_param he M₀ F.hload_648
    exact evalInt_cvt_s32_64_nonneg hp648 (Nat.cast_nonneg _) (by omega)
  have hsub : evalInt (cutThreadEnv cuts L cid t) M₀ (.app2 (.ibin .sub ⟨.s, .w64⟩) t358 (.const 1)) =
      some ((sz.Nsplit : ℤ) - 1) := by
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt ht358, SymTerm.evalVal, Option.bind_some,
      fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some, Option.some.injEq]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht359 : evalInt (cutThreadEnv cuts L cid t) M₀ t359 = some ((sz.Nsplit : ℤ) - 1) := by
    unfold t359
    rw [evalInt_max_s64 (evalInt_const _ M₀ 0) hsub (by decide) (by decide) (by omega) (by omega)]
    congr 1
    exact max_eq_right (by omega)
  have ht360 : evalInt (cutThreadEnv cuts L cid t) M₀ t360 = some (sz.Nsplit : ℤ) := by
    unfold t360
    rw [evalInt_add64 (bas := .s) ht359 (evalInt_const _ M₀ 1), show (sz.Nsplit : ℤ) - 1 + 1 = (sz.Nsplit : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨ht360, fun _ => ?_⟩
  dsimp only [readLoopSummary]
  unfold t361
  have hm := evalInt_mulLo64 (bas := .s) (evalInt_const _ M₀ 1) ht359
  have ha := evalInt_add64 (bas := .s) (evalInt_const _ M₀ 1) hm
  have ha_eq : (1 + (1 * ((sz.Nsplit : ℤ) - 1)) % 2 ^ 64) % 2 ^ 64 = (sz.Nsplit : ℤ) := by omega
  rw [ha_eq] at ha
  have hsp := evalInt_setp_s64 (c := .le) ha (evalInt_const _ M₀ 2147483647)
  rw [holdsIn_iff_evalInt hsp]
  simp only [Cmp.eval, decide_eq_true_eq, toSigned_w64_of_lt (by omega : (sz.Nsplit : ℤ) < 9223372036854775808),
    show toSigned .w64 2147483647 = 2147483647 by decide, show (sz.Nsplit : ℤ) ≤ 2147483647 by omega, ↓reduceIte]

set_option maxHeartbeats 4000000 in
private theorem eval_dqa_addr_base {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdqaRow : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    let env := cutIterEnv cuts L cid t (some readLoopSummary) iter
    let base := paramInt L 504 .w64 + ((iter : ℤ) * paramInt L 640 .w64 +
      (dqaRow + 64 * (cid.x : ℤ) + (t / 32 : ℕ)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + (t % 32 : ℕ)) * 4
    let step := 8 * ((sz.H : ℤ) * 128) * 4
    evalInt env M₀ t357 = some (base % 2 ^ 64) ∧
    evalInt env M₀ t377 = some ((base + step) % 2 ^ 64) ∧
    evalInt env M₀ t387 = some ((base + 2 * step) % 2 ^ 64) ∧
    evalInt env M₀ t395 = some ((base + 3 * step) % 2 ^ 64) ∧
    evalInt env M₀ t403 = some ((base + 4 * step) % 2 ^ 64) ∧
    evalInt env M₀ t411 = some ((base + 5 * step) % 2 ^ 64) ∧
    evalInt env M₀ t419 = some ((base + 6 * step) % 2 ^ 64) ∧
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t419 t385) = some ((base + 7 * step) % 2 ^ 64) ∧
    evalInt env M₀ t436 = some ((base + 2 * step + 128) % 2 ^ 64) ∧
    evalInt env M₀ t438 = some ((base + 3 * step + 128) % 2 ^ 64) ∧
    evalInt env M₀ t440 = some ((base + 4 * step + 128) % 2 ^ 64) ∧
    evalInt env M₀ t442 = some ((base + 5 * step + 128) % 2 ^ 64) ∧
    evalInt env M₀ t444 = some ((base + 6 * step + 128) % 2 ^ 64) ∧
    evalInt env M₀ t445 = some ((base + 7 * step + 128) % 2 ^ 64) := by
  dsimp only
  let env := cutIterEnv cuts L cid t (some readLoopSummary) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hB := F.hB_lt; have hH := F.hH_lt; have hlqr := F.hlqrnd
  have hcy0 : (0 : ℤ) ≤ cid.y := Nat.cast_nonneg _
  have hcz0 : (0 : ℤ) ≤ cid.z := Nat.cast_nonneg _
  have hH0  : (0 : ℤ) ≤ sz.H := Nat.cast_nonneg _
  have ht_div_le7 : ((t / 32 : ℕ) : ℤ) ≤ 7 := by omega
  have ht_mod_lt32 : ((t % 32 : ℕ) : ℤ) < 32 := by omega
  have ht_div0 : (0 : ℤ) ≤ (t / 32 : ℕ) := Nat.cast_nonneg _
  have ht_mod0 : (0 : ℤ) ≤ (t % 32 : ℕ) := Nat.cast_nonneg _
  have hiter_v : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
    simp [env, cutIterEnv, readLoopSummary, LoopSummary.envAt, evalInt, SymTerm.evalVal]
  have hp504 := evalInt_env_param he M₀ F.hload_504
  have hp640 := evalInt_env_param he M₀ F.hload_640
  have hp96 : evalInt env M₀ (.var (.param 96 .w32)) = some (sz.H : ℤ) := by
    rw [← F.h_h]; exact evalInt_env_param he M₀ F.hload_96
  have hp204 : evalInt env M₀ (.var (.param 204 .w32)) = some 128 := by
    rw [← F.h_drnd]; exact evalInt_env_param he M₀ F.hload_204
  have hp196 := evalInt_env_param he M₀ F.hload_196
  have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy]
  have hcz_v : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcz]
  have ht343 : evalInt env M₀ t343 = some ((paramInt L 504 .w64 + (iter : ℤ) * (paramInt L 640 .w64 * 4)) % 2 ^ 64) := by
    unfold t343
    have hsh := evalInt_shl64_lit (bas := .b) 2 2 (by decide) (by decide) hp640
    have hm := evalInt_mulLo64 (bas := .s) hiter_v hsh
    rw [evalInt_add64 (bas := .s) hp504 hm]
    congr 1; simp only [mul_emod_right, Int.add_emod_emod]; congr 1
  have ht5 := eval_t5 F he hcx
  have ht16 : evalInt env M₀ t16 = some (64 * (cid.x : ℤ)) := evalInt_cvt_s32_64_nonneg ht5 hb5.1 hb5.2
  have ht0 := eval_t0 F he
  have ht344 : evalInt env M₀ t344 = some ((if paramInt L 224 .w64 = 0 then 0 else 128 * (cid.y : ℤ)) + 64 * (cid.x : ℤ)) := by
    unfold t344
    have hsel : evalInt env M₀ (.app3 .selp t0 (.const 0) (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidY)) (.const 128))) =
        some (if paramInt L 224 .w64 = 0 then 0 else 128 * (cid.y : ℤ)) := by
      by_cases hcu : paramInt L 224 .w64 = 0
      · simp only [hcu, ↓reduceIte] at ht0 ⊢
        rw [evalInt, evalVal_selp_true (evalVal_of_evalInt ht0)]; rfl
      · simp only [hcu, ↓reduceIte] at ht0 ⊢
        rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht0), ← evalInt,
            evalInt_mulWide_s32 hcy_v (evalInt_const env M₀ 128) hcy0 (by omega) (by decide) (by decide), mul_comm]
    rw [evalInt_add64 (bas := .s) hsel ht16, Int.emod_eq_of_lt (by split_ifs <;> omega) (by split_ifs <;> omega)]
  have ht345 : evalInt env M₀ t345 = some (sz.H : ℤ) := evalInt_cvt_s32_64_nonneg hp96 hH0 (by omega)
  have ht346 : evalInt env M₀ t346 = some 128 := evalInt_cvt_s32_64_nonneg hp204 (by decide) (by decide)
  have ht348 : evalInt env M₀ t348 = some (128 * (cid.z : ℤ)) :=
    evalInt_mulLo32_exact (bas := .s) hp204 hcz_v (by omega) (by omega)
  have ht349 : evalInt env M₀ t349 = some (128 * (cid.z : ℤ) * 4) :=
    evalInt_mulWide_s32 ht348 (evalInt_const env M₀ 4) (by omega) (by omega) (by decide) (by decide)
  have ht350 : evalInt env M₀ t350 = some (128 * (sz.H : ℤ)) :=
    evalInt_mulLo32_exact (bas := .s) hp204 hp96 (by omega) (by omega)
  have ht352 : evalInt env M₀ t352 = some (128 * (sz.H : ℤ) * (t / 32 : ℕ) + (t % 32 : ℕ)) :=
    evalInt_madLo32_exact (bas := .s) ht350 (eval_t351_shr M₀ he ht) (eval_t351_rem M₀ he ht) (by nlinarith) (by nlinarith)
  have ht353 : evalInt env M₀ t353 = some ((128 * (sz.H : ℤ) * (t / 32 : ℕ) + (t % 32 : ℕ)) * 4) :=
    evalInt_mulWide_s32 ht352 (evalInt_const env M₀ 4) (by nlinarith) (by nlinarith) (by decide) (by decide)
  have ht354 : evalInt env M₀ t354 = some ((sz.H : ℤ) * 128) :=
    evalInt_mulWide_s32 hp96 hp204 hH0 (by omega) (by decide) (by decide)
  have ht355 : evalInt env M₀ t355 = some (((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * paramInt L 196 .w32 else dqaRow - 128 * (cid.y : ℤ)) * ((sz.H : ℤ) * 128)) % 2 ^ 64) := by
    unfold t355
    obtain ⟨h18_z, h18_nz⟩ := eval_t18_t19 F he hcy
    rcases hdqaRow with ⟨hcu, rfl⟩ | ⟨cu_b, hcu, _, _, hint0, rfl⟩
    · simp only [hcu, ↓reduceIte]
      rw [evalInt, evalVal_selp_true (evalVal_of_evalInt (h18_z hcu)), ← evalInt]
      have hmw := evalInt_mulWide_s32 hp196 hcy_v (le_of_lt hlqr.2.1) hlqr.2.2 hcy0 (by omega)
      have hm1 := evalInt_mulLo64 (bas := .s) hmw ht345
      rw [evalInt_mulLo64 (bas := .s) hm1 ht346]
      congr 1; simp only [mul_emod_left]; congr 1; ring
    · simp only [hcu, ↓reduceIte]
      obtain ⟨cu_b', _, hint0', _, _, _, _, _, ht18, ht19⟩ := h18_nz hcu
      rw [hint0] at hint0'; injection hint0' with hceq; subst hceq
      rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht18), ← evalInt,
          evalInt_mulLo64 (bas := .s) ht354 ht19]
      congr 1; congr 1; ring
  have hdqa_sum : (if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * paramInt L 196 .w32 else dqaRow - 128 * (cid.y : ℤ)) +
      (if paramInt L 224 .w64 = 0 then 0 else 128 * (cid.y : ℤ)) = dqaRow := by
    rcases hdqaRow with ⟨hcu, rfl⟩ | ⟨cu_b, hcu, _, _, _, rfl⟩ <;> simp [hcu]
  have ht347 : evalInt env M₀ t347 = some ((((if paramInt L 224 .w64 = 0 then 0 else 128 * (cid.y : ℤ)) + 64 * (cid.x : ℤ)) * ((sz.H : ℤ) * 128) * 4) % 2 ^ 64) := by
    unfold t347
    have hm1 := evalInt_mulLo64 (bas := .s) ht344 ht345
    have hm2 := evalInt_mulLo64 (bas := .s) hm1 ht346
    rw [evalInt_shl64_lit (bas := .b) 2 2 (by decide) (by decide) hm2]
    congr 1; simp only [Nat.reducePow, mul_emod_left]; congr 1; ring
  have ht356 : evalInt env M₀ t356 = some ((((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * paramInt L 196 .w32 else dqaRow - 128 * (cid.y : ℤ)) * ((sz.H : ℤ) * 128)) * 4) % 2 ^ 64) := by
    unfold t356
    rw [evalInt_shl64_lit (bas := .b) 2 2 (by decide) (by decide) ht355]
    congr 1; simp only [mul_emod_left]; congr 1
  let base := paramInt L 504 .w64 + ((iter : ℤ) * paramInt L 640 .w64 +
    (dqaRow + 64 * (cid.x : ℤ) + (t / 32 : ℕ)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + (t % 32 : ℕ)) * 4
  let step := 8 * ((sz.H : ℤ) * 128) * 4
  have ht357 : evalInt env M₀ t357 = some (base % 2 ^ 64) := by
    unfold t357
    have ha1 := evalInt_add64 (bas := .s) ht347 ht349
    have ha2 := evalInt_add64 (bas := .s) ha1 ht353
    have ha3 := evalInt_add64 (bas := .s) ha2 ht356
    rw [evalInt_add64 (bas := .s) ht343 ha3]
    congr 1
    simp only [Int.emod_add_emod, Int.add_emod_emod, base]
    congr 1
    linear_combination 4 * ((sz.H : ℤ) * 128) * hdqa_sum
  have ht375 : evalInt env M₀ t375 = some (8 * 128 * (sz.H : ℤ)) := by
    unfold t375
    rw [evalInt_shl32_lit (bas := .b) 3 3 (by decide) (by decide) ht350,
        show 128 * (sz.H : ℤ) * 2 ^ 3 = 8 * 128 * (sz.H : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have ht376 : evalInt env M₀ t376 = some step := by
    unfold t376
    rw [evalInt_mulWide_s32 ht375 (evalInt_const env M₀ 4) (by omega) (by omega) (by decide) (by decide)]
    congr 1; simp only [step]; ring
  have ht385 : evalInt env M₀ t385 = some step := by
    unfold t385
    rw [evalInt_mulWide_s32 ht350 (evalInt_const env M₀ 32) (by omega) (by omega) (by decide) (by decide)]
    congr 1; simp only [step]; ring
  have ht377 : evalInt env M₀ t377 = some ((base + step) % 2 ^ 64) := by
    unfold t377
    have ha1 := evalInt_add64 (bas := .s) ht347 ht376
    have ha2 := evalInt_add64 (bas := .s) ha1 ht349
    have ha3 := evalInt_add64 (bas := .s) ha2 ht353
    have ha4 := evalInt_add64 (bas := .s) ha3 ht356
    rw [evalInt_add64 (bas := .s) ht343 ha4]
    congr 1
    simp only [Int.emod_add_emod, Int.add_emod_emod, base]
    congr 1
    linear_combination 4 * ((sz.H : ℤ) * 128) * hdqa_sum
  have ht386 : evalInt env M₀ t386 = some (((dqaRow + 64 * (cid.x : ℤ) + (t / 32 : ℕ)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + (t % 32 : ℕ)) * 4 % 2 ^ 64) := by
    unfold t386
    have hc348 := evalInt_cvt_s32_64_nonneg (sd := true) ht348 (by omega) (by omega)
    have hc352 := evalInt_cvt_s32_64_nonneg (sd := true) ht352 (by nlinarith) (by nlinarith)
    have hm := evalInt_mulLo64 (bas := .s) ht344 ht354
    have ha1 := evalInt_add64 (bas := .s) ht355 hc348
    have ha2 := evalInt_add64 (bas := .s) ha1 hm
    have ha3 := evalInt_add64 (bas := .s) ha2 hc352
    rw [evalInt_shl64_lit (bas := .b) 2 2 (by decide) (by decide) ha3]
    congr 1
    simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left]
    congr 1
    linear_combination 4 * ((sz.H : ℤ) * 128) * hdqa_sum
  have ht387 : evalInt env M₀ t387 = some ((base + 2 * step) % 2 ^ 64) := by
    unfold t387
    have ha1 := evalInt_add64 (bas := .s) ht385 ht386
    have ha2 := evalInt_add64 (bas := .s) ha1 ht376
    rw [evalInt_add64 (bas := .s) ht343 ha2]
    congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod, base]; congr 1; ring
  have ht395 : evalInt env M₀ t395 = some ((base + 3 * step) % 2 ^ 64) := by
    unfold t395; rw [evalInt_add64 (bas := .s) ht387 ht385]; congr 1; simp only [Int.emod_add_emod]; congr 1; ring
  have ht403 : evalInt env M₀ t403 = some ((base + 4 * step) % 2 ^ 64) := by
    unfold t403; rw [evalInt_add64 (bas := .s) ht395 ht385]; congr 1; simp only [Int.emod_add_emod]; congr 1; ring
  have ht411 : evalInt env M₀ t411 = some ((base + 5 * step) % 2 ^ 64) := by
    unfold t411; rw [evalInt_add64 (bas := .s) ht403 ht385]; congr 1; simp only [Int.emod_add_emod]; congr 1; ring
  have ht419 : evalInt env M₀ t419 = some ((base + 6 * step) % 2 ^ 64) := by
    unfold t419; rw [evalInt_add64 (bas := .s) ht411 ht385]; congr 1; simp only [Int.emod_add_emod]; congr 1; ring
  have ht419_7 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t419 t385) = some ((base + 7 * step) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .s) ht419 ht385]; congr 1; simp only [Int.emod_add_emod]; congr 1; ring
  have ht435 : evalInt env M₀ t435 = some (2 * (8 * 128 * (sz.H : ℤ)) + 32) := by
    unfold t435
    have h2 := evalInt_add32_exact (bas := .s) ht375 ht375 (by omega) (by omega)
    rw [evalInt_add32_exact (bas := .s) h2 (evalInt_const env M₀ 32) (by omega) (by omega)]
    congr 1; ring
  have ht437 : evalInt env M₀ t437 = some (3 * (8 * 128 * (sz.H : ℤ)) + 32) := by
    unfold t437; rw [evalInt_add32_exact (bas := .s) ht435 ht375 (by omega) (by omega)]; congr 1; ring
  have ht439 : evalInt env M₀ t439 = some (4 * (8 * 128 * (sz.H : ℤ)) + 32) := by
    unfold t439; rw [evalInt_add32_exact (bas := .s) ht437 ht375 (by omega) (by omega)]; congr 1; ring
  have ht441 : evalInt env M₀ t441 = some (5 * (8 * 128 * (sz.H : ℤ)) + 32) := by
    unfold t441; rw [evalInt_add32_exact (bas := .s) ht439 ht375 (by omega) (by omega)]; congr 1; ring
  have ht443 : evalInt env M₀ t443 = some (6 * (8 * 128 * (sz.H : ℤ)) + 32) := by
    unfold t443; rw [evalInt_add32_exact (bas := .s) ht441 ht375 (by omega) (by omega)]; congr 1; ring
  have ht443_7 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t443 t375) = some (7 * (8 * 128 * (sz.H : ℤ)) + 32) := by
    rw [evalInt_add32_exact (bas := .s) ht443 ht375 (by omega) (by omega)]; congr 1; ring
  have hmk_g1 : ∀ (q : ℤ) (x : SymTerm),
      evalInt env M₀ x = some (q * (8 * 128 * (sz.H : ℤ)) + 32) →
      0 ≤ q → q ≤ 7 →
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t343 (.app2 (.ibin .add ⟨.s, .w64⟩) t386 (.app2 (.mulWide ⟨.s, .w32⟩) x (.const 4)))) =
        some ((base + q * step + 128) % 2 ^ 64) := by
    intro q x hx hq0 hq7
    have hmw := evalInt_mulWide_s32 hx (evalInt_const env M₀ 4) (by nlinarith) (by nlinarith) (by decide) (by decide)
    have ha := evalInt_add64 (bas := .s) ht386 hmw
    rw [evalInt_add64 (bas := .s) ht343 ha]
    congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod, base, step]; congr 1; ring
  exact ⟨ht357, ht377, ht387, ht395, ht403, ht411, ht419, ht419_7,
    hmk_g1 2 t435 ht435 (by decide) (by decide),
    hmk_g1 3 t437 ht437 (by decide) (by decide),
    hmk_g1 4 t439 ht439 (by decide) (by decide),
    hmk_g1 5 t441 ht441 (by decide) (by decide),
    hmk_g1 6 t443 ht443 (by decide) (by decide),
    hmk_g1 7 _ ht443_7 (by decide) (by decide)⟩

set_option maxHeartbeats 8000000 in
private theorem read_dqa_lands_helper {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) (cuts : CutVal)
    (site : Nat) (addrTerm wTerm colGrp : SymTerm) (q g : Nat) (hq : q < 8) (hg : g < 4)
    (hwTerm : ∀ cid t iter (ht : t < 256),
      evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ wTerm = some ((8 * q + t / 32 : ℕ) : ℤ))
    (hcolGrp : ∀ cid t iter (ht : t < 256),
      evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ colGrp = some ((32 * g : ℕ) : ℤ))
    (haddr : ∀ cid t iter (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256) (dqaRow : ℤ),
      ((paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
        (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
          MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
          dqaRow = cu_b + 128 * (cid.y : ℤ))) →
      evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ addrTerm =
        some ((paramInt L 504 .w64 + ((iter : ℤ) * paramInt L 640 .w64 +
          (dqaRow + 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ)) * ((sz.H : ℤ) * 128) +
          (cid.z : ℤ) * 128 + (32 * g + t % 32 : ℕ)) * 4) % 2 ^ 64)) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site, guard := t342, addr := addrTerm, bytes := 4,
         loop := some readLoopSummary,
         lift := .elems { view := 0, indices := [.var (.iter 0), t22, mkWarpRow wTerm, t27, mkWarpCol wTerm colGrp] } 1,
         cells := [] } := by
  intro cid t hgrid
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, hcy_raw, hcz_raw, ht⟩ := hgrid
  have hcy : cid.y < sz.B := F.hgy ▸ hcy_raw
  have hcz : cid.z < sz.H := F.hgz ▸ hcz_raw
  have hcx0 : (0 : ℤ) ≤ cid.x := Nat.cast_nonneg _
  have hcy0 : (0 : ℤ) ≤ cid.y := Nat.cast_nonneg _
  have hcz0 : (0 : ℤ) ≤ cid.z := Nat.cast_nonneg _
  have hB0  : (0 : ℤ) ≤ sz.B := Nat.cast_nonneg _
  have hH0  : (0 : ℤ) ≤ sz.H := Nat.cast_nonneg _
  obtain ⟨htrips, htc⟩ := eval_read_loop F cuts cid t
  refine ⟨htc, ?_⟩
  intro iter hiter hgd layout hlay
  have hiter0 : (0 : ℤ) ≤ iter := Nat.cast_nonneg _
  obtain ⟨ntrips, htr_eq, hiter_lt⟩ := hiter
  dsimp only [readLoopSummary] at htr_eq
  rw [htrips] at htr_eq; injection htr_eq with hnt; subst hnt
  let env := cutIterEnv cuts L cid t (some readLoopSummary) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter
  have htile_lt : 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) := (holdsIn_t342 F he hcx hcy).mp hgd
  obtain ⟨ht22, _, _, _, ht27, _⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz ht
  obtain ⟨hrow_ev, hcol_ev⟩ := eval_mkWarpRow_mkWarpCol F he hcx hcy hcz ht hq hg (hwTerm cid t iter ht) (hcolGrp cid t iter ht)
  have hiter_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
    simp [env, cutIterEnv, readLoopSummary, LoopSummary.envAt, evalInt, SymTerm.evalVal]
  have hidx_ev : (ViewElem.mk 0 [.var (.iter 0), t22, mkWarpRow wTerm, t27, mkWarpCol wTerm colGrp]).indicesAt env M₀ =
      some [(iter : ℤ), (cid.y : ℤ), 64 * (cid.x : ℤ) + readRowBase q t, (cid.z : ℤ), readColVal q g t] := by
    simp [ViewElem.indicesAt, hiter_ev, ht22, hrow_ev, ht27, hcol_ev]
  obtain ⟨hm0, hm64, hn0, hn128, hbij_r, hbij_c⟩ := dqAccum_bijection q g t hq hg ht
  have hrowZ : dqAccumRowZ (64 * (cid.x : ℤ) + readRowBase q t) (readColVal q g t) = 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ) := by
    rw [dqAccumRowZ_tile _ _ _ hcx0 hm0 hm64, hbij_r]
  have hcolZ : dqAccumColZ (64 * (cid.x : ℤ) + readRowBase q t) (readColVal q g t) = (32 * g + t % 32 : ℕ) := by
    rw [dqAccumColZ_tile _ _ _ hcx0 hm0 hm64, hbij_c]
  obtain ⟨view, hv0, f_layout, hfl, hdqa_z, hdqa_nz⟩ := eval_dq_accum_view F hlay
  refine ⟨view, hv0, f_layout, hfl, _, hidx_ev, ?_⟩
  by_cases hcu : paramInt L 224 .w64 = 0
  · obtain ⟨hhasBuf, hbufCell, heval_e⟩ := hdqa_z hcu
    obtain ⟨hs640_0, _, _, hsplit, hdqa_mem⟩ := F.h_cu_zero hcu
    have htile_rnd := cta_tile_le_lqrnd F htile_lt
    let c : ℤ := (iter : ℤ) * paramInt L 640 .w64 +
      ((cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ)) * ((sz.H : ℤ) * 128) +
      (cid.z : ℤ) * 128 + (32 * g + t % 32 : ℕ)
    have hlqr_nn : 0 ≤ paramInt L 196 .w32 := le_of_lt F.hlqrnd.2.1
    have hrow_lt : (cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ) <
        (sz.B : ℤ) * paramInt L 196 .w32 := by
      have hcy1 : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by omega
      have hqw : ((8 * q + t / 32 : ℕ) : ℤ) < 64 := by omega
      nlinarith
    have hsub_lt : ((cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (32 * g + t % 32 : ℕ) < ((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128 := by
      have hrow1 : (cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ) + 1 ≤
          (sz.B : ℤ) * paramInt L 196 .w32 := hrow_lt
      have hcz1 : (cid.z : ℤ) + 1 ≤ (sz.H : ℤ) := by omega
      have hcol1 : ((32 * g + t % 32 : ℕ) : ℤ) < 128 := by omega
      nlinarith
    have hc0 : 0 ≤ c := by dsimp only [c]; positivity
    have hcn : c < (sz.Nsplit : ℤ) * ((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128 := by
      dsimp only [c]
      rcases hsplit with hs_eq | ⟨hns1, hs0⟩
      · rw [hs_eq]
        have hit1 : (iter : ℤ) + 1 ≤ (sz.Nsplit : ℤ) := hiter_lt
        have hblk_nn : 0 ≤ (sz.B : ℤ) * paramInt L 196 .w32 * (sz.H : ℤ) * 128 := by positivity
        nlinarith
      · rw [hs0, hns1]; simp only [mul_zero, zero_add, Nat.cast_one, one_mul]; exact hsub_lt
    refine ⟨_, haddr cid t iter hcx hcy hcz ht ((cid.y : ℤ) * paramInt L 196 .w32) (Or.inl ⟨hcu, rfl⟩), by decide, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    have hstart_eq : ((paramInt L 504 .w64 + ((iter : ℤ) * paramInt L 640 .w64 +
        ((cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (32 * g + t % 32 : ℕ)) * 4) % 2 ^ 64) =
        ((paramInt L 504 .w64 + c * 4) - (0 : ℕ) * Width.w32.bytes) % 2 ^ 64 := by
      simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, c]
    refine ⟨Or.inl ⟨hhasBuf, paramInt L 504 .w64 + c * 4, .w32, hbufCell c hc0 hcn, rfl, hstart_eq⟩, ?_⟩
    intro e he
    simp only [bumpLast, Nat.cast_zero, add_zero] at he
    have hev := heval_e e (iter : ℤ) (cid.y : ℤ) (64 * (cid.x : ℤ) + readRowBase q t) (cid.z : ℤ) (readColVal q g t) he
    rw [hrowZ, hcolZ] at hev
    have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer (paramInt L 504 .w64 + c * 4) (.float .fp32)) := by
      convert hev using 3
      dsimp only [c]; ring
    exact ⟨paramInt L 504 .w64 + c * 4, .float .fp32, .w32, hev', rfl, rfl, hstart_eq, Or.inl rfl⟩
  · obtain ⟨_, _, tq_raw, h212, hdet_nz, hdqa_mem, hall_b⟩ := F.h_cu_nz hcu
    have hBpos : 0 < sz.B := Nat.lt_of_le_of_lt (Nat.zero_le _) hcy
    obtain ⟨hs640_0, _, hsplit⟩ := hdet_nz hBpos
    obtain ⟨hhasBuf, hbufCell, heval_e⟩ := hdqa_nz tq_raw hcu hBpos h212
    obtain ⟨cu_b, cu_b1, hint0, _, _, _, hc0_b, hle_cu, hc1_31, hc1_tq, hdiff, _⟩ := hall_b ⟨cid.y, hcy⟩
    simp only [Fin.val_mk] at hint0
    have hcu_31 : cu_b < 2 ^ 31 := by omega
    let allocR : ℤ := signedBits .w32 tq_raw + 128 * (sz.B : ℤ)
    let c : ℤ := (iter : ℤ) * paramInt L 640 .w64 +
      ((cu_b + 128 * (cid.y : ℤ)) + 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ)) * ((sz.H : ℤ) * 128) +
      (cid.z : ℤ) * 128 + (32 * g + t % 32 : ℕ)
    have hrow_lt : (cu_b + 128 * (cid.y : ℤ)) + 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ) < allocR := by
      dsimp only [allocR]; omega
    have hsub_lt : ((cu_b + 128 * (cid.y : ℤ)) + 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (32 * g + t % 32 : ℕ) < allocR * (sz.H : ℤ) * 128 := by
      have hrow1 : (cu_b + 128 * (cid.y : ℤ)) + 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ) + 1 ≤ allocR := hrow_lt
      have hcz1 : (cid.z : ℤ) + 1 ≤ (sz.H : ℤ) := by omega
      have hcol1 : ((32 * g + t % 32 : ℕ) : ℤ) < 128 := by omega
      nlinarith
    have hc0 : 0 ≤ c := by dsimp only [c]; positivity
    have hcn : c < (sz.Nsplit : ℤ) * allocR * (sz.H : ℤ) * 128 := by
      dsimp only [c]
      rcases hsplit with hs_eq | ⟨hns1, hs0⟩
      · rw [hs_eq]
        have hit1 : (iter : ℤ) + 1 ≤ (sz.Nsplit : ℤ) := hiter_lt
        have halloc_nn : 0 ≤ allocR := by dsimp only [allocR]; omega
        have hblk_nn : 0 ≤ allocR * (sz.H : ℤ) * 128 := by positivity
        nlinarith
      · rw [hs0, hns1]; simp only [mul_zero, zero_add, Nat.cast_one, one_mul]; exact hsub_lt
    refine ⟨_, haddr cid t iter hcx hcy hcz ht (cu_b + 128 * (cid.y : ℤ)) (Or.inr ⟨cu_b, hcu, hc0_b, hcu_31, hint0, rfl⟩), by decide, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    have hstart_eq : ((paramInt L 504 .w64 + ((iter : ℤ) * paramInt L 640 .w64 +
        ((cu_b + 128 * (cid.y : ℤ)) + 64 * (cid.x : ℤ) + (8 * q + t / 32 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (32 * g + t % 32 : ℕ)) * 4) % 2 ^ 64) =
        ((paramInt L 504 .w64 + c * 4) - (0 : ℕ) * Width.w32.bytes) % 2 ^ 64 := by
      simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, c]
    refine ⟨Or.inl ⟨hhasBuf, paramInt L 504 .w64 + c * 4, .w32, hbufCell c hc0 hcn, rfl, hstart_eq⟩, ?_⟩
    intro e he
    simp only [bumpLast, Nat.cast_zero, add_zero] at he
    have hev := heval_e e (iter : ℤ) (cid.y : ℤ) (64 * (cid.x : ℤ) + readRowBase q t) (cid.z : ℤ) (readColVal q g t) cu_b he hc0_b hcu_31 hint0
    rw [hrowZ, hcolZ] at hev
    have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer (paramInt L 504 .w64 + c * 4) (.float .fp32)) := by
      convert hev using 3
      dsimp only [c]; ring
    exact ⟨paramInt L 504 .w64 + c * 4, .float .fp32, .w32, hev', rfl, rfl, hstart_eq, Or.inl rfl⟩

private theorem eval_wTerm_add {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (ht : t < 256)
    (q : Nat) (hq : q < 8) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const (8 * q : Nat)) t365) =
      some ((8 * q + t / 32 : ℕ) : ℤ) := by
  rw [evalInt_add64 (bas := .s) (evalInt_const env M₀ _) (eval_t365 M₀ he ht)]
  push_cast
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

set_option maxHeartbeats 8000000 in
theorem read_events_land : summary.ReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hM _ hpre _ r hr
  by_cases hnx : 0 < L.nctaid.x
  swap
  · have hmem : r ∈ summary.reads := hr
    rw [summary_eq] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact trivial
    · exact trivial
    all_goals (intro cid t hgrid; exact absurd hgrid.1 (by omega))
  have F := launch_pre_facts hL hM hpre (lq_pos_of_nctaid_pos hL hpre hnx)
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have hw0 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t365 = some ((8 * 0 + t / 32 : ℕ) : ℤ) :=
    fun cid t iter ht => by simpa using eval_t365 M₀ (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht
  have hw1 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t378 = some ((8 * 1 + t / 32 : ℕ) : ℤ) :=
    fun cid t iter ht => eval_wTerm_add (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht 1 (by decide)
  have hw2 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t388 = some ((8 * 2 + t / 32 : ℕ) : ℤ) :=
    fun cid t iter ht => eval_wTerm_add (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht 2 (by decide)
  have hw3 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t396 = some ((8 * 3 + t / 32 : ℕ) : ℤ) :=
    fun cid t iter ht => eval_wTerm_add (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht 3 (by decide)
  have hw4 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t404 = some ((8 * 4 + t / 32 : ℕ) : ℤ) :=
    fun cid t iter ht => eval_wTerm_add (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht 4 (by decide)
  have hw5 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t412 = some ((8 * 5 + t / 32 : ℕ) : ℤ) :=
    fun cid t iter ht => eval_wTerm_add (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht 5 (by decide)
  have hw6 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t420 = some ((8 * 6 + t / 32 : ℕ) : ℤ) :=
    fun cid t iter ht => eval_wTerm_add (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht 6 (by decide)
  have hw7 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t427 = some ((8 * 7 + t / 32 : ℕ) : ℤ) :=
    fun cid t iter ht => eval_wTerm_add (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht 7 (by decide)
  have hcg0 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t374 = some ((32 * 0 : ℕ) : ℤ) :=
    fun cid t iter ht => eval_t374 M₀ (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht
  have hcg1 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t434 = some ((32 * 1 : ℕ) : ℤ) :=
    fun cid t iter ht => eval_t434 M₀ (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht
  have hcg2 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t446 = some ((32 * 2 : ℕ) : ℤ) :=
    fun cid t iter ht => eval_t446 M₀ (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht
  have hcg3 : ∀ cid t iter (ht : t < 256), evalInt (cutIterEnv cuts L cid t (some readLoopSummary) iter) M₀ t447 = some ((32 * 3 : ℕ) : ℤ) :=
    fun cid t iter ht => eval_t447 M₀ (envAgrees_cutIterEnv cuts L cid t (some readLoopSummary) iter) ht
  rcases hr with rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact trivial
  · exact trivial
  -- Group 0 (g = 0, q = 0..7)
  · refine read_dqa_lands_helper F cuts 162 t357 t365 t374 0 0 (by decide) (by decide) hw0 hcg0 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 164 t377 t378 t374 1 0 (by decide) (by decide) hw1 hcg0 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 166 t387 t388 t374 2 0 (by decide) (by decide) hw2 hcg0 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 168 t395 t396 t374 3 0 (by decide) (by decide) hw3 hcg0 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 170 t403 t404 t374 4 0 (by decide) (by decide) hw4 hcg0 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 172 t411 t412 t374 5 0 (by decide) (by decide) hw5 hcg0 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 174 t419 t420 t374 6 0 (by decide) (by decide) hw6 hcg0 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 176 _ t427 t374 7 0 (by decide) (by decide) hw7 hcg0 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.1]; congr 1; congr 1; push_cast; ring
  -- Group 1 (g = 1, q = 0..7)
  · refine read_dqa_lands_helper F cuts 178 _ t365 t434 0 1 (by decide) (by decide) hw0 hcg1 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).1 (evalInt_const _ M₀ 128), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 180 _ t378 t434 1 1 (by decide) (by decide) hw1 hcg1 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.1 (evalInt_const _ M₀ 128), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 182 t436 t388 t434 2 1 (by decide) (by decide) hw2 hcg1 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 184 t438 t396 t434 3 1 (by decide) (by decide) hw3 hcg1 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 186 t440 t404 t434 4 1 (by decide) (by decide) hw4 hcg1 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 188 t442 t412 t434 5 1 (by decide) (by decide) hw5 hcg1 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.2.1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 190 t444 t420 t434 6 1 (by decide) (by decide) hw6 hcg1 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.2.2.1]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 192 t445 t427 t434 7 1 (by decide) (by decide) hw7 hcg1 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [(eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.2.2.2]; congr 1; congr 1; push_cast; ring
  -- Group 2 (g = 2, q = 0..7)
  · refine read_dqa_lands_helper F cuts 194 _ t365 t446 0 2 (by decide) (by decide) hw0 hcg2 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).1 (evalInt_const _ M₀ 256), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 196 _ t378 t446 1 2 (by decide) (by decide) hw1 hcg2 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.1 (evalInt_const _ M₀ 256), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 198 _ t388 t446 2 2 (by decide) (by decide) hw2 hcg2 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.1 (evalInt_const _ M₀ 128), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 200 _ t396 t446 3 2 (by decide) (by decide) hw3 hcg2 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.1 (evalInt_const _ M₀ 128), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 202 _ t404 t446 4 2 (by decide) (by decide) hw4 hcg2 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.1 (evalInt_const _ M₀ 128), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 204 _ t412 t446 5 2 (by decide) (by decide) hw5 hcg2 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.2.1 (evalInt_const _ M₀ 128), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 206 _ t420 t446 6 2 (by decide) (by decide) hw6 hcg2 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.2.2.1 (evalInt_const _ M₀ 128), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 208 _ t427 t446 7 2 (by decide) (by decide) hw7 hcg2 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.2.2.2 (evalInt_const _ M₀ 128), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  -- Group 3 (g = 3, q = 0..7)
  · refine read_dqa_lands_helper F cuts 210 _ t365 t447 0 3 (by decide) (by decide) hw0 hcg3 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).1 (evalInt_const _ M₀ 384), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 212 _ t378 t447 1 3 (by decide) (by decide) hw1 hcg3 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.1 (evalInt_const _ M₀ 384), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 214 _ t388 t447 2 3 (by decide) (by decide) hw2 hcg3 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.1 (evalInt_const _ M₀ 256), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 216 _ t396 t447 3 3 (by decide) (by decide) hw3 hcg3 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.1 (evalInt_const _ M₀ 256), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 218 _ t404 t447 4 3 (by decide) (by decide) hw4 hcg3 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.1 (evalInt_const _ M₀ 256), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 220 _ t412 t447 5 3 (by decide) (by decide) hw5 hcg3 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.2.1 (evalInt_const _ M₀ 256), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 222 _ t420 t447 6 3 (by decide) (by decide) hw6 hcg3 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.2.2.1 (evalInt_const _ M₀ 256), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring
  · refine read_dqa_lands_helper F cuts 224 _ t427 t447 7 3 (by decide) (by decide) hw7 hcg3 fun cid t iter hcx hcy hcz ht dr hdr => ?_
    rw [evalInt_add64 (bas := .b) (eval_dqa_addr_base F cuts cid t iter hcx hcy hcz ht hdr).2.2.2.2.2.2.2.2.2.2.2.2.2 (evalInt_const _ M₀ 256), Int.emod_add_emod]; congr 1; congr 1; push_cast; ring

/-! ## 8. Proof of `elements_written` -/

private def mkWriterThread (x : SymTerm) : SymTerm :=
  SymTerm.app2 (.ibin .or ⟨.u, .w64⟩)
    (SymTerm.app2 (.ibin .or ⟨.u, .w64⟩)
      (SymTerm.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (SymTerm.app2 (.shl ⟨.u, .w64⟩)
          (SymTerm.app2 (.ibin .and ⟨.u, .w64⟩) (SymTerm.app2 (.shr ⟨.u, .w64⟩) x (.const 4)) (.const 7))
          (.const 0)))
      t35)
    (.const 0)

private theorem eval_writer_cta_and_thread {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (cuts : CutVal)
    {b i h d : Nat} (hb : b < sz.B) (hi : (i : ℤ) < paramInt L 180 .w32) (hh : h < sz.H) (hd : d < 128) :
    let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (i : ℤ), (h : ℤ), (d : ℤ)])
    evalInt env M₀ t29 = some (h : ℤ) ∧
    evalInt env M₀ t31 = some ((i / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t32 = some (b : ℤ) ∧
    (d < 64 → d % 8 < 4 → evalInt env M₀ t36 = some ((((i % 64) % 32) * 8 + (d % 64) / 8 : ℕ) : ℤ)) ∧
    (d < 64 → 4 ≤ d % 8 → evalInt env M₀ t44 = some ((((i % 64) % 32) * 8 + (d % 64) / 8 : ℕ) : ℤ)) ∧
    (64 ≤ d → d % 8 < 4 → evalInt env M₀ t52 = some ((((i % 64) % 32) * 8 + (d % 64) / 8 : ℕ) : ℤ)) ∧
    (64 ≤ d → 4 ≤ d % 8 → evalInt env M₀ t57 = some ((((i % 64) % 32) * 8 + (d % 64) / 8 : ℕ) : ℤ)) := by
  dsimp only
  let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (i : ℤ), (h : ℤ), (d : ℤ)])
  have hB := F.hB_lt; have hH := F.hH_lt; have hlq := F.hlq
  have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg _
  have hi0 : (0 : ℤ) ≤ i := Nat.cast_nonneg _
  have hh0 : (0 : ℤ) ≤ h := Nat.cast_nonneg _
  have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg _
  have ho0 : evalInt env M₀ (.var (.outIndex 0)) = some (b : ℤ) := rfl
  have ho1 : evalInt env M₀ (.var (.outIndex 1)) = some (i : ℤ) := rfl
  have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (h : ℤ) := rfl
  have ho3 : evalInt env M₀ (.var (.outIndex 3)) = some (d : ℤ) := rfl
  have ht29 : evalInt env M₀ t29 = some (h : ℤ) := by
    unfold t29
    have hm := evalInt_mulLo64 (bas := .s) ho2 (evalInt_const env M₀ 2)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
    rw [evalInt_div_u64 2 hm (by omega) (by omega) (by decide)]
    congr 1; omega
  have ht30 : evalInt env M₀ t30 = some (2 * (i : ℤ)) := by
    unfold t30
    rw [evalInt_mulLo64 (bas := .s) ho1 (evalInt_const env M₀ 2), show (i : ℤ) * 2 = 2 * (i : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have ht31 : evalInt env M₀ t31 = some ((i / 64 : ℕ) : ℤ) := by
    unfold t31
    rw [evalInt_div_u64 128 ht30 (by omega) (by omega) (by decide)]
    congr 1; omega
  have ht0 : evalInt env M₀ t0 = some (if paramInt L 224 .w64 = 0 then 1 else 0) := by
    unfold t0
    have hp224 : evalInt env M₀ (.var (.param 224 .w64)) = some (paramInt L 224 .w64) := by
      simp [env, withCutVal, atIndices, launchEnv, threadEnv, evalInt, SymTerm.evalVal, F.hload_224]
    rw [evalInt_setp_s64 hp224 (evalInt_const env M₀ 0)]
    simp only [Cmp.eval, decide_eq_true_eq, show toSigned .w64 0 = 0 by decide,
      toSigned_w64_eq_zero_iff F.hp_cu_fit.1 F.hp_cu_fit.2]
  have ht32 : evalInt env M₀ t32 = some (b : ℤ) := by
    unfold t32
    by_cases hcu : paramInt L 224 .w64 = 0
    · simp only [hcu, ↓reduceIte] at ht0
      rw [evalInt, evalVal_selp_true (evalVal_of_evalInt ht0), ← evalInt]
      have hm := evalInt_mulLo64 (bas := .s) ho0 (evalInt_const env M₀ 2)
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
      rw [evalInt_div_u64 2 hm (by omega) (by omega) (by decide)]; congr 1; omega
    · simp only [hcu, ↓reduceIte] at ht0
      rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht0), ← evalInt]
      have hm := evalInt_mulLo64 (bas := .s) ho0 (evalInt_const env M₀ 4)
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
      rw [evalInt_div_u64 4 hm (by omega) (by omega) (by decide)]; congr 1; omega
  have ht34 : evalInt env M₀ t34 = some ((2 * (i % 64) : ℕ) : ℤ) := by
    unfold t34
    rw [evalInt_rem_u64 128 ht30 (by omega) (by decide) (by decide)]
    congr 1; omega
  have ht35 : evalInt env M₀ t35 = some ((((i % 64) % 32) * 8 : ℕ) : ℤ) := by
    unfold t35
    have hshr := evalInt_shr_u64 1 1 (by decide) (by decide) ht34 (Nat.cast_nonneg _) (by omega)
    have hdiv2 : ((2 * (i % 64) : ℕ) : ℤ) / 2 ^ 1 = ((i % 64 : ℕ) : ℤ) := by omega
    rw [hdiv2] at hshr
    have hand := evalInt_and_u64 31 hshr (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (31 : ℤ).toNat = 31 by decide,
      nat_and_31_eq_mod (i % 64) (Nat.mod_lt _ (by decide))] at hand
    rw [evalInt_shl64_lit (bas := .u) 3 3 (by decide) (by decide) hand,
        show ((i % 64 % 32 : ℕ) : ℤ) * 2 ^ 3 = (((i % 64 % 32) * 8 : ℕ) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have ht33 : evalInt env M₀ t33 = some ((2 * (d - d % 4) : ℕ) : ℤ) := by
    unfold t33
    have hm1 := evalInt_mulLo64 (bas := .s) ho3 (evalInt_const env M₀ 2)
    have hzm : evalInt env M₀ (.app2 (.zbin .emod .int) (.var (.outIndex 3)) (.const 4)) = some ((d % 4 : ℕ) : ℤ) := by
      rw [evalInt, SymTerm.evalVal]
      simp only [Option.bind_eq_bind, evalVal_of_evalInt ho3, SymTerm.evalVal, Option.bind_some,
        fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.map_some, Option.some.injEq]
      exact_mod_cast rfl
    have hm2 := evalInt_mulLo64 (bas := .s) hzm (evalInt_const env M₀ (-2))
    rw [evalInt_add64 (bas := .s) hm1 hm2]
    congr 1
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    have hval : (d : ℤ) * 2 + ((d % 4 : ℕ) : ℤ) * (-2) = ((2 * (d - d % 4) : ℕ) : ℤ) := by omega
    rw [hval, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have eval_wt : ∀ (x : SymTerm) (u : Nat), u < 8 → evalInt env M₀ x = some ((16 * u : ℕ) : ℤ) →
      evalInt env M₀ (mkWriterThread x) = some ((((i % 64) % 32) * 8 + u : ℕ) : ℤ) := by
    intro x u hu hx
    unfold mkWriterThread
    have hshr := evalInt_shr_u64 4 4 (by decide) (by decide) hx (Nat.cast_nonneg _) (by omega)
    have hdiv16 : ((16 * u : ℕ) : ℤ) / 2 ^ 4 = (u : ℤ) := by omega
    rw [hdiv16] at hshr
    have hand := evalInt_and_u64 7 hshr (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (7 : ℤ).toNat = 7 by decide, nat_and_7_of_lt8 u hu] at hand
    have hshl := evalInt_shl64_lit (bas := .u) 0 0 (by decide) (by decide) hand
    simp only [pow_zero, mul_one, Int.emod_eq_of_lt (Nat.cast_nonneg u) (by omega : (u : ℤ) < 2 ^ 64)] at hshl
    have hor1 := evalInt_or_u64 (evalInt_const env M₀ 0) hshl (by decide) (by decide) (Nat.cast_nonneg _) (by omega)
    simp only [show (0 : ℤ).toNat = 0 by decide, Int.toNat_natCast, Nat.zero_or] at hor1
    have hor2 := evalInt_or_u64 hor1 ht35 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
    simp only [Int.toNat_natCast] at hor2
    rw [Nat.or_comm, or_eq_add_of_dvd 3 ⟨(i % 64) % 32, by ring⟩ hu] at hor2
    have hor3 := evalInt_or_u64 hor2 (evalInt_const env M₀ 0) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 by decide, Nat.or_zero] at hor3
    exact hor3
  have hsub_u64 : ∀ (off u : Nat), off ≤ 2 * (d - d % 4) → 2 * (d - d % 4) - off = 16 * u →
      evalInt env M₀ (.app2 (.ibin .sub ⟨.u, .w64⟩) t33 (.const (off : ℤ))) = some ((16 * u : ℕ) : ℤ) := by
    intro off u hle heq
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt ht33, SymTerm.evalVal, Option.bind_some,
      fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some, Option.some.injEq]
    have h1 : ((2 * (d - d % 4) : ℕ) : ℤ) - (off : ℤ) = ((16 * u : ℕ) : ℤ) := by omega
    rw [h1, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  refine ⟨ht29, ht31, ht32, ?_, ?_, ?_, ?_⟩
  · intro hd64 hd4
    change evalInt env M₀ (mkWriterThread t33) = _
    apply eval_wt t33 ((d % 64) / 8) (by omega)
    rw [ht33]; congr 1; omega
  · intro hd64 hd4
    change evalInt env M₀ (mkWriterThread t43) = _
    apply eval_wt t43 ((d % 64) / 8) (by omega)
    unfold t43; exact hsub_u64 8 ((d % 64) / 8) (by omega) (by omega)
  · intro hd64 hd4
    change evalInt env M₀ (mkWriterThread t51) = _
    apply eval_wt t51 ((d % 64) / 8) (by omega)
    unfold t51; exact hsub_u64 128 ((d % 64) / 8) (by omega) (by omega)
  · intro hd64 hd4
    change evalInt env M₀ (mkWriterThread t56) = _
    apply eval_wt t56 ((d % 64) / 8) (by omega)
    unfold t56; exact hsub_u64 136 ((d % 64) / 8) (by omega) (by omega)

set_option maxHeartbeats 8000000 in
theorem elements_written : summary.ElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k _ L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  dsimp only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rcases k with _ | _ | k
  swap; · nomatch hview
  swap; · nomatch hview
  injection hview with hv_eq; subst hv_eq
  rcases idx with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
  have F := launch_pre_facts hL hM hpre (lq_pos_of_elem hL hpre b_f (by exact lt_of_le_of_lt (Nat.zero_le _) i_f.isLt))
  change ∃ w ∈ summary.writes, w.elem.view = 0 ∧ ∃ cid t iter,
    w.writerAt L M₀ cuts [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] = some (cid, t, iter) ∧
    InGrid L summary.ntid cid t ∧
    LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
    HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
    runPos [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] w.span < w.span ∧
    (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
      (bumpLast · (runPos [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] w.span)) =
      some [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]
  have hb_lt : (b_f : ℕ) < sz.B := b_f.isLt
  have hi_seq : (i_f : ℕ) < sz.seqlen_q b_f := i_f.isLt
  have hh_lt : (h_f : ℕ) < sz.H := h_f.isLt
  have hd_D : (d_f : ℕ) < sz.D := d_f.isLt
  have hD_le128 := F.hD_bounds.2.1
  have hd_128 : (d_f : ℕ) < 128 := by omega
  have hseq_le : (sz.seqlen_q b_f : ℤ) ≤ paramInt L 180 .w32 := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · rw [(F.h_cu_zero hcu).2.2.1 b_f]
    · obtain ⟨_, _, _, _, _, _, hall⟩ := F.h_cu_nz hcu
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hle⟩ := hall b_f
      exact hle
  have hi_lq : ((i_f : ℕ) : ℤ) < paramInt L 180 .w32 := by omega
  obtain ⟨ht29, ht31, ht32, hwt0, hwt1, hwt2, hwt3⟩ :=
    eval_writer_cta_and_thread F cuts hb_lt hi_lq hh_lt hd_128
  let cid : Dim3 := ⟨(i_f : ℕ) / 64, (b_f : ℕ), (h_f : ℕ)⟩
  let tid : Nat := (((i_f : ℕ) % 64) % 32) * 8 + ((d_f : ℕ) % 64) / 8
  have htid_lt : tid < 256 := by dsimp only [tid]; omega
  have hcx : cid.x < L.nctaid.x := by
    dsimp only [cid]; have := F.hgx; omega
  have hcy : cid.y < sz.B := hb_lt
  have hcz : cid.z < sz.H := hh_lt
  have hingrid : InGrid L summary.ntid cid tid :=
    ⟨hcx, F.hgy.symm ▸ hcy, F.hgz.symm ▸ hcz, summary_ntid.symm ▸ htid_lt⟩
  have he := envAgrees_cutIterEnv cuts L cid tid none 0
  obtain ⟨ht22, _, _, ht26, ht27, ht63⟩ := eval_t22_t23_t24_t26_t27_t63 F he hcx hcy hcz htid_lt
  obtain ⟨hg15, hg48, hg61, hg65⟩ := holdsIn_write_guards F he hcx hcy htid_lt
  have htid_div8 : tid / 8 = ((i_f : ℕ) % 64) % 32 := by dsimp only [tid]; omega
  have htid_mod8 : tid % 8 = ((d_f : ℕ) % 64) / 8 := by dsimp only [tid]; omega
  have hrun_lt : runPos [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] 4 < 4 := by
    simp only [runPos, List.getLastD_cons, List.getLastD_nil]; omega
  have hwriterAt_mk : ∀ (w : WriteEventSummary),
      w.loop = none →
      w.writerCta = [(.sreg .ctaidZ, t29), (.sreg .ctaidX, t31), (.sreg .ctaidY, t32)] →
      evalInt (withCutVal cuts (atIndices (launchEnv L) [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)])) M₀ w.writerThread = some (tid : ℤ) →
      w.writerAt L M₀ cuts [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] = some (cid, tid, 0) := by
    intro w hwl hwcta hwth
    have hlx : List.lookup (Var.sreg .ctaidX) [(Var.sreg .ctaidZ, t29), (Var.sreg .ctaidX, t31), (Var.sreg .ctaidY, t32)] = some t31 := rfl
    have hly : List.lookup (Var.sreg .ctaidY) [(Var.sreg .ctaidZ, t29), (Var.sreg .ctaidX, t31), (Var.sreg .ctaidY, t32)] = some t32 := rfl
    have hlz : List.lookup (Var.sreg .ctaidZ) [(Var.sreg .ctaidZ, t29), (Var.sreg .ctaidX, t31), (Var.sreg .ctaidY, t32)] = some t29 := rfl
    rw [WriteEventSummary.writerAt, hwl, hwcta]
    simp only [hlx, hly, hlz, hwth, ht29, ht31, ht32, Option.map_some, Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast]
    rfl
  rw [summary_eq]
  by_cases hri : (i_f : ℕ) % 64 < 32
  · have hrow_eq : 64 * (cid.x : ℤ) + (tid / 8 : ℕ) = (i_f : ℤ) := by
      dsimp only [cid]; rw [htid_div8]; omega
    by_cases hd64 : (d_f : ℕ) < 64
    · by_cases hd4 : (d_f : ℕ) % 8 < 4
      · refine ⟨_, List.Mem.head _, rfl, cid, tid, 0, hwriterAt_mk _ rfl rfl (hwt0 hd64 hd4), hingrid, rfl, ?_, hrun_lt, ?_⟩
        · exact hg15.mpr ⟨by rw [hrow_eq]; exact_mod_cast hi_seq, by rw [htid_mod8]; omega⟩
        · rw [indicesAt_4_eq ht22 ht26 ht27 (eval_t28 M₀ he htid_lt)]
          simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
          exact ⟨rfl, hrow_eq, rfl, by rw [htid_mod8]; omega⟩
      · have hd4' : 4 ≤ (d_f : ℕ) % 8 := by omega
        refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, cid, tid, 0, hwriterAt_mk _ rfl rfl (hwt1 hd64 hd4'), hingrid, rfl, ?_, hrun_lt, ?_⟩
        · exact hg15.mpr ⟨by rw [hrow_eq]; exact_mod_cast hi_seq, by rw [htid_mod8]; omega⟩
        · rw [indicesAt_4_eq ht22 ht26 ht27 (eval_t42 M₀ he htid_lt)]
          simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
          exact ⟨rfl, hrow_eq, rfl, by rw [htid_mod8]; omega⟩
    · have hd64' : 64 ≤ (d_f : ℕ) := by omega
      by_cases hd4 : (d_f : ℕ) % 8 < 4
      · refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, cid, tid, 0, hwriterAt_mk _ rfl rfl (hwt2 hd64' hd4), hingrid, rfl, ?_, hrun_lt, ?_⟩
        · exact hg48.mpr ⟨by rw [hrow_eq]; exact_mod_cast hi_seq, by rw [htid_mod8]; omega⟩
        · rw [indicesAt_4_eq ht22 ht26 ht27 (eval_t50 M₀ he htid_lt)]
          simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
          exact ⟨rfl, hrow_eq, rfl, by rw [htid_mod8]; omega⟩
      · have hd4' : 4 ≤ (d_f : ℕ) % 8 := by omega
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, cid, tid, 0, hwriterAt_mk _ rfl rfl (hwt3 hd64' hd4'), hingrid, rfl, ?_, hrun_lt, ?_⟩
        · exact hg48.mpr ⟨by rw [hrow_eq]; exact_mod_cast hi_seq, by rw [htid_mod8]; omega⟩
        · rw [indicesAt_4_eq ht22 ht26 ht27 (eval_t55 M₀ he htid_lt)]
          simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
          exact ⟨rfl, hrow_eq, rfl, by rw [htid_mod8]; omega⟩
  · have hrow_eq : 64 * (cid.x : ℤ) + 32 + (tid / 8 : ℕ) = (i_f : ℤ) := by
      dsimp only [cid]; rw [htid_div8]; omega
    by_cases hd64 : (d_f : ℕ) < 64
    · by_cases hd4 : (d_f : ℕ) % 8 < 4
      · refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), rfl, cid, tid, 0, hwriterAt_mk _ rfl rfl (hwt0 hd64 hd4), hingrid, rfl, ?_, hrun_lt, ?_⟩
        · exact hg61.mpr ⟨by rw [hrow_eq]; exact_mod_cast hi_seq, by rw [htid_mod8]; omega⟩
        · rw [indicesAt_4_eq ht22 ht63 ht27 (eval_t28 M₀ he htid_lt)]
          simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
          exact ⟨rfl, hrow_eq, rfl, by rw [htid_mod8]; omega⟩
      · have hd4' : 4 ≤ (d_f : ℕ) % 8 := by omega
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), rfl, cid, tid, 0, hwriterAt_mk _ rfl rfl (hwt1 hd64 hd4'), hingrid, rfl, ?_, hrun_lt, ?_⟩
        · exact hg61.mpr ⟨by rw [hrow_eq]; exact_mod_cast hi_seq, by rw [htid_mod8]; omega⟩
        · rw [indicesAt_4_eq ht22 ht63 ht27 (eval_t42 M₀ he htid_lt)]
          simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
          exact ⟨rfl, hrow_eq, rfl, by rw [htid_mod8]; omega⟩
    · have hd64' : 64 ≤ (d_f : ℕ) := by omega
      by_cases hd4 : (d_f : ℕ) % 8 < 4
      · refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), rfl, cid, tid, 0, hwriterAt_mk _ rfl rfl (hwt2 hd64' hd4), hingrid, rfl, ?_, hrun_lt, ?_⟩
        · exact hg65.mpr ⟨by rw [hrow_eq]; exact_mod_cast hi_seq, by rw [htid_mod8]; omega⟩
        · rw [indicesAt_4_eq ht22 ht63 ht27 (eval_t50 M₀ he htid_lt)]
          simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
          exact ⟨rfl, hrow_eq, rfl, by rw [htid_mod8]; omega⟩
      · have hd4' : 4 ≤ (d_f : ℕ) % 8 := by omega
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), rfl, cid, tid, 0, hwriterAt_mk _ rfl rfl (hwt3 hd64' hd4'), hingrid, rfl, ?_, hrun_lt, ?_⟩
        · exact hg65.mpr ⟨by rw [hrow_eq]; exact_mod_cast hi_seq, by rw [htid_mod8]; omega⟩
        · rw [indicesAt_4_eq ht22 ht63 ht27 (eval_t55 M₀ he htid_lt)]
          simp only [Option.map_some, Option.some.injEq, bumpLast, runPos, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
          exact ⟨rfl, hrow_eq, rfl, by rw [htid_mod8]; omega⟩

/-! ## 9. Packaged Top-Level Structural Bundle & Axiom Audit -/

theorem all_structural : summary.AllStructural (memSpec (𝕜 := 𝕜)) :=
  StructuralSummary.AllStructural.of_goals (memSpec (𝕜 := 𝕜)) summary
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

end FA_2.flash_bwd_convert_dq_kernel.«0a3cf1ea0b».Structural
