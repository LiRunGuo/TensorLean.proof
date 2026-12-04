import FA2.flash_bwd_dot_do_o_kernel.sm100_eb7de73db1.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for `flash_bwd_dot_do_o_kernel` (`sm100_eb7de73db1`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN5flash25flash_bwd_dot_do_o_kernelILb1E23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EEEEvNS_16Flash_bwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
  (flash_bwd_dot_do_o_kernel_spec flash_bwd_dot_do_o_kernel_In dqAccumRow dqAccumCol)

namespace FA_2.flash_bwd_dot_do_o_kernel.sm100_eb7de73db1.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0)
private def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4))
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t1) (SymTerm.const 4)
private def t3 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0)
private def t4 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.const 4294967295) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t1))
private def t5 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t2)) (t4)) (SymTerm.var (Var.param 180 (Width.w32)))
private def t6 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6)
private def t7 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (t5) (t6))
private def t8 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7)) (SymTerm.const 0)))
private def t9 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)
private def t10 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t9)
private def t11 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 96 (Width.w32)))
private def t12 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t11)
private def t13 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.const 4294967295)
private def t14 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 7)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 624 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t10) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t12) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.var (Var.sreg (SReg.ctaidZ)))) (SymTerm.var (Var.param 196 (Width.w32)))) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.const 7)) (SymTerm.var (Var.param 212 (Width.w32)))) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t13) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 196 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY)))) (t4)) (t14)))) (t6)))) (SymTerm.const 2))
private def t16 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 464 (Width.w8))) (SymTerm.const 0)
private def t17 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t18 : SymTerm := SymTerm.app1 (Fn1.pnot) (t16)
private def t19 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t18) (t13)) (t3)
private def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 64)
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t20) (t10)
private def t22 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const (-128))
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t17) (SymTerm.const 128)
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)) (SymTerm.const 4)
private def t26 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (t3)
private def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 4)
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.const 256)
private def t29 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t18) (t3)
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 512)
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4)
private def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.const 512)
private def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t30) (t27)) (t32)
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 256)
private def t35 : SymTerm := SymTerm.app1 (Fn1.pnot) (t3)
private def t36 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (t35)
private def t37 : SymTerm := SymTerm.app3 (Fn3.selp) (t26) (t28) (SymTerm.app3 (Fn3.selp) (t29) (t34) (SymTerm.app3 (Fn3.selp) (t36) (t28) (t34)))
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.const 256)
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 2)) (SymTerm.const 31)) (SymTerm.const 3))) (SymTerm.const 0)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 256)
private def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 2)) (SymTerm.const 31)) (SymTerm.const 3))) (SymTerm.const 0)
private def t42 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t26) (t36)
private def t43 : SymTerm := SymTerm.app3 (Fn3.selp) (t42) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t39) (SymTerm.const 256)) (SymTerm.const 1)
private def t44 : SymTerm := SymTerm.app3 (Fn3.selp) (t42) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 4)) (SymTerm.const 0)) (SymTerm.const 1)
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 128)) (SymTerm.const 2)
private def t46 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t29) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t18) (t35))
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t20)) (t10)
private def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 128)
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.const 2)) (SymTerm.const 31)) (SymTerm.const 3))) (SymTerm.const 0)
private def t50 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.const 4294967295)
private def t51 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.param 204 (Width.w32)))
private def t52 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t4)
private def t53 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t54 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 204 (Width.w32)))
private def t55 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t54)
private def t56 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t6)
private def t57 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)) (SymTerm.const 60)
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 504 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t50) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t51) (t52)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 196 (Width.w32)))) (t53)) (t11)) (t54))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t55) (SymTerm.var (Var.sreg (SReg.ctaidZ)))))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t3) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t14))) (t56)) (t51))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t55) (t12)) (t57) (t58)))) (SymTerm.const 2))
private def t60 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t58)
private def t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t60) (SymTerm.const 32)
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.const 4)
private def t63 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t57)
private def t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t63) (SymTerm.const 64)
private def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t64) (SymTerm.const 32)
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t65) (SymTerm.const 16)) (SymTerm.const 8)
private def t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t65) (SymTerm.const 16)
private def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t67) (SymTerm.const 8)
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 2)) (SymTerm.const 16)
private def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t64) (SymTerm.const 32)) (SymTerm.const 32)
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t63) (SymTerm.const 64))) (SymTerm.const 64)
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t62) (t66)) (t69)) (t70)) (t71)
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t67) (SymTerm.const 8)
private def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.const 4)) (SymTerm.const 2)
private def t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 2)) (SymTerm.const 8)
private def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t73) (t74)) (t75)
private def t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t60) (SymTerm.const 32)
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t77) (SymTerm.const 32)
private def t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 8)) (SymTerm.const 4)) (SymTerm.const 8)
private def t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 64)
private def t81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t80) (SymTerm.const 32)) (SymTerm.const 128)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t80) (SymTerm.const 8)) (SymTerm.const 2)) (SymTerm.const 64)
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.const 32)
private def t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t80) (SymTerm.const 16)) (SymTerm.const 2)) (SymTerm.const 4)
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 64)) (SymTerm.const 256)
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t79) (t81)) (t82)) (t83)) (t84)) (t85)
private def t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t30) (t79)) (t81)) (t82)) (t83)) (t84)) (t85)) (t32)
private def t88 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t86) (SymTerm.const 256)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t87) (SymTerm.const 256))
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.const 4)
private def t90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t80) (SymTerm.const 8)) (SymTerm.const 16)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.const 4)) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 32)) (SymTerm.const 128))
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))
private def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t86) (SymTerm.const 256)
private def t93 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t92) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 4)
private def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t91) (t93)) (SymTerm.const 0)
private def t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t87) (SymTerm.const 256)
private def t96 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 4)
private def t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t91) (t96)) (SymTerm.const 0)
private def t98 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t94) (SymTerm.const 256)) (SymTerm.const 1)
private def t99 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t92) (SymTerm.const 4)) (SymTerm.const 0)) (SymTerm.const 1)
private def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t92) (SymTerm.const 64)) (SymTerm.const 4)
private def t101 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t100) (SymTerm.const 0)) (SymTerm.const 1)
private def t102 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t94) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t60)
private def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t103) (SymTerm.const 32)
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t104) (SymTerm.const 4)
private def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t105) (t66)) (t69)) (t70)) (t71)
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t104) (SymTerm.const 4)) (SymTerm.const 2)
private def t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t73) (t107)) (t75)
private def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t103) (SymTerm.const 32)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t109) (SymTerm.const 32)
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.const 4)
private def t112 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t111) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t112) (t93)) (SymTerm.const 0)
private def t114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t112) (t96)) (SymTerm.const 0)
private def t115 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t113) (SymTerm.const 256)) (SymTerm.const 1)
private def t116 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t111) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t113) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)
private def t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t60)
private def t118 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t117) (SymTerm.const 32)
private def t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t118) (SymTerm.const 4)
private def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t119) (t66)) (t69)) (t70)) (t71)
private def t121 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t118) (SymTerm.const 4)) (SymTerm.const 2)
private def t122 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t73) (t121)) (t75)
private def t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t117) (SymTerm.const 32)
private def t124 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t123) (SymTerm.const 32)
private def t125 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.const 8)
private def t126 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t125) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))
private def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t126) (t93)) (SymTerm.const 0)
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t126) (t96)) (SymTerm.const 0)
private def t129 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t127) (SymTerm.const 256)) (SymTerm.const 1)
private def t130 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t125) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t127) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)
private def t131 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t60)
private def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t131) (SymTerm.const 32)
private def t133 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t132) (SymTerm.const 4)
private def t134 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t133) (t66)) (t69)) (t70)) (t71)
private def t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t132) (SymTerm.const 4)) (SymTerm.const 2)
private def t136 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t73) (t135)) (t75)
private def t137 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t131) (SymTerm.const 32)
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t137) (SymTerm.const 32)
private def t139 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.const 12)
private def t140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t139) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))
private def t141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t140) (t93)) (SymTerm.const 0)
private def t142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t140) (t96)) (SymTerm.const 0)
private def t143 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t141) (SymTerm.const 256)) (SymTerm.const 1)
private def t144 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t139) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t141) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)
private def t145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 204 (Width.w32))) (SymTerm.var (Var.param 96 (Width.w32)))
private def t146 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t59) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t145) (SymTerm.const 2)) (SymTerm.const 16))
private def t147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t63)
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t147) (SymTerm.const 64)
private def t149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t148) (SymTerm.const 32)
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t149) (SymTerm.const 16)) (SymTerm.const 8)
private def t151 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t149) (SymTerm.const 16)
private def t152 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t151) (SymTerm.const 8)
private def t153 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t152) (SymTerm.const 2)) (SymTerm.const 16)
private def t154 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t148) (SymTerm.const 32)) (SymTerm.const 32)
private def t155 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t147) (SymTerm.const 64))) (SymTerm.const 64)
private def t156 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t62) (t150)) (t153)) (t154)) (t155)
private def t157 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t151) (SymTerm.const 8)
private def t158 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t152) (SymTerm.const 2)) (SymTerm.const 8)
private def t159 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t157) (t74)) (t158)
private def t160 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.const 64)
private def t161 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t160) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 4)
private def t162 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t91) (t161)) (SymTerm.const 0)
private def t163 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t100) (SymTerm.const 1)) (SymTerm.const 1)
private def t164 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t105) (t150)) (t153)) (t154)) (t155)
private def t165 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t157) (t107)) (t158)
private def t166 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t112) (t161)) (SymTerm.const 0)
private def t167 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t119) (t150)) (t153)) (t154)) (t155)
private def t168 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t157) (t121)) (t158)
private def t169 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t126) (t161)) (SymTerm.const 0)
private def t170 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t133) (t150)) (t153)) (t154)) (t155)
private def t171 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t157) (t135)) (t158)
private def t172 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t140) (t161)) (SymTerm.const 0)
private def t173 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t145) (SymTerm.const 64)
private def t174 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t146) (t173)
private def t175 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t63)
private def t176 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t175) (SymTerm.const 64)
private def t177 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t176) (SymTerm.const 32)
private def t178 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t177) (SymTerm.const 16)) (SymTerm.const 8)
private def t179 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t177) (SymTerm.const 16)
private def t180 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t179) (SymTerm.const 8)
private def t181 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t180) (SymTerm.const 2)) (SymTerm.const 16)
private def t182 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t176) (SymTerm.const 32)) (SymTerm.const 32)
private def t183 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t175) (SymTerm.const 64))) (SymTerm.const 64)
private def t184 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t62) (t178)) (t181)) (t182)) (t183)
private def t185 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t179) (SymTerm.const 8)
private def t186 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t180) (SymTerm.const 2)) (SymTerm.const 8)
private def t187 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t185) (t74)) (t186)
private def t188 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.const 128)
private def t189 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t188) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 4)
private def t190 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t91) (t189)) (SymTerm.const 0)
private def t191 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t100) (SymTerm.const 2)) (SymTerm.const 1)
private def t192 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t105) (t178)) (t181)) (t182)) (t183)
private def t193 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t185) (t107)) (t186)
private def t194 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t112) (t189)) (SymTerm.const 0)
private def t195 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t119) (t178)) (t181)) (t182)) (t183)
private def t196 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t185) (t121)) (t186)
private def t197 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t126) (t189)) (SymTerm.const 0)
private def t198 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t133) (t178)) (t181)) (t182)) (t183)
private def t199 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t185) (t135)) (t186)
private def t200 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t140) (t189)) (SymTerm.const 0)
private def t201 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t174) (t173)
private def t202 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t63)
private def t203 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t202) (SymTerm.const 64)
private def t204 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t203) (SymTerm.const 32)
private def t205 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t204) (SymTerm.const 16)) (SymTerm.const 8)
private def t206 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t204) (SymTerm.const 16)
private def t207 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t206) (SymTerm.const 8)
private def t208 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t207) (SymTerm.const 2)) (SymTerm.const 16)
private def t209 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t203) (SymTerm.const 32)) (SymTerm.const 32)
private def t210 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t202) (SymTerm.const 64))) (SymTerm.const 64)
private def t211 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t62) (t205)) (t208)) (t209)) (t210)
private def t212 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t206) (SymTerm.const 8)
private def t213 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t207) (SymTerm.const 2)) (SymTerm.const 8)
private def t214 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t212) (t74)) (t213)
private def t215 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.const 192)
private def t216 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t215) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 4)
private def t217 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t91) (t216)) (SymTerm.const 0)
private def t218 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t100) (SymTerm.const 3)) (SymTerm.const 1)
private def t219 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t105) (t205)) (t208)) (t209)) (t210)
private def t220 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t212) (t107)) (t213)
private def t221 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t112) (t216)) (SymTerm.const 0)
private def t222 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t119) (t205)) (t208)) (t209)) (t210)
private def t223 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t212) (t121)) (t213)
private def t224 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t126) (t216)) (SymTerm.const 0)
private def t225 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t133) (t205)) (t208)) (t209)) (t210)
private def t226 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t212) (t135)) (t213)
private def t227 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t140) (t216)) (SymTerm.const 0)
private def t228 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t59) (SymTerm.const 256)
private def t229 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 2) (t77)) (SymTerm.const 32)
private def t230 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.const 256)
private def t231 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t230) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))
private def t232 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t231) (t93)) (SymTerm.const 0)
private def t233 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t231) (t96)) (SymTerm.const 0)
private def t234 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t232) (SymTerm.const 256)) (SymTerm.const 1)
private def t235 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t230) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t232) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)
private def t236 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 2) (t109)) (SymTerm.const 32)
private def t237 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.const 260)
private def t238 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t237) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))
private def t239 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t238) (t93)) (SymTerm.const 0)
private def t240 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t238) (t96)) (SymTerm.const 0)
private def t241 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t239) (SymTerm.const 256)) (SymTerm.const 1)
private def t242 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t237) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t239) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)
private def t243 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 2) (t123)) (SymTerm.const 32)
private def t244 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.const 264)
private def t245 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t244) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))
private def t246 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t245) (t93)) (SymTerm.const 0)
private def t247 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t245) (t96)) (SymTerm.const 0)
private def t248 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t246) (SymTerm.const 256)) (SymTerm.const 1)
private def t249 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t244) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t246) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)
private def t250 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 2) (t137)) (SymTerm.const 32)
private def t251 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.const 268)
private def t252 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t251) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))
private def t253 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t252) (t93)) (SymTerm.const 0)
private def t254 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t252) (t96)) (SymTerm.const 0)
private def t255 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t253) (SymTerm.const 256)) (SymTerm.const 1)
private def t256 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t251) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t253) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)
private def t257 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t146) (SymTerm.const 256)
private def t258 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t231) (t161)) (SymTerm.const 0)
private def t259 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t238) (t161)) (SymTerm.const 0)
private def t260 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t245) (t161)) (SymTerm.const 0)
private def t261 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t252) (t161)) (SymTerm.const 0)
private def t262 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t146) (SymTerm.const 256)) (t173)
private def t263 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t231) (t189)) (SymTerm.const 0)
private def t264 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t238) (t189)) (SymTerm.const 0)
private def t265 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t245) (t189)) (SymTerm.const 0)
private def t266 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t252) (t189)) (SymTerm.const 0)
private def t267 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t201) (SymTerm.const 256)
private def t268 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t231) (t216)) (SymTerm.const 0)
private def t269 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t238) (t216)) (SymTerm.const 0)
private def t270 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t245) (t216)) (SymTerm.const 0)
private def t271 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t252) (t216)) (SymTerm.const 0)
private def t272 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t5) (t6)
private def t273 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t9) (t272)))
private def t274 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)) (SymTerm.const 56)
private def t275 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t274) (SymTerm.var (Var.param 192 (Width.w32))))
private def t276 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t273) (t275)
private def t277 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t274)
private def t278 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t279 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (t56)) (t277)) (SymTerm.app3 (Fn3.selp) (t50) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (t52)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 528 (Width.w64))) (t53)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 544 (Width.w64))) (t278))
private def t280 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t279) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (t10))
private def t281 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 472 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t280) (t280))
private def t282 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 64)
private def t283 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t282) (t10)
private def t284 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t277)
private def t285 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t277)
private def t286 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 6) (t277)
private def t287 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t274) (SymTerm.const 64)) (SymTerm.var (Var.param 192 (Width.w32))))
private def t288 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t273) (t287)
private def t289 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t281) (SymTerm.const 128)
private def t290 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t277)
private def t291 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 66) (t277)
private def t292 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 68) (t277)
private def t293 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 70) (t277)
private def t294 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t10)) (SymTerm.const 32)) (t272)))
private def t295 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t294) (t275)
private def t296 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t10) (SymTerm.const 32)
private def t297 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t279) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t296) (SymTerm.var (Var.param 536 (Width.w64))))
private def t298 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 472 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t297) (t297))
private def t299 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t282)) (t10)
private def t300 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t294) (t287)
private def t301 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t298) (SymTerm.const 128)
private def t302 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t56)) (t277)) (SymTerm.app3 (Fn3.selp) (t50) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t52)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (t53)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (t278))
private def t303 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t302) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t10))
private def t304 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t303) (t303))
private def t305 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t304) (SymTerm.const 128)
private def t306 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t302) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t296) (SymTerm.var (Var.param 136 (Width.w64))))
private def t307 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t306) (t306))
private def t308 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t307) (SymTerm.const 128)

private theorem summary_eq : summary =
  { ntid := 256
    params := [(224, Width.w64), (180, Width.w32), (192, Width.w32), (472, Width.w64), (536, Width.w64), (528, Width.w64), (544, Width.w64), (112, Width.w64), (136, Width.w64), (128, Width.w64), (144, Width.w64), (624, Width.w64), (464, Width.w8), (96, Width.w32), (196, Width.w32), (176, Width.w32), (212, Width.w32), (504, Width.w64), (204, Width.w32)]
    writes := [
  { site := 338
    guard := t8
    addr := t15
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app3 (Fn3.selp) (t16) (t17) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.const 128))) (SymTerm.var (Var.sreg (SReg.ctaidY)))), t22, SymTerm.app3 (Fn3.selp) (t16) (t21) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.const 128)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (t20)) (t24)) (t10)))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t25), (Var.sreg (SReg.ctaidX), t37), (Var.sreg (SReg.ctaidY), t31)]
    writerThread := SymTerm.app3 (Fn3.selp) (t26) (t39) (SymTerm.app3 (Fn3.selp) (t29) (t41) (SymTerm.app3 (Fn3.selp) (t36) (t39) (t41)))
    writerInst := []
    writerDomain := [t43, t44, SymTerm.app3 (Fn3.selp) (t42) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t45) (SymTerm.const 0)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t46) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t46) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t41) (SymTerm.const 3))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 434
    guard := t8
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t15) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app3 (Fn3.selp) (t16) (t17) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.const 128))) (SymTerm.var (Var.sreg (SReg.ctaidY)))), t22, SymTerm.app3 (Fn3.selp) (t16) (t47) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.const 128)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t23)) (t20)) (t24)) (t10)))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t25), (Var.sreg (SReg.ctaidX), t37), (Var.sreg (SReg.ctaidY), t31)]
    writerThread := SymTerm.app3 (Fn3.selp) (t26) (t39) (SymTerm.app3 (Fn3.selp) (t29) (t49) (SymTerm.app3 (Fn3.selp) (t36) (t39) (t49)))
    writerInst := []
    writerDomain := [t43, t44, SymTerm.app3 (Fn3.selp) (t42) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t45) (SymTerm.const 1)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t46) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t49) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t46) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t49) (SymTerm.const 3))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 440
    guard := t7
    addr := t59
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t72, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t76) (t78)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t94) (t97)
    writerInst := []
    writerDomain := [t98, t99, t101, t102, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t97) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t97) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t97) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 440
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t59) (SymTerm.const 4)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t106, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t108) (t110)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t113) (t114)
    writerInst := []
    writerDomain := [t115, t99, t101, t116, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t114) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t114) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t111) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t114) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 440
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t59) (SymTerm.const 8)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t120, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t122) (t124)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t127) (t128)
    writerInst := []
    writerDomain := [t129, t99, t101, t130, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t128) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t128) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t125) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t128) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 440
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t59) (SymTerm.const 12)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t134, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t136) (t138)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t141) (t142)
    writerInst := []
    writerDomain := [t143, t99, t101, t144, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t142) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t142) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t139) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t142) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 443
    guard := t7
    addr := t146
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t156, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t159) (t78)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t94) (t162)
    writerInst := []
    writerDomain := [t98, t99, t163, t102, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t162) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t160) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t162) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t162) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 443
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t146) (SymTerm.const 4)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t164, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t165) (t110)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t113) (t166)
    writerInst := []
    writerDomain := [t115, t99, t163, t116, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t166) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t160) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t166) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t111) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t166) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 443
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t146) (SymTerm.const 8)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t167, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t168) (t124)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t127) (t169)
    writerInst := []
    writerDomain := [t129, t99, t163, t130, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t169) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t160) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t169) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t125) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t169) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 443
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t146) (SymTerm.const 12)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t170, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t171) (t138)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t141) (t172)
    writerInst := []
    writerDomain := [t143, t99, t163, t144, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t172) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t160) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t172) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t139) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t172) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 446
    guard := t7
    addr := t174
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t184, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t187) (t78)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t94) (t190)
    writerInst := []
    writerDomain := [t98, t99, t191, t102, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t190) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t188) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t190) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t190) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 446
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t174) (SymTerm.const 4)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t192, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t193) (t110)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t113) (t194)
    writerInst := []
    writerDomain := [t115, t99, t191, t116, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t194) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t188) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t194) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t111) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t194) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 446
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t174) (SymTerm.const 8)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t195, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t196) (t124)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t127) (t197)
    writerInst := []
    writerDomain := [t129, t99, t191, t130, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t197) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t188) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t197) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t125) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t197) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 446
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t174) (SymTerm.const 12)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t198, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t199) (t138)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t141) (t200)
    writerInst := []
    writerDomain := [t143, t99, t191, t144, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t200) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t188) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t200) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t139) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t200) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 448
    guard := t7
    addr := t201
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t211, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t214) (t78)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t94) (t217)
    writerInst := []
    writerDomain := [t98, t99, t218, t102, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t217) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t215) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t217) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t217) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 448
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t201) (SymTerm.const 4)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t219, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t220) (t110)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t113) (t221)
    writerInst := []
    writerDomain := [t115, t99, t218, t116, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t221) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t215) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t221) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t111) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t221) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 448
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t201) (SymTerm.const 8)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t222, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t223) (t124)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t127) (t224)
    writerInst := []
    writerDomain := [t129, t99, t218, t130, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t224) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t215) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t224) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t125) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t224) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 448
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t201) (SymTerm.const 12)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t225, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t226) (t138)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t141) (t227)
    writerInst := []
    writerDomain := [t143, t99, t218, t144, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t227) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t215) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t227) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t139) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t227) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 449
    guard := t7
    addr := t228
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t72, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t76) (t229)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t232) (t233)
    writerInst := []
    writerDomain := [t234, t99, t101, t235, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t233) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t233) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t230) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t233) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 449
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t228) (SymTerm.const 4)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t106, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t108) (t236)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t239) (t240)
    writerInst := []
    writerDomain := [t241, t99, t101, t242, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t240) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t240) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t237) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t240) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 449
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t228) (SymTerm.const 8)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t120, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t122) (t243)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t246) (t247)
    writerInst := []
    writerDomain := [t248, t99, t101, t249, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t247) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t247) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t244) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t247) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 449
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t228) (SymTerm.const 12)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t134, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t136) (t250)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t253) (t254)
    writerInst := []
    writerDomain := [t255, t99, t101, t256, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t254) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t95) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t254) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t251) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t254) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 451
    guard := t7
    addr := t257
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t156, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t159) (t229)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t232) (t258)
    writerInst := []
    writerDomain := [t234, t99, t163, t235, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t258) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t160) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t258) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t230) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t258) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 451
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t257) (SymTerm.const 4)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t164, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t165) (t236)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t239) (t259)
    writerInst := []
    writerDomain := [t241, t99, t163, t242, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t259) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t160) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t259) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t237) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t259) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 451
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t257) (SymTerm.const 8)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t167, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t168) (t243)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t246) (t260)
    writerInst := []
    writerDomain := [t248, t99, t163, t249, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t260) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t160) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t260) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t244) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t260) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 451
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t257) (SymTerm.const 12)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t170, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t171) (t250)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t253) (t261)
    writerInst := []
    writerDomain := [t255, t99, t163, t256, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t261) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t160) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t261) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t251) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t261) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 453
    guard := t7
    addr := t262
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t184, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t187) (t229)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t232) (t263)
    writerInst := []
    writerDomain := [t234, t99, t191, t235, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t263) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t188) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t263) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t230) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t263) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 453
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t262) (SymTerm.const 4)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t192, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t193) (t236)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t239) (t264)
    writerInst := []
    writerDomain := [t241, t99, t191, t242, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t264) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t188) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t264) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t237) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t264) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 453
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t262) (SymTerm.const 8)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t195, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t196) (t243)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t246) (t265)
    writerInst := []
    writerDomain := [t248, t99, t191, t249, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t265) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t188) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t265) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t244) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t265) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 453
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t262) (SymTerm.const 12)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t198, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t199) (t250)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t253) (t266)
    writerInst := []
    writerDomain := [t255, t99, t191, t256, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t266) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t188) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t266) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t251) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t266) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 454
    guard := t7
    addr := t267
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t211, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t214) (t229)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t232) (t268)
    writerInst := []
    writerDomain := [t234, t99, t218, t235, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t268) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t215) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t268) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t230) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t268) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 454
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t267) (SymTerm.const 4)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t219, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t220) (t236)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t239) (t269)
    writerInst := []
    writerDomain := [t241, t99, t218, t242, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t269) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t215) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t269) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t237) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t269) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 454
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t267) (SymTerm.const 8)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t222, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t223) (t243)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t246) (t270)
    writerInst := []
    writerDomain := [t248, t99, t218, t249, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t270) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t215) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t270) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t244) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t270) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 454
    guard := t7
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t267) (SymTerm.const 12)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t225, t22, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t226) (t250)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t88), (Var.sreg (SReg.ctaidY), t31), (Var.sreg (SReg.ctaidZ), t89)]
    writerThread := SymTerm.app3 (Fn3.selp) (t3) (t253) (t271)
    writerInst := []
    writerDomain := [t255, t99, t218, t256, SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t271) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t215) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t271) (SymTerm.const 4))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t35) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t251) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t271) (SymTerm.const 2)) (SymTerm.const 60))) (SymTerm.const 4))) (SymTerm.const 1)] }
  ]
    reads := [
  { site := 10
    guard := t35
    addr := t1
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 18
    guard := t0
    addr := t2
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 138
    guard := t276
    addr := t281
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t277] }) 2
    cells := [] },
  { site := 138
    guard := t276
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t281) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t284] }) 2
    cells := [] },
  { site := 138
    guard := t276
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t281) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t285] }) 2
    cells := [] },
  { site := 138
    guard := t276
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t281) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t286] }) 2
    cells := [] },
  { site := 145
    guard := t288
    addr := t289
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t290] }) 2
    cells := [] },
  { site := 145
    guard := t288
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t289) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t291] }) 2
    cells := [] },
  { site := 145
    guard := t288
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t289) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t292] }) 2
    cells := [] },
  { site := 145
    guard := t288
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t289) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t293] }) 2
    cells := [] },
  { site := 166
    guard := t295
    addr := t298
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t277] }) 2
    cells := [] },
  { site := 166
    guard := t295
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t298) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t284] }) 2
    cells := [] },
  { site := 166
    guard := t295
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t298) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t285] }) 2
    cells := [] },
  { site := 166
    guard := t295
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t298) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t286] }) 2
    cells := [] },
  { site := 173
    guard := t300
    addr := t301
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t290] }) 2
    cells := [] },
  { site := 173
    guard := t300
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t301) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t291] }) 2
    cells := [] },
  { site := 173
    guard := t300
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t301) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t292] }) 2
    cells := [] },
  { site := 173
    guard := t300
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t301) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t293] }) 2
    cells := [] },
  { site := 195
    guard := t276
    addr := t304
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t277] }) 2
    cells := [] },
  { site := 195
    guard := t276
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t304) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t284] }) 2
    cells := [] },
  { site := 195
    guard := t276
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t304) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t285] }) 2
    cells := [] },
  { site := 195
    guard := t276
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t304) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t286] }) 2
    cells := [] },
  { site := 202
    guard := t288
    addr := t305
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t290] }) 2
    cells := [] },
  { site := 202
    guard := t288
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t305) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t291] }) 2
    cells := [] },
  { site := 202
    guard := t288
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t305) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t292] }) 2
    cells := [] },
  { site := 202
    guard := t288
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t305) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t283, SymTerm.var (Var.sreg (SReg.ctaidZ)), t293] }) 2
    cells := [] },
  { site := 221
    guard := t295
    addr := t307
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t277] }) 2
    cells := [] },
  { site := 221
    guard := t295
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t307) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t284] }) 2
    cells := [] },
  { site := 221
    guard := t295
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t307) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t285] }) 2
    cells := [] },
  { site := 221
    guard := t295
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t307) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t286] }) 2
    cells := [] },
  { site := 228
    guard := t300
    addr := t308
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t290] }) 2
    cells := [] },
  { site := 228
    guard := t300
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t308) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t291] }) 2
    cells := [] },
  { site := 228
    guard := t300
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t308) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t292] }) 2
    cells := [] },
  { site := 228
    guard := t300
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t308) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t299, SymTerm.var (Var.sreg (SReg.ctaidZ)), t293] }) 2
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }
 := rfl

private theorem summary_ntid : summary.ntid = 256 := by
  rw [summary_eq]

/-! ## 2. Pure Finite Bijection, Tile Periodicity, & Alignment Arithmetic -/

private def dqAccumRowZ (i d : ℤ) : ℤ :=
  i.tdiv 64 * 64 + ((i.tmod 64).tdiv 16).tmod 2 + 2 * ((d.tdiv 8).tmod (Int.tdiv 8 2)) + 8 * d.tmod 2
    + 16 * (((i.tmod 64).tdiv 8).tmod 2) + 32 * (i.tmod 64).tdiv 32

private def dqAccumColZ (i d : ℤ) : ℤ :=
  4 * ((i.tmod 64).tmod 8) + (d.tdiv 2).tmod 4 + 32 * d.tdiv (8 * Int.tdiv 8 2)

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

private theorem toSigned_w64_eq_zero_iff {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) :
    toSigned .w64 x = 0 ↔ x = 0 := by
  unfold toSigned
  simp only [Width.bits, Nat.reduceSub, Int.reducePow]
  split_ifs <;> omega

private theorem dq_addr_mod4 {p sb sr sh b r h m colOff k : ℤ}
    (hp : p % 16 = 0) (hsb : sb % 8 = 0) (hsr : sr % 8 = 0) (hsh : sh % 8 = 0) (hc : colOff % 2 = 0) :
    ((p + (b * sb + r * sr + h * sh + (m * 8 + colOff + k)) * 2) - k * 2) % 4 = 0 := by
  obtain ⟨qp, rfl⟩ : 16 ∣ p := Int.dvd_of_emod_eq_zero hp
  obtain ⟨qb, rfl⟩ : 8 ∣ sb := Int.dvd_of_emod_eq_zero hsb
  obtain ⟨qr, rfl⟩ : 8 ∣ sr := Int.dvd_of_emod_eq_zero hsr
  obtain ⟨qh, rfl⟩ : 8 ∣ sh := Int.dvd_of_emod_eq_zero hsh
  obtain ⟨qc, rfl⟩ : 2 ∣ colOff := Int.dvd_of_emod_eq_zero hc
  have heq : (16 * qp + (b * (8 * qb) + r * (8 * qr) + h * (8 * qh) + (m * 8 + 2 * qc + k)) * 2) - k * 2 =
      4 * (4 * qp + 4 * b * qb + 4 * r * qr + 4 * h * qh + 4 * m + qc) := by ring
  rw [heq, Int.mul_emod_right]

private theorem bumpLast_zero : ∀ (l : List ℤ), bumpLast l 0 = l
  | [] => rfl
  | [x] => by simp [bumpLast]
  | x :: y :: rest => congrArg (x :: ·) (bumpLast_zero (y :: rest))

private def dqaClearRow (s sub t : Nat) : ℤ :=
  let w := (16 * s + t / 16) % 64
  let r0 : Nat :=
    if sub = 0 then (t % 16) % 8
    else if sub = 1 then ((1 + (t % 16) * 4) % 32) / 4
    else if sub = 2 then ((1 + (t % 16) * 2) % 16) / 2
    else ((3 + (t % 16) * 4) % 32) / 4
  (r0 + ((w % 32) / 16) * 8 + ((w % 8) % 2) * 16 + (w / 32) * 32 : Nat)

private def dqaClearCol (half s sub t : Nat) : ℤ :=
  let w := (16 * s + t / 16) % 16
  let c0 : Nat :=
    if sub = 0 then w / 8 + ((w % 8) / 2) * 8
    else if sub = 1 then w / 8 + (((1 + (t % 16) * 4) % 32) % 4) * 2 + ((w % 8) / 2) * 8
    else if sub = 2 then w / 8 + (((1 + (t % 16) * 2) % 16) % 2) * 4 + ((w % 8) / 2) * 8
    else w / 8 + (((3 + (t % 16) * 4) % 32) % 4) * 2 + ((w % 8) / 2) * 8
  let c1 : Nat :=
    if sub = 0 then (2 * half + (t % 16) / 8) * 32
    else if sub = 1 then (2 * half + (1 + (t % 16) * 4) / 32) * 32
    else if sub = 2 then (2 * half + (1 + (t % 16) * 2) / 16) * 32
    else (2 * half + (3 + (t % 16) * 4) / 32) * 32
  (c0 + c1 : Nat)

set_option maxHeartbeats 8000000 in
private theorem dqaClear_bijection_check :
    ((List.range 2).all fun half =>
      (List.range 4).all fun s =>
        (List.range 4).all fun sub =>
          (List.range 256).all fun t =>
            let m := dqaClearRow s sub t
            let n := dqaClearCol half s sub t
            (0 ≤ m) && (m < 64) && (0 ≤ n) && (n < 128) &&
            (dqAccumRowZ m n == (16 * s + t / 16 : Nat)) &&
            (dqAccumColZ m n == (64 * half + 4 * (t % 16) + sub : Nat))) = true := rfl

private theorem dqaClear_bijection (half s sub t : Nat)
    (hh : half < 2) (hs : s < 4) (hsub : sub < 4) (ht : t < 256) :
    0 ≤ dqaClearRow s sub t ∧ dqaClearRow s sub t < 64 ∧
    0 ≤ dqaClearCol half s sub t ∧ dqaClearCol half s sub t < 128 ∧
    dqAccumRowZ (dqaClearRow s sub t) (dqaClearCol half s sub t) = (16 * s + t / 16 : Nat) ∧
    dqAccumColZ (dqaClearRow s sub t) (dqaClearCol half s sub t) = (64 * half + 4 * (t % 16) + sub : Nat) := by
  have h1 := List.all_eq_true.mp dqaClear_bijection_check half (List.mem_range.mpr hh)
  have h2 := List.all_eq_true.mp h1 s (List.mem_range.mpr hs)
  have h3 := List.all_eq_true.mp h2 sub (List.mem_range.mpr hsub)
  have h4 := List.all_eq_true.mp h3 t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h4
  exact ⟨h4.1.1.1.1.1, h4.1.1.1.1.2, h4.1.1.1.2, h4.1.1.2, h4.1.2, h4.2⟩

set_option maxHeartbeats 8000000 in
private theorem dqaClear_inv_check :
    ((List.range 64).all fun m =>
      (List.range 128).all fun d =>
        let r := (dqAccumRowZ m d).toNat
        let c := (dqAccumColZ m d).toNat
        let s := r / 16
        let half := c / 64
        let sub := c % 4
        let tid := (r % 16) * 16 + (c % 64) / 4
        let r4 := 8 * ((d / 8) % 4) + 128 * (m / 32) + 64 * ((m / 8) % 2) + 32 * (d % 2) + 4 * ((m / 16) % 2)
        let c4 := 16 * (m % 8) + 4 * ((d / 2) % 4) + 128 * (d / 32)
        (0 ≤ dqAccumRowZ m d) && (r < 64) &&
        (0 ≤ dqAccumColZ m d) && (c < 128) &&
        (s < 4) && (half < 2) && (sub < 4) && (tid < 256) &&
        (r4 == 4 * r) && (c4 == 4 * c) &&
        (dqaClearRow s sub tid == (m : ℤ)) &&
        (dqaClearCol half s sub tid == (d : ℤ))) = true := rfl

private theorem dqaClear_inv (m d : Nat) (hm : m < 64) (hd : d < 128) :
    let r := (dqAccumRowZ m d).toNat
    let c := (dqAccumColZ m d).toNat
    0 ≤ dqAccumRowZ m d ∧ r < 64 ∧
    0 ≤ dqAccumColZ m d ∧ c < 128 ∧
    r / 16 < 4 ∧ c / 64 < 2 ∧ c % 4 < 4 ∧ (r % 16) * 16 + (c % 64) / 4 < 256 ∧
    (8 * ((d / 8) % 4) + 128 * (m / 32) + 64 * ((m / 8) % 2) + 32 * (d % 2) + 4 * ((m / 16) % 2) : Nat) = 4 * r ∧
    (16 * (m % 8) + 4 * ((d / 2) % 4) + 128 * (d / 32) : Nat) = 4 * c ∧
    dqaClearRow (r / 16) (c % 4) ((r % 16) * 16 + (c % 64) / 4) = (m : ℤ) ∧
    dqaClearCol (c / 64) (r / 16) (c % 4) ((r % 16) * 16 + (c % 64) / 4) = (d : ℤ) := by
  have h1 := List.all_eq_true.mp dqaClear_inv_check m (List.mem_range.mpr hm)
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr hd)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  exact ⟨h2.1.1.1.1.1.1.1.1.1.1.1, h2.1.1.1.1.1.1.1.1.1.1.2,
    h2.1.1.1.1.1.1.1.1.1.2, h2.1.1.1.1.1.1.1.1.2,
    h2.1.1.1.1.1.1.1.2, h2.1.1.1.1.1.1.2, h2.1.1.1.1.1.2, h2.1.1.1.1.2,
    h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩

private theorem dqAccum_inj_tile (m₁ d₁ m₂ d₂ : Nat)
    (hm₁ : m₁ < 64) (hd₁ : d₁ < 128) (hm₂ : m₂ < 64) (hd₂ : d₂ < 128)
    (hr : dqAccumRowZ m₁ d₁ = dqAccumRowZ m₂ d₂)
    (hc : dqAccumColZ m₁ d₁ = dqAccumColZ m₂ d₂) :
    m₁ = m₂ ∧ d₁ = d₂ := by
  have hi1 := dqaClear_inv m₁ d₁ hm₁ hd₁
  have hi2 := dqaClear_inv m₂ d₂ hm₂ hd₂
  dsimp only at hi1 hi2
  rw [hr, hc] at hi1
  have hm_eq : (m₁ : ℤ) = (m₂ : ℤ) := hi1.2.2.2.2.2.2.2.2.2.2.1.symm.trans hi2.2.2.2.2.2.2.2.2.2.2.1
  have hd_eq : (d₁ : ℤ) = (d₂ : ℤ) := hi1.2.2.2.2.2.2.2.2.2.2.2.symm.trans hi2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨Int.ofNat.inj hm_eq, Int.ofNat.inj hd_eq⟩


/-! ## 3. Safe Domain Predicates for Upstream Issue #3162 & Host Allocations -/

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Element count of `dsoftmax_sum` allocated by the host (`flash_api.cpp:925, 1168`). -/
def allocDpsum (L : Launch 𝕜) (sz : Sizes) : ℤ :=
  if paramInt L 224 .w64 = 0 then
    (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32
  else
    (sz.H : ℤ) * (signedBits .w32 (paramInt L 212 .w32) + 128 * (sz.B : ℤ))

private theorem ne_mul4_disj {b c1 c2 : ℤ} (hne : c1 ≠ c2) :
    (b + c1 * 4) + 4 ≤ b + c2 * 4 ∨ (b + c2 * 4) + 4 ≤ b + c1 * 4 := by
  omega

private theorem disj_4bytes {b1 b2 c1 c2 n1 n2 : ℤ}
    (hc1_0 : 0 ≤ c1) (hc1_n : c1 < n1) (hc2_0 : 0 ≤ c2) (hc2_n : c2 < n2)
    (hdisj : b1 + 4 * n1 ≤ b2 ∨ b2 + 4 * n2 ≤ b1) :
    (b1 + c1 * 4) + 4 ≤ b2 + c2 * 4 ∨ (b2 + c2 * 4) + 4 ≤ b1 + c1 * 4 := by
  omega

private theorem int_lt_of_toNat_lt {x : ℤ} {n : ℕ} (h0 : 0 ≤ x) (h1 : x.toNat < n) : x < (n : ℤ) := by
  omega

private theorem mul64_div_lt {n m : ℕ} (h : n < m) : 64 * (((n / 64 : ℕ) : ℤ)) < (m : ℤ) := by
  omega

private theorem eq_of_mul64_band {x q r1 r2 : ℤ}
    (hr1_0 : 0 ≤ r1) (hr1 : r1 < 64) (hr2_0 : 0 ≤ r2) (hr2 : r2 < 64)
    (heq : 64 * x + r1 = 64 * q + r2) : x = q := by
  omega

private theorem varlen_row_lt_contra {cu_a cu_a1 cu_b ya yb cx sq_a r1 r2 : ℤ}
    (hsq : cu_a1 - cu_a = sq_a) (htile : 64 * cx < sq_a)
    (hr1 : r1 < 64) (hr2_0 : 0 ≤ r2) (hy : ya + 1 ≤ yb) (hmono : cu_a1 ≤ cu_b)
    (heq : cu_a + 128 * ya + 64 * cx + r1 = cu_b + 128 * yb + r2) : False := by
  omega

private theorem toNat_disj_contra {b1 b2 c1 c2 n1 n2 : ℤ}
    (hp1 : 0 ≤ b1 + c1 * 4) (hp2 : 0 ≤ b2 + c2 * 4)
    (hc1_0 : 0 ≤ c1) (hc1_n : c1 < n1) (hc2_0 : 0 ≤ c2) (hc2_n : c2 < n2)
    (hdisj : b1 + 4 * n1 ≤ b2 ∨ b2 + 4 * n2 ≤ b1)
    (hm : (b1 + c1 * 4).toNat = (b2 + c2 * 4).toNat ∨
      ((b1 + c1 * 4).toNat < (b2 + c2 * 4).toNat + 4 ∧ (b2 + c2 * 4).toNat < (b1 + c1 * 4).toNat + 4)) :
    False := by
  omega

private theorem toNat_same_base_eq {b c1 c2 : ℤ}
    (hp1 : 0 ≤ b + c1 * 4) (hp2 : 0 ≤ b + c2 * 4)
    (hm : (b + c1 * 4).toNat = (b + c2 * 4).toNat ∨
      ((b + c1 * 4).toNat < (b + c2 * 4).toNat + 4 ∧ (b + c2 * 4).toNat < (b + c1 * 4).toNat + 4)) :
    (b + c2 * 4).toNat = (b + c1 * 4).toNat := by
  omega

private theorem nat_overlap_contra {cb caddr bufb bufn c0 bc : ℤ} {cw : Nat}
    (hc0 : 0 ≤ caddr) (hc_pos : 0 < cw)
    (hcin : cb ≤ caddr ∧ caddr + (cw : ℤ) ≤ cb + 4 * (bc + 1))
    (hp0 : 0 ≤ bufb + c0 * 4)
    (hc0_b : 0 ≤ c0) (hcn_b : c0 < bufn)
    (hd : bufb + 4 * bufn ≤ cb ∨ cb + 4 * (bc + 1) ≤ bufb)
    (h1 : (bufb + c0 * 4).toNat < caddr.toNat + cw)
    (h2 : caddr.toNat < (bufb + c0 * 4).toNat + 4) :
    False := by
  omega

/-- Element count of `dq_accum` allocated by the host (`flash_api.cpp:926, 1170`). -/
def allocDqa (L : Launch 𝕜) (sz : Sizes) : ℤ :=
  (if paramInt L 224 .w64 = 0 then
    (sz.B : ℤ) * paramInt L 196 .w32
   else
    signedBits .w32 (paramInt L 212 .w32) + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128

/-- Absence of 32-bit signed `int` overflow in `BlockInfo::sum_s_q` / `(b * h + z) * seqlen_q_rounded`
when indexing `params.dsoftmax_sum` (`flash_bwd_preprocess_kernel.h:87`, upstream Issue #3162). -/
def NoDpsumInt32Overflow (L : Launch 𝕜) (sz : Sizes) : Prop :=
  (paramInt L 224 .w64 = 0 → (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32 ≤ 2 ^ 31) ∧
  (paramInt L 224 .w64 ≠ 0 → (sz.H : ℤ) * (signedBits .w32 (paramInt L 212 .w32) + 128 * (sz.B : ℤ)) ≤ 2 ^ 31)

/-- Host buffer placement for `dsoftmax_sum` (and disjointness of host-allocated buffers
`dsoftmax_sum`, `dq_accum`, and `cu_seqlens_q`; `flash_api.cpp:925-926, 1168-1174`). -/
def HostBuffersApart (L : Launch 𝕜) (sz : Sizes) : Prop :=
  paramInt L 624 .w64 + 4 * allocDpsum L sz ≤ 2 ^ 64 ∧
  (paramInt L 224 .w64 ≠ 0 →
    (paramInt L 624 .w64 + 4 * allocDpsum L sz ≤ paramInt L 224 .w64 ∨
      paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) ≤ paramInt L 624 .w64) ∧
    (sz.clear = true →
      paramInt L 504 .w64 + 4 * allocDqa L sz ≤ paramInt L 224 .w64 ∨
        paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) ≤ paramInt L 504 .w64)) ∧
  (sz.clear = true →
    paramInt L 624 .w64 + 4 * allocDpsum L sz ≤ paramInt L 504 .w64 ∨
      paramInt L 504 .w64 + 4 * allocDqa L sz ≤ paramInt L 624 .w64)

/-- Safe domain excluding upstream 32-bit `dsoftmax_sum` index overflow (Issue #3162) with
well-placed host intermediate buffers. -/
def SafeFromIssue3162 (L : Launch 𝕜) (_M₀ : Mem 𝕜) (sz : Sizes) : Prop :=
  NoDpsumInt32Overflow L sz ∧ HostBuffersApart L sz

/-! ## 4. Unconditional `launch_fits_of_cuda`, `view_forms`, & `cuts_hold` -/

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"params.cu_seqlens_q", _, 224, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_q", _, 180, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.d", _, 192, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.do_ptr", _, 472, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.do_row_stride", _, 536, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.do_batch_stride", _, 528, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.do_head_stride", _, 544, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_ptr", _, 112, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_row_stride", _, 136, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_batch_stride", _, 128, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_head_stride", _, 144, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dsoftmax_sum", _, 624, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.unpadded_lse", _, 464, .bool, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.h", _, 96, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_q_rounded", _, 196, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.b", _, 176, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.total_q", _, 212, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.dq_accum_ptr", _, 504, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.d_rounded", _, 204, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec]
  intro sz
  cases sz.clear
  · refine ⟨_, rfl, ?_, ?_⟩
    · intro view hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro view hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩
  · refine ⟨_, rfl, ?_, ?_⟩
    · intro view hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro view hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact ⟨rfl, by first | rfl | (simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of, Option.all, Spec.Tolerance.MetByEqual, Spec.Tolerance.elementMetByEqual, List.all]; norm_num)⟩

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl
  nomatch hcl

/-! ## 5. Lowered Precondition & View Layout Projections (DP Base) -/

private theorem signedBits_eq_of_nonneg {w : Width} {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ w.bits) (hy : 0 ≤ y) (heq : signedBits w x = y) :
    x < 2 ^ (w.bits - 1) ∧ x = y := by
  unfold signedBits at heq
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs at heq <;> omega

private theorem intParam_of_some {L : Launch 𝕜} {off : Nat} {w : Width} {z : ℤ}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hmem : (off, w) ∈ summary.params)
    (hz : MemRead.intAt? L.param off w = some z) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
      MemRead.intAt? L.param off w = some (paramInt L off w) ∧
      0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  rcases hL.2.2.2.2.2 (off, w) hmem with ⟨hpf, h0, hlt⟩ | ⟨_, hnum⟩
  · exact ⟨load_param_of_fits hpf, intAt?_param hpf, h0, hlt⟩
  · exact absurd hnum (not_num_of_intAt? hz)

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  h_clear   : sz.clear = true
  hntid     : L.ntid = some ⟨256, 1, 1⟩
  hgx       : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 63) / 64
  hgy       : L.nctaid.y = sz.B
  hgz       : L.nctaid.z = sz.H
  hB_lt     : sz.B < 65536
  hH_lt     : sz.H < 65536
  hload_224 : MemRead.load L.param 224 .w64 = some (.int (paramInt L 224 .w64))
  hint_224  : MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64)
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hint_180  : MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32)
  hload_192 : MemRead.load L.param 192 .w32 = some (.int (paramInt L 192 .w32))
  hint_192  : MemRead.intAt? L.param 192 .w32 = some (paramInt L 192 .w32)
  hload_472 : MemRead.load L.param 472 .w64 = some (.int (paramInt L 472 .w64))
  hint_472  : MemRead.intAt? L.param 472 .w64 = some (paramInt L 472 .w64)
  hload_536 : MemRead.load L.param 536 .w64 = some (.int (paramInt L 536 .w64))
  hint_536  : MemRead.intAt? L.param 536 .w64 = some (paramInt L 536 .w64)
  hload_528 : MemRead.load L.param 528 .w64 = some (.int (paramInt L 528 .w64))
  hint_528  : MemRead.intAt? L.param 528 .w64 = some (paramInt L 528 .w64)
  hload_544 : MemRead.load L.param 544 .w64 = some (.int (paramInt L 544 .w64))
  hint_544  : MemRead.intAt? L.param 544 .w64 = some (paramInt L 544 .w64)
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hint_136  : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  hload_624 : MemRead.load L.param 624 .w64 = some (.int (paramInt L 624 .w64))
  hint_624  : MemRead.intAt? L.param 624 .w64 = some (paramInt L 624 .w64)
  hload_464 : MemRead.load L.param 464 .w8  = some (.int (paramInt L 464 .w8))
  hint_464  : MemRead.intAt? L.param 464 .w8  = some (paramInt L 464 .w8)
  hload_96  : MemRead.load L.param 96 .w32  = some (.int (paramInt L 96 .w32))
  hint_96   : MemRead.intAt? L.param 96 .w32  = some (paramInt L 96 .w32)
  hload_196 : MemRead.load L.param 196 .w32 = some (.int (paramInt L 196 .w32))
  hint_196  : MemRead.intAt? L.param 196 .w32 = some (paramInt L 196 .w32)
  hload_176 : MemRead.load L.param 176 .w32 = some (.int (paramInt L 176 .w32))
  hint_176  : MemRead.intAt? L.param 176 .w32 = some (paramInt L 176 .w32)
  hload_212 : MemRead.load L.param 212 .w32 = some (.int (paramInt L 212 .w32))
  hint_212  : MemRead.intAt? L.param 212 .w32 = some (paramInt L 212 .w32)
  hload_504 : MemRead.load L.param 504 .w64 = some (.int (paramInt L 504 .w64))
  hint_504  : MemRead.intAt? L.param 504 .w64 = some (paramInt L 504 .w64)
  hload_204 : MemRead.load L.param 204 .w32 = some (.int (paramInt L 204 .w32))
  hint_204  : MemRead.intAt? L.param 204 .w32 = some (paramInt L 204 .w32)
  h_b       : paramInt L 176 .w32 = (sz.B : ℤ)
  h_h       : paramInt L 96 .w32 = (sz.H : ℤ)
  h_d       : paramInt L 192 .w32 = (sz.D : ℤ)
  hD_bounds : 96 < sz.D ∧ sz.D ≤ 128 ∧ sz.D % 8 = 0
  h_drnd    : paramInt L 204 .w32 = 128
  h_unpad   : paramInt L 464 .w8 = if paramInt L 224 .w64 = 0 then 0 else 1
  hlq       : 0 < paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31
  hlqrnd    : paramInt L 196 .w32 = (paramInt L 180 .w32 + 127) / 128 * 128 ∧
              0 < paramInt L 196 .w32 ∧ paramInt L 196 .w32 < 2 ^ 31
  hp_cu_fit : 0 ≤ paramInt L 224 .w64 ∧ paramInt L 224 .w64 < 2 ^ 64
  hp_212_fit : 0 ≤ paramInt L 212 .w32 ∧ paramInt L 212 .w32 < 2 ^ 32
  hp_624_fit : 0 ≤ paramInt L 624 .w64 ∧ paramInt L 624 .w64 < 2 ^ 64
  hp_o      : 0 ≤ paramInt L 112 .w64 ∧ paramInt L 112 .w64 < 2 ^ 64 ∧ paramInt L 112 .w64 % 16 = 0
  hp_do     : 0 ≤ paramInt L 472 .w64 ∧ paramInt L 472 .w64 < 2 ^ 64 ∧ paramInt L 472 .w64 % 16 = 0
  hp_dqa    : 0 ≤ paramInt L 504 .w64 ∧ paramInt L 504 .w64 < 2 ^ 64 ∧ paramInt L 504 .w64 % 16 = 0
  hs_o_b    : 0 ≤ paramInt L 128 .w64 ∧ paramInt L 128 .w64 < 2 ^ 63 ∧ paramInt L 128 .w64 % 8 = 0
  hs_o_r    : 0 ≤ paramInt L 136 .w64 ∧ paramInt L 136 .w64 < 2 ^ 63 ∧ paramInt L 136 .w64 % 8 = 0
  hs_o_h    : 0 ≤ paramInt L 144 .w64 ∧ paramInt L 144 .w64 < 2 ^ 63 ∧ paramInt L 144 .w64 % 8 = 0
  hs_do_b   : 0 ≤ paramInt L 528 .w64 ∧ paramInt L 528 .w64 < 2 ^ 63 ∧ paramInt L 528 .w64 % 8 = 0
  hs_do_r   : 0 ≤ paramInt L 536 .w64 ∧ paramInt L 536 .w64 < 2 ^ 63 ∧ paramInt L 536 .w64 % 8 = 0
  hs_do_h   : 0 ≤ paramInt L 544 .w64 ∧ paramInt L 544 .w64 < 2 ^ 63 ∧ paramInt L 544 .w64 % 8 = 0
  h_cu_zero : paramInt L 224 .w64 = 0 →
    (∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32) ∧
    paramInt L 504 .w64 + 4 * (((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128) ≤ 2 ^ 64
  h_cu_nz   : paramInt L 224 .w64 ≠ 0 →
    0 < paramInt L 224 .w64 ∧
    paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) ≤ 2 ^ 64 ∧
    ∃ tq_raw : ℤ, MemRead.intAt? L.param 212 .w32 = some tq_raw ∧
      (0 < sz.B → tq_raw < 2 ^ 31 ∧ signedBits .w32 tq_raw = tq_raw) ∧
      paramInt L 504 .w64 + 4 * ((signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128) ≤ 2 ^ 64 ∧
      ∀ b : Fin sz.B, ∃ cu_b cu_b1 : ℤ,
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some cu_b ∧
        MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu_b) ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some cu_b1 ∧
        MemRead.load M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some (.int cu_b1) ∧
        0 ≤ cu_b ∧ cu_b ≤ cu_b1 ∧ cu_b1 < 2 ^ 31 ∧
        cu_b1 ≤ signedBits .w32 tq_raw ∧
        cu_b1 - cu_b = (sz.seqlen_q b : ℤ) ∧
        (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32

private theorem clear_eq_of_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    sz.clear = true := by
  cases hcl : sz.clear
  · dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec, Spec.Lowering.lower] at hpre
    rw [hcl] at hpre; rcases hpre with ⟨_, hLow⟩; simp only [List.forall_mem_cons] at hLow
    have hc := hLow.2.2.2.2.1 ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hc
  · rfl

private theorem lq_pos_of_nctaid_pos {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpos : 0 < L.nctaid.x) :
    0 < signedBits .w32 (paramInt L 180 .w32) := by
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p176 := hL.intParam_facts (off := 176) (w := .w32) (by decide) (by decide)
  have p96  := hL.intParam_facts (off := 96)  (w := .w32) (by decide) (by decide)
  have hcl := clear_eq_of_pre hpre
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rw [hcl] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_grid, _, _, _, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p180.2.1, p176.2.1, p96.2.1] at h_grid
  by_contra hle
  have h1 : (signedBits .w32 (paramInt L 180 .w32) + 64 - 1).tdiv 64 ≤ 0 := by
    cases hx : signedBits .w32 (paramInt L 180 .w32) + 64 - 1 with
    | ofNat n =>
      have hn : n < 64 := by rw [Int.ofNat_eq_natCast] at hx; omega
      simp only [Int.tdiv, Int.ofNat_eq_natCast]; omega
    | negSucc n =>
      simp only [Int.tdiv, Int.ofNat_eq_natCast]; omega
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
  have hcl := clear_eq_of_pre hpre
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rw [hcl] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, h_seqq, _, _, _, _, _, h_cu_ok, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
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
  have p192 := hL.intParam_facts (off := 192) (w := .w32) (by decide) (by decide)
  have p472 := hL.intParam_facts (off := 472) (w := .w64) (by decide) (by decide)
  have p536 := hL.intParam_facts (off := 536) (w := .w64) (by decide) (by decide)
  have p528 := hL.intParam_facts (off := 528) (w := .w64) (by decide) (by decide)
  have p544 := hL.intParam_facts (off := 544) (w := .w64) (by decide) (by decide)
  have p112 := hL.intParam_facts (off := 112) (w := .w64) (by decide) (by decide)
  have p136 := hL.intParam_facts (off := 136) (w := .w64) (by decide) (by decide)
  have p128 := hL.intParam_facts (off := 128) (w := .w64) (by decide) (by decide)
  have p144 := hL.intParam_facts (off := 144) (w := .w64) (by decide) (by decide)
  have p624 := hL.intParam_facts (off := 624) (w := .w64) (by decide) (by decide)
  have p464 := hL.intParam_facts (off := 464) (w := .w8)  (by decide) (by decide)
  have p96  := hL.intParam_facts (off := 96)  (w := .w32) (by decide) (by decide)
  have p196 := hL.intParam_facts (off := 196) (w := .w32) (by decide) (by decide)
  have p176 := hL.intParam_facts (off := 176) (w := .w32) (by decide) (by decide)
  have p212 := hL.intParam_facts (off := 212) (w := .w32) (by decide) (by decide)
  have hL_full := hL
  rcases hL with ⟨hntid, _, hcx_lim, hcy_lim, hcz_lim, _⟩
  have h_clear_eq : sz.clear = true := by
    cases hcl : sz.clear
    · dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec, Spec.Lowering.lower] at hpre; rw [hcl] at hpre; rcases hpre with ⟨_, hLow⟩; simp only [List.forall_mem_cons] at hLow; have hc := hLow.2.2.2.2.1 (); lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hc
    · rfl
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hntid hpre
  rw [h_clear_eq] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_h_o_in, _h_do_in, h_seqq, _h_iclr, _h_clr, h_b, h_h, h_d, h_cu_ok,
    h_drnd, h_lqrnd, h_unpad, h_cu_b_le, h_cu_mem, h_align16,
    h_dqa_mem, h_stride_mod8, h_stride_nonneg, _h_pdrop, h_grid, _h_kt1, h_kt2, _h_blk, _h_st_in⟩
  clear _h_o_in _h_do_in _h_iclr _h_clr _h_pdrop _h_kt1 _h_blk _h_st_in
  have h504_some : ∃ z, MemRead.intAt? L.param 504 .w64 = some z := by
    rcases h : MemRead.intAt? L.param 504 .w64 with _ | z
    · exfalso
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        p112.2.1, p472.2.1, h] at h_align16
    · exact ⟨z, rfl⟩
  obtain ⟨_, h504_z⟩ := h504_some
  have p504 := intParam_of_some hL_full (by decide) h504_z
  have h204_some : ∃ z, MemRead.intAt? L.param 204 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 204 .w32 with _ | z
    · exfalso
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        p192.2.1, h] at h_drnd
    · exact ⟨z, rfl⟩
  obtain ⟨_, h204_z⟩ := h204_some
  have p204 := intParam_of_some hL_full (by decide) h204_z
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    params, Spec.Layout.ElemType.srcType, Spec.Layout.ElemType.f32,
    p224.2.1, p180.2.1, p192.2.1, p472.2.1, p536.2.1, p528.2.1, p544.2.1,
    p112.2.1, p136.2.1, p128.2.1, p144.2.1, p464.2.1, p96.2.1, p196.2.1,
    p176.2.1, p504.2.1, p204.2.1] at h_b h_h h_d h_lqrnd h_unpad h_align16 h_stride_mod8 h_stride_nonneg h_grid h_kt2
  have p224_b := p224.2.2; have p180_b := p180.2.2; have p192_b := p192.2.2
  have p472_b := p472.2.2; have p536_b := p536.2.2; have p528_b := p528.2.2; have p544_b := p544.2.2
  have p112_b := p112.2.2; have p136_b := p136.2.2; have p128_b := p128.2.2; have p144_b := p144.2.2
  have p624_b := p624.2.2; have p464_b := p464.2.2; have p96_b  := p96.2.2
  have p196_b := p196.2.2; have p176_b := p176.2.2; have p212_b := p212.2.2
  have p504_b := p504.2.2; have p204_b := p204.2.2
  simp only [Width.bits, Int.reducePow] at p224_b p180_b p192_b p472_b p536_b p528_b p544_b p112_b p136_b p128_b p144_b p624_b p464_b p96_b p196_b p176_b p212_b p504_b p204_b
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h_b h_h h_d h_lqrnd h_lq_pos h_unpad h_align16 h_stride_mod8 h_stride_nonneg h_grid h_kt2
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
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (sz.D : ℤ) + 31)]; omega
    rw [hdiv128] at h_drnd
    exact (signedBits_eq_of_nonneg p204.2.2.1 p204.2.2.2 (by decide) h_drnd).2
  have h_unpad_eq : paramInt L 464 .w8 = if paramInt L 224 .w64 = 0 then 0 else 1 := by
    by_cases hcu : paramInt L 224 .w64 = 0 <;> simp_all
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
  rcases h_stride_nonneg with ⟨hsn1, hsn2, hsn3, hsn4, hsn5, hsn6⟩
  rcases h_stride_mod8 with ⟨hsm1, hsm2, hsm3, hsm4, hsm5, hsm6⟩
  have hs_o_b_b : 0 ≤ paramInt L 128 .w64 ∧ paramInt L 128 .w64 < 2 ^ 63 ∧ paramInt L 128 .w64 % 8 = 0 := by
    have hlt : paramInt L 128 .w64 < 9223372036854775808 := by split_ifs at hsn1 <;> omega
    simp only [hlt, ↓reduceIte] at hsm1
    try simp only [Int.tmod_eq_emod_of_nonneg p128_b.1] at hsm1
    exact ⟨p128_b.1, by omega, by omega⟩
  have hs_o_r_b : 0 ≤ paramInt L 136 .w64 ∧ paramInt L 136 .w64 < 2 ^ 63 ∧ paramInt L 136 .w64 % 8 = 0 := by
    have hlt : paramInt L 136 .w64 < 9223372036854775808 := by split_ifs at hsn2 <;> omega
    simp only [hlt, ↓reduceIte] at hsm2
    try simp only [Int.tmod_eq_emod_of_nonneg p136_b.1] at hsm2
    exact ⟨p136_b.1, by omega, by omega⟩
  have hs_o_h_b : 0 ≤ paramInt L 144 .w64 ∧ paramInt L 144 .w64 < 2 ^ 63 ∧ paramInt L 144 .w64 % 8 = 0 := by
    have hlt : paramInt L 144 .w64 < 9223372036854775808 := by split_ifs at hsn3 <;> omega
    simp only [hlt, ↓reduceIte] at hsm3
    try simp only [Int.tmod_eq_emod_of_nonneg p144_b.1] at hsm3
    exact ⟨p144_b.1, by omega, by omega⟩
  have hs_do_b_b : 0 ≤ paramInt L 528 .w64 ∧ paramInt L 528 .w64 < 2 ^ 63 ∧ paramInt L 528 .w64 % 8 = 0 := by
    have hlt : paramInt L 528 .w64 < 9223372036854775808 := by split_ifs at hsn4 <;> omega
    simp only [hlt, ↓reduceIte] at hsm4
    try simp only [Int.tmod_eq_emod_of_nonneg p528_b.1] at hsm4
    exact ⟨p528_b.1, by omega, by omega⟩
  have hs_do_r_b : 0 ≤ paramInt L 536 .w64 ∧ paramInt L 536 .w64 < 2 ^ 63 ∧ paramInt L 536 .w64 % 8 = 0 := by
    have hlt : paramInt L 536 .w64 < 9223372036854775808 := by split_ifs at hsn5 <;> omega
    simp only [hlt, ↓reduceIte] at hsm5
    try simp only [Int.tmod_eq_emod_of_nonneg p536_b.1] at hsm5
    exact ⟨p536_b.1, by omega, by omega⟩
  have hs_do_h_b : 0 ≤ paramInt L 544 .w64 ∧ paramInt L 544 .w64 < 2 ^ 63 ∧ paramInt L 544 .w64 % 8 = 0 := by
    have hlt : paramInt L 544 .w64 < 9223372036854775808 := by split_ifs at hsn6 <;> omega
    simp only [hlt, ↓reduceIte] at hsm6
    try simp only [Int.tmod_eq_emod_of_nonneg p544_b.1] at hsm6
    exact ⟨p544_b.1, by omega, by omega⟩
  have hp_o_b : 0 ≤ paramInt L 112 .w64 ∧ paramInt L 112 .w64 < 2 ^ 64 ∧ paramInt L 112 .w64 % 16 = 0 := by
    try simp only [Int.tmod_eq_emod_of_nonneg p112_b.1] at h_align16
    exact ⟨p112_b.1, by omega, by omega⟩
  have hp_do_b : 0 ≤ paramInt L 472 .w64 ∧ paramInt L 472 .w64 < 2 ^ 64 ∧ paramInt L 472 .w64 % 16 = 0 := by
    try simp only [Int.tmod_eq_emod_of_nonneg p472_b.1] at h_align16
    exact ⟨p472_b.1, by omega, by omega⟩
  have hp_dqa_b : 0 ≤ paramInt L 504 .w64 ∧ paramInt L 504 .w64 < 2 ^ 64 ∧ paramInt L 504 .w64 % 16 = 0 := by
    try simp only [Int.tmod_eq_emod_of_nonneg p504_b.1] at h_align16
    exact ⟨p504_b.1, by omega, by omega⟩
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
      (∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32) ∧
      paramInt L 504 .w64 + 4 * (((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128) ≤ 2 ^ 64 := by
    intro hcu
    have hseq_all : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 := by
      intro b
      have hsb := h_seqq ⟨b, ()⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, p180.2.1, hcu, hs180_v] at hsb
      omega
    have hdqa_bound : paramInt L 504 .w64 + 4 * (((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128) ≤ 2 ^ 64 := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.Layout.ElemType.srcType, Spec.Layout.ElemType.f32,
        p224.2.1, p504.2.1, p96.2.1, p204.2.1, p196.2.1, p176.2.1,
        hcu, hs176_v, hs196_v, hs96_v, hs204_v] at h_dqa_mem
      linarith
    exact ⟨hseq_all, hdqa_bound⟩
  have h_cu_nz_p : paramInt L 224 .w64 ≠ 0 →
      0 < paramInt L 224 .w64 ∧
      paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) ≤ 2 ^ 64 ∧
      ∃ tq_raw : ℤ, MemRead.intAt? L.param 212 .w32 = some tq_raw ∧
        (0 < sz.B → tq_raw < 2 ^ 31 ∧ signedBits .w32 tq_raw = tq_raw) ∧
        paramInt L 504 .w64 + 4 * ((signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128) ≤ 2 ^ 64 ∧
        ∀ b : Fin sz.B, ∃ cu_b cu_b1 : ℤ,
          MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some cu_b ∧
          MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu_b) ∧
          MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some cu_b1 ∧
          MemRead.load M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some (.int cu_b1) ∧
          0 ≤ cu_b ∧ cu_b ≤ cu_b1 ∧ cu_b1 < 2 ^ 31 ∧
          cu_b1 ≤ signedBits .w32 tq_raw ∧
          cu_b1 - cu_b = (sz.seqlen_q b : ℤ) ∧
          (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32 := by
    intro hcu
    have hcu_pos : 0 < paramInt L 224 .w64 := by omega
    have hcu_mem_b : paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) ≤ 2 ^ 64 := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        p224.2.1, p176.2.1, hcu, hs176_v] at h_cu_mem
      linarith
    have hdqa_bound : paramInt L 504 .w64 + 4 * ((signedBits .w32 (paramInt L 212 .w32) + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128) ≤ 2 ^ 64 := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.Layout.ElemType.srcType, Spec.Layout.ElemType.f32,
        p224.2.1, p212.2.1, p504.2.1, p96.2.1, p204.2.1, p176.2.1,
        hcu, hs176_v, hs96_v, hs204_v] at h_dqa_mem
      linarith
    have h_all_b : ∀ b : Fin sz.B, ∃ cu_b cu_b1 : ℤ,
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some cu_b ∧
        MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu_b) ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some cu_b1 ∧
        MemRead.load M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some (.int cu_b1) ∧
        0 ≤ cu_b ∧ cu_b ≤ cu_b1 ∧ cu_b1 < 2 ^ 31 ∧
        cu_b1 ≤ signedBits .w32 (paramInt L 212 .w32) ∧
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
            p224.2.1, p212.2.1, p180.2.1, hcu, hs180_v, hp0, hp1, heq1, hcb0, hcb1] at hsb hok
          have hok4 : 0 ≤ signedBits .w32 cu_b ∧ signedBits .w32 cu_b ≤ signedBits .w32 cu_b1 ∧
              signedBits .w32 cu_b1 ≤ signedBits .w32 (paramInt L 212 .w32) ∧
              signedBits .w32 cu_b1 - signedBits .w32 cu_b ≤ paramInt L 180 .w32 := by
            rcases hok with hok | ⟨r, hok, _⟩ <;> split_ifs at hok <;> simp_all
          obtain ⟨hcb_lt31, hcb_eq⟩ := (signedBits_nonneg_iff_of_fits hc0_lo hc0_hi).mp hok4.1
          obtain ⟨hcb1_lt31, hcb1_eq⟩ := (signedBits_nonneg_iff_of_fits hc1_lo hc1_hi).mp (by linarith [hok4.1, hok4.2.1])
          simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hcb_lt31 hcb1_lt31
          exact ⟨cu_b, cu_b1, rfl, hl0, rfl, hl1, hc0_lo, by omega, hcb1_lt31, by omega, by omega, by omega⟩
    have htq_pos : 0 < sz.B → paramInt L 212 .w32 < 2 ^ 31 ∧ signedBits .w32 (paramInt L 212 .w32) = paramInt L 212 .w32 := by
      intro hBpos
      obtain ⟨cb0, cb1, _, _, _, _, hc0_0, hle0, _, hc1_tq, _, _⟩ := h_all_b ⟨0, hBpos⟩
      obtain ⟨hlt31, heq31⟩ := (signedBits_nonneg_iff_of_fits p212.2.2.1 p212.2.2.2).mp (by omega)
      simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hlt31
      exact ⟨by omega, heq31⟩
    exact ⟨hcu_pos, hcu_mem_b, paramInt L 212 .w32, p212.2.1, htq_pos, hdqa_bound, h_all_b⟩
  exact {
    h_clear := h_clear_eq, hntid := hntid, hgx := hgx_eq, hgy := hgy_eq, hgz := hgz_eq,
    hB_lt := by omega, hH_lt := by omega,
    hload_224 := p224.1, hint_224 := p224.2.1,
    hload_180 := p180.1, hint_180 := p180.2.1,
    hload_192 := p192.1, hint_192 := p192.2.1,
    hload_472 := p472.1, hint_472 := p472.2.1,
    hload_536 := p536.1, hint_536 := p536.2.1,
    hload_528 := p528.1, hint_528 := p528.2.1,
    hload_544 := p544.1, hint_544 := p544.2.1,
    hload_112 := p112.1, hint_112 := p112.2.1,
    hload_136 := p136.1, hint_136 := p136.2.1,
    hload_128 := p128.1, hint_128 := p128.2.1,
    hload_144 := p144.1, hint_144 := p144.2.1,
    hload_624 := p624.1, hint_624 := p624.2.1,
    hload_464 := p464.1, hint_464 := p464.2.1,
    hload_96  := p96.1,  hint_96  := p96.2.1,
    hload_196 := p196.1, hint_196 := p196.2.1,
    hload_176 := p176.1, hint_176 := p176.2.1,
    hload_212 := p212.1, hint_212 := p212.2.1,
    hload_504 := p504.1, hint_504 := p504.2.1,
    hload_204 := p204.1, hint_204 := p204.2.1,
    h_b := h_b_eq, h_h := h_h_eq, h_d := h_d_eq, hD_bounds := hD_b,
    h_drnd := h_drnd_eq, h_unpad := h_unpad_eq,
    hlq := hlq_b, hlqrnd := hlqrnd_b,
    hp_cu_fit := p224_b, hp_212_fit := p212_b, hp_624_fit := p624_b,
    hp_o := hp_o_b, hp_do := hp_do_b, hp_dqa := hp_dqa_b,
    hs_o_b := hs_o_b_b, hs_o_r := hs_o_r_b, hs_o_h := hs_o_h_b,
    hs_do_b := hs_do_b_b, hs_do_r := hs_do_r_b, hs_do_h := hs_do_h_b,
    h_cu_zero := h_cu_zero_p, h_cu_nz := h_cu_nz_p
  }

private theorem cu_mono {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (hcu : paramInt L 224 .w64 ≠ 0) :
    ∀ (b₁ b₂ : ℕ), b₁ ≤ b₂ → b₂ ≤ sz.B →
      ∀ (v₁ v₂ : ℤ),
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (b₁ : ℤ) * 4).toNat .w32 = some v₁ →
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (b₂ : ℤ) * 4).toNat .w32 = some v₂ →
        v₁ ≤ v₂ := by
  obtain ⟨_, _, _, _, _, _, hall_b⟩ := F.h_cu_nz hcu
  intro b₁ b₂ hle
  induction b₂ with
  | zero =>
    intro _ v₁ v₂ hv₁ hv₂
    obtain rfl : b₁ = 0 := by omega
    rw [hv₁] at hv₂; injection hv₂ with heq; omega
  | succ k ih =>
    intro hkB v₁ v₂ hv₁ hv₂
    by_cases hbk : b₁ = k + 1
    · subst hbk; rw [hv₁] at hv₂; injection hv₂ with heq; omega
    · obtain ⟨cu_k, cu_k1, hck, _, hck1, _, _, hle_k, _, _, _, _⟩ := hall_b ⟨k, by omega⟩
      simp only [Fin.val_mk] at hck hck1
      have hck1' : MemRead.intAt? M₀ (paramInt L 224 .w64 + ↑(k + 1) * 4).toNat .w32 = some cu_k1 := by
        simpa [Nat.cast_add, Nat.cast_one] using hck1
      rw [hck1'] at hv₂; injection hv₂ with heq; subst heq
      exact le_trans (ih (by omega) (by omega) v₁ cu_k hv₁ hck) hle_k

set_option maxHeartbeats 8000000 in
private theorem eval_input_bf16_views {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    (vidx : Nat) (hvidx : vidx = 0 ∨ vidx = 1) :
    ∃ view, layout.inputs[vidx]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ bi ii hi di : ℤ,
        view.shape.InShape [bi, ii, hi, di] ↔
          ∃ hb : 0 ≤ bi ∧ bi < sz.B,
            (0 ≤ ii ∧ ii < sz.seqlen_q ⟨bi.toNat, by omega⟩) ∧
            (0 ≤ hi ∧ hi < sz.H) ∧ (0 ≤ di ∧ di < sz.D)) ∧
      (∀ e : Spec.Shape.Index view.shape,
        ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (bi ii hi di : ℤ),
        Spec.Shape.Index.toInts e = [bi, ii, hi, di] →
        (paramInt L 224 .w64 = 0 →
          eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
            some (.pointer (paramInt L (if vidx = 0 then 112 else 472) .w64 +
              (bi * paramInt L (if vidx = 0 then 128 else 528) .w64 +
               ii * paramInt L (if vidx = 0 then 136 else 536) .w64 +
               hi * paramInt L (if vidx = 0 then 144 else 544) .w64 + di) * 2)
              (.float .bf16))) ∧
        (∀ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 → 0 ≤ cu_b → cu_b < 2 ^ 31 →
          MemRead.intAt? M₀ (paramInt L 224 .w64 + bi * 4).toNat .w32 = some cu_b →
          eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
            some (.pointer (paramInt L (if vidx = 0 then 112 else 472) .w64 +
              (cu_b * paramInt L (if vidx = 0 then 136 else 536) .w64 +
               ii * paramInt L (if vidx = 0 then 136 else 536) .w64 +
               hi * paramInt L (if vidx = 0 then 144 else 544) .w64 + di) * 2)
              (.float .bf16)))) := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
  rw [F.h_clear] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have hs128 := signedBits_w64_of_lt F.hs_o_b.2.1
  have hs136 := signedBits_w64_of_lt F.hs_o_r.2.1
  have hs144 := signedBits_w64_of_lt F.hs_o_h.2.1
  have hs528 := signedBits_w64_of_lt F.hs_do_b.2.1
  have hs536 := signedBits_w64_of_lt F.hs_do_r.2.1
  have hs544 := signedBits_w64_of_lt F.hs_do_h.2.1
  rcases hvidx with rfl | rfl
  · refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
    · intro bi ii hi di
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hi_b, hh_b, hd_b⟩ => ⟨hb, hi_b, hh_b, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd_b⟩,
             fun ⟨hb, hi_b, hh_b, hd_b⟩ => ⟨hb, hi_b, hh_b, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd_b⟩⟩
    · intro ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
      exact ⟨((i.o b_f i_f h_f d_f : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩
    · intro ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩ bi ii hi di he
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      constructor
      · intro hcu
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_112, F.hint_224, F.hint_128, F.hint_136, F.hint_144, hcu, hs128, hs136, hs144]
      · intro cu_b hcu hcu0 hcu31 hmem
        have hp : ¬ (paramInt L 224 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hp_cu_fit.1; omega
        have hsc : signedBits .w32 cu_b = cu_b := signedBits_w32_of_lt hcu31
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_112, F.hint_224, F.hint_128, F.hint_136, F.hint_144, hcu, hp, hmem, hsc, hs136, hs144]
  · refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
    · intro bi ii hi di
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hi_b, hh_b, hd_b⟩ => ⟨hb, hi_b, hh_b, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd_b⟩,
             fun ⟨hb, hi_b, hh_b, hd_b⟩ => ⟨hb, hi_b, hh_b, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd_b⟩⟩
    · intro ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
      exact ⟨((i.dout b_f i_f h_f d_f : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩
    · intro ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩ bi ii hi di he
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      constructor
      · intro hcu
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_472, F.hint_224, F.hint_528, F.hint_536, F.hint_544, hcu, hs528, hs536, hs544]
      · intro cu_b hcu hcu0 hcu31 hmem
        have hp : ¬ (paramInt L 224 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hp_cu_fit.1; omega
        have hsc : signedBits .w32 cu_b = cu_b := signedBits_w32_of_lt hcu31
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_472, F.hint_224, F.hint_528, F.hint_536, F.hint_544, hcu, hp, hmem, hsc, hs536, hs544]

set_option maxHeartbeats 8000000 in
private theorem eval_dpsum_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.outputs[0]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ bi hi ii : ℤ,
        view.shape.InShape [bi, hi, ii] ↔
          ∃ hb : 0 ≤ bi ∧ bi < sz.B,
            (0 ≤ hi ∧ hi < sz.H) ∧ (0 ≤ ii ∧ ii < sz.seqlen_q ⟨bi.toNat, by omega⟩)) ∧
      (paramInt L 224 .w64 = 0 →
        view.hasBuffer binding params L = true ∧
        (∀ c : ℤ, 0 ≤ c → c < (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32 →
          view.BufferCell params binding L (paramInt L 624 .w64 + c * 4) .w32) ∧
        (∀ (e : Spec.Shape.Index view.shape) (bi hi ii : ℤ),
          Spec.Shape.Index.toInts e = [bi, hi, ii] →
          eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
            some (.pointer (paramInt L 624 .w64 +
              (((bi * (sz.H : ℤ) + hi) * paramInt L 196 .w32 + ii) * 4))
              (.float .fp32)))) ∧
      (∀ tq_raw : ℤ, paramInt L 224 .w64 ≠ 0 →
        MemRead.intAt? L.param 212 .w32 = some tq_raw →
        view.hasBuffer binding params L = true ∧
        (∀ c : ℤ, 0 ≤ c → c < (sz.H : ℤ) * (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) →
          view.BufferCell params binding L (paramInt L 624 .w64 + c * 4) .w32) ∧
        (∀ (e : Spec.Shape.Index view.shape) (bi hi ii cu_b : ℤ),
          Spec.Shape.Index.toInts e = [bi, hi, ii] →
          0 ≤ cu_b → cu_b < 2 ^ 31 →
          MemRead.intAt? M₀ (paramInt L 224 .w64 + bi * 4).toNat .w32 = some cu_b →
          eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
            some (.pointer (paramInt L 624 .w64 +
              ((hi * (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) + 128 * bi + ii + cu_b) * 4))
              (.float .fp32)))) := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
  rw [F.h_clear] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have hs176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    rw [F.h_b]; exact signedBits_w32_of_lt (by have := F.hB_lt; omega)
  have hs196 : signedBits .w32 (paramInt L 196 .w32) = paramInt L 196 .w32 := signedBits_w32_of_lt F.hlqrnd.2.2
  have hs96 : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
    rw [F.h_h]; exact signedBits_w32_of_lt (by have := F.hH_lt; omega)
  refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
  · intro bi hi ii
    simp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
    exact ⟨fun ⟨hb, hh_b, hi_b⟩ => ⟨hb, hh_b, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hi_b⟩,
           fun ⟨hb, hh_b, hi_b⟩ => ⟨hb, hh_b, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hi_b⟩⟩
  · intro hcu
    have hunp : paramInt L 464 .w8 = 0 := by rw [F.h_unpad]; simp [hcu]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_624, F.hint_224, F.hint_176, F.hint_96, F.hint_196, hcu, hs176, hs96, hs196]
      rfl
    · intro c hc0 hcn
      refine Or.inr ⟨paramInt L 624 .w64, SrcType.float .fp32,
        (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32, ?_, rfl, c, hc0, hcn, rfl⟩
      dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_624, F.hint_224, F.hint_176, F.hint_96, F.hint_196, hcu, hs176, hs96, hs196]
    · intro ⟨b_f, h_f, i_f, ⟨⟩⟩ bi hi ii he
      simp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl⟩
      dsimp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_624, F.hint_464, F.hint_96, F.hint_196, hunp, hs96, hs196]
  · intro tq_raw hcu h212
    have hunp : paramInt L 464 .w8 = 1 := by rw [F.h_unpad]; simp [hcu]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_624, F.hint_224, F.hint_96, F.hint_176, h212, hcu, hs96, hs176]
      rfl
    · intro c hc0 hcn
      refine Or.inr ⟨paramInt L 624 .w64, SrcType.float .fp32,
        (sz.H : ℤ) * (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)), ?_, rfl, c, hc0, hcn, rfl⟩
      dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_624, F.hint_224, F.hint_96, F.hint_176, h212, hcu, hs96, hs176]
    · intro ⟨b_f, h_f, i_f, ⟨⟩⟩ bi hi ii cu_b he hcu0 hcu31 hmem
      simp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl⟩
      have hp : ¬ (paramInt L 224 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hp_cu_fit.1; omega
      have hsc : signedBits .w32 cu_b = cu_b := signedBits_w32_of_lt hcu31
      dsimp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_624, F.hint_464, F.hint_224, F.hint_176, h212, hunp, hcu, hp, hmem, hsc, hs176]

set_option maxHeartbeats 8000000 in
private theorem eval_dqa_out_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.outputs[1]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ bi ii hi di : ℤ,
        view.shape.InShape [bi, ii, hi, di] ↔
          ∃ hb : 0 ≤ bi ∧ bi < sz.B,
            (0 ≤ ii ∧ ii < sz.seqlen_q ⟨bi.toNat, by omega⟩) ∧
            (0 ≤ hi ∧ hi < sz.H) ∧ (0 ≤ di ∧ di < sz.D)) ∧
      (paramInt L 224 .w64 = 0 →
        view.hasBuffer binding params L = true ∧
        (∀ c : ℤ, 0 ≤ c → c < ((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128 →
          view.BufferCell params binding L (paramInt L 504 .w64 + c * 4) .w32) ∧
        (∀ (e : Spec.Shape.Index view.shape) (bi ii hi di : ℤ),
          Spec.Shape.Index.toInts e = [bi, ii, hi, di] →
          eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
            some (.pointer (paramInt L 504 .w64 +
              ((bi * paramInt L 196 .w32 + dqAccumRowZ ii di) * ((sz.H : ℤ) * 128)
                + hi * 128 + dqAccumColZ ii di) * 4)
              (.float .fp32)))) ∧
      (∀ tq_raw : ℤ, paramInt L 224 .w64 ≠ 0 →
        MemRead.intAt? L.param 212 .w32 = some tq_raw →
        view.hasBuffer binding params L = true ∧
        (∀ c : ℤ, 0 ≤ c → c < (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128 →
          view.BufferCell params binding L (paramInt L 504 .w64 + c * 4) .w32) ∧
        (∀ (e : Spec.Shape.Index view.shape) (bi ii hi di cu_b : ℤ),
          Spec.Shape.Index.toInts e = [bi, ii, hi, di] →
          0 ≤ cu_b → cu_b < 2 ^ 31 →
          MemRead.intAt? M₀ (paramInt L 224 .w64 + bi * 4).toNat .w32 = some cu_b →
          eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
            some (.pointer (paramInt L 504 .w64 +
              (((cu_b + 128 * bi) + dqAccumRowZ ii di) * ((sz.H : ℤ) * 128)
                + hi * 128 + dqAccumColZ ii di) * 4)
              (.float .fp32)))) := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
  rw [F.h_clear] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have hs176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    rw [F.h_b]; exact signedBits_w32_of_lt (by have := F.hB_lt; omega)
  have hs196 : signedBits .w32 (paramInt L 196 .w32) = paramInt L 196 .w32 := signedBits_w32_of_lt F.hlqrnd.2.2
  have hs96 : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
    rw [F.h_h]; exact signedBits_w32_of_lt (by have := F.hH_lt; omega)
  have hs204 : signedBits .w32 (paramInt L 204 .w32) = 128 := by
    rw [F.h_drnd]; decide
  refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
  · intro bi ii hi di
    simp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
    exact ⟨fun ⟨hb, hi_b, hh_b, hd_b⟩ => ⟨hb, hi_b, hh_b, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd_b⟩,
           fun ⟨hb, hi_b, hh_b, hd_b⟩ => ⟨hb, hi_b, hh_b, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd_b⟩⟩
  · intro hcu
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_224, F.hint_176, F.hint_196, F.hint_96, F.hint_204,
        hcu, hs176, hs196, hs96, hs204]
      rfl
    · intro c hc0 hcn
      refine Or.inr ⟨paramInt L 504 .w64, SrcType.float .fp32,
        ((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128, ?_, rfl, c, hc0, hcn, rfl⟩
      dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_224, F.hint_176, F.hint_196, F.hint_96, F.hint_204,
        hcu, hs176, hs196, hs96, hs204]
    · intro e bi ii hi di he
      rcases e with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
      simp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      dsimp only [Spec.TensorLayout.withAllocation, dqAccumRow, dqAccumCol, dqAccumRowZ, dqAccumColZ]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_224, F.hint_196, F.hint_96, F.hint_204,
        hcu, hs196, hs96, hs204,
        show ¬ (Int.tdiv 8 2 = 0) by decide, show ¬ ((8 : ℤ) * Int.tdiv 8 2 = 0) by decide]
  · intro tq_raw hcu h212
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_224, F.hint_176, F.hint_96, F.hint_204,
        h212, hcu, hs176, hs96, hs204]
      rfl
    · intro c hc0 hcn
      refine Or.inr ⟨paramInt L 504 .w64, SrcType.float .fp32,
        (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) * (sz.H : ℤ) * 128, ?_, rfl, c, hc0, hcn, rfl⟩
      dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_224, F.hint_176, F.hint_96, F.hint_204,
        h212, hcu, hs176, hs96, hs204]
    · intro e bi ii hi di cu_b he hcu0 hcu31 hmem
      rcases e with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
      simp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      have hp : ¬ (paramInt L 224 .w64 + (b_f : ℤ) * 4 < 0) := by
        have := F.hp_cu_fit.1; omega
      have hsc : signedBits .w32 cu_b = cu_b := signedBits_w32_of_lt hcu31
      dsimp only [Spec.TensorLayout.withAllocation, dqAccumRow, dqAccumCol, dqAccumRowZ, dqAccumColZ]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_224, F.hint_96, F.hint_204,
        hcu, hp, hmem, hsc, hs96, hs204,
        show ¬ (Int.tdiv 8 2 = 0) by decide, show ¬ ((8 : ℤ) * Int.tdiv 8 2 = 0) by decide]


/-! ## 6. Shared PTX `SymTerm` DAG Evaluation Lemmas -/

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

private theorem evalInt_setp_s16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp c ⟨.s, .w16⟩) a b) =
      some (if c.eval (toSigned .w16 x) (toSigned .w16 y) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, ↓reduceIte, Option.map_some]

private theorem evalInt_cvt_u8_u16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 8) :
    evalInt env M (.app1 (.cvt false .w8 false .w16 .w16) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_cvt_u32_64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {sd : Bool} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w32 sd .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_cvt_u64_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some (x % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have h1 : (x % 2 ^ 64) % 2 ^ 32 = x % 2 ^ 32 := by omega
  rw [h1, Int.emod_emod]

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

private theorem evalInt_mulWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 32) :
    evalInt env M (.app2 (.mulWide ⟨.u, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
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

private theorem evalInt_sub64_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) = some ((x - y) % 2 ^ 64) := by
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

private theorem indicesAt_3_eq {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : Nat}
    {a b c : SymTerm} {va vb vc : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) (hc : evalInt env M₀ c = some vc) :
    (ViewElem.mk v [a, b, c]).indicesAt env M₀ = some [va, vb, vc] := by
  simp [ViewElem.indicesAt, ha, hb, hc]

private theorem indicesAt_4_eq {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : Nat}
    {a b c d : SymTerm} {va vb vc vd : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hc : evalInt env M₀ c = some vc) (hd : evalInt env M₀ d = some vd) :
    (ViewElem.mk v [a, b, c, d]).indicesAt env M₀ = some [va, vb, vc, vd] := by
  simp [ViewElem.indicesAt, ha, hb, hc, hd]

private theorem eval_tid_mod8 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w32⟩) (.var .tid) (.const 7)) = some ((t % 8 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => ((tid % 8 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t9 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t9 = some ((t / 8 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => ((tid / 8 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_t10 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t10 = some ((t / 8 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => ((tid / 8 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_rd_col_tid {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t274 = some (((t % 8) * 8 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_rd_col_or64 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .or ⟨.b, .w32⟩) t274 (.const 64)) = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_rd_col_64 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t277 = some (((t % 8) * 8 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_rd_idx_c2 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t284 = some (((t % 8) * 8 + 2 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 + 2 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_rd_idx_c4 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t285 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 + 4 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_rd_idx_c6 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t286 = some (((t % 8) * 8 + 6 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 + 6 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_rd_idx_c64 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t290 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 + 64 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_rd_idx_c66 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t291 = some (((t % 8) * 8 + 66 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 + 66 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_rd_idx_c68 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t292 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 + 68 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem eval_rd_idx_c70 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M t293 = some (((t % 8) * 8 + 70 : ℕ) : ℤ) :=
  evalInt_tid_of_check (f := fun tid => (((tid % 8) * 8 + 70 : ℕ) : ℤ)) he.htid ht rfl rfl

private theorem ctaidX_mul64_lt31 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cx : Nat} (hcx : cx < L.nctaid.x) :
    0 ≤ 64 * (cx : ℤ) ∧ 64 * (cx : ℤ) < 2 ^ 31 := by
  have h1 := F.hgx; have h2 := F.hlq; omega

private theorem cta_tile_le_lqrnd {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cx : Nat} {b : Fin sz.B} (hguard : 64 * (cx : ℤ) < (sz.seqlen_q b : ℤ)) :
    64 * (cx : ℤ) + 64 ≤ paramInt L 196 .w32 := by
  have hseq_le : (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32 := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · rw [(F.h_cu_zero hcu).1 b]
    · obtain ⟨_, _, _, _, _, _, hall_b⟩ := F.h_cu_nz hcu
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsle⟩ := hall_b b
      exact hsle
  have hlqr := F.hlqrnd
  omega

private theorem eval_t0_t3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) :
    evalInt env M₀ t0 = some (if paramInt L 224 .w64 ≠ 0 then 1 else 0) ∧
    evalInt env M₀ t3 = some (if paramInt L 224 .w64 = 0 then 1 else 0) := by
  have hp := evalInt_env_param he M₀ F.hload_224
  have h0_iff := toSigned_w64_eq_zero_iff F.hp_cu_fit.1 F.hp_cu_fit.2
  constructor
  · unfold t0
    rw [evalInt_setp_s64 hp (evalInt_const env M₀ 0)]
    simp only [Cmp.eval, decide_eq_true_eq, show toSigned .w64 0 = 0 by decide, ne_eq, h0_iff]
  · unfold t3
    rw [evalInt_setp_s64 hp (evalInt_const env M₀ 0)]
    simp only [Cmp.eval, decide_eq_true_eq, show toSigned .w64 0 = 0 by decide, h0_iff]

private theorem eval_t4_flags {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcy : cid.y < sz.B) :
    (paramInt L 224 .w64 = 0 →
      evalInt env M₀ t13 = some 1 ∧
      evalInt env M₀ t50 = some 0 ∧
      evalInt env M₀ t4 = some 4294967295) ∧
    (paramInt L 224 .w64 ≠ 0 → ∃ cu_b cu_b1 : ℤ,
      MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
      MemRead.intAt? M₀ (paramInt L 224 .w64 + ((cid.y : ℤ) + 1) * 4).toNat .w32 = some cu_b1 ∧
      MemRead.load M₀ (paramInt L 224 .w64 + ((cid.y : ℤ) + 1) * 4).toNat .w32 = some (.int cu_b1) ∧
      0 ≤ cu_b ∧ cu_b ≤ cu_b1 ∧ cu_b1 < 2 ^ 31 ∧
      cu_b1 - cu_b = (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧
      (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ≤ paramInt L 180 .w32 ∧
      evalInt env M₀ t1 = some (paramInt L 224 .w64 + (cid.y : ℤ) * 4) ∧
      evalInt env M₀ t13 = some 0 ∧
      evalInt env M₀ t50 = some 1 ∧
      evalInt env M₀ t52 = some cu_b ∧
      evalInt env M₀ t4 = some cu_b) := by
  obtain ⟨_, ht3⟩ := eval_t0_t3 F he
  constructor
  · intro hcu
    simp only [hcu, ↓reduceIte] at ht3
    have ht4 : evalInt env M₀ t4 = some 4294967295 := by
      unfold t4; rw [evalInt, evalVal_selp_true (evalVal_of_evalInt ht3)]; rfl
    have heq : evalInt env M₀ t13 = some 1 := by
      unfold t13; rw [evalInt_setp_s32 ht4 (evalInt_const env M₀ 4294967295)]; decide
    have hne : evalInt env M₀ t50 = some 0 := by
      unfold t50; rw [evalInt_setp_s32 ht4 (evalInt_const env M₀ 4294967295)]; decide
    exact ⟨heq, hne, ht4⟩
  · intro hcu
    simp only [hcu, ↓reduceIte] at ht3
    obtain ⟨hcu_pos, hcu_mem, _, _, _, _, hall_b⟩ := F.h_cu_nz hcu
    obtain ⟨cu_b, cu_b1, hint0, hl0, hint1, hl1, hc0, hle, hc1_31, _, hdiff, hseq_le⟩ := hall_b ⟨cid.y, hcy⟩
    simp only [Fin.val_mk] at hint0 hl0 hint1 hl1
    have hB_lt := F.hB_lt
    have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy]
    have hmw0 := evalInt_mulWide_u32 hcy_v (evalInt_const env M₀ 4) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    have ht1 : evalInt env M₀ t1 = some (paramInt L 224 .w64 + (cid.y : ℤ) * 4) := by
      unfold t1
      rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_224) hmw0, Int.emod_eq_of_lt (by omega) (by omega)]
    have hinit1 : evalInt env M₀ (.app1 (.initCell .w32) t1) = some cu_b := evalInt_initCell ht1 (by omega) hl0
    have ht4 : evalInt env M₀ t4 = some cu_b := by
      unfold t4; rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht3), ← evalInt, hinit1]
    have heq : evalInt env M₀ t13 = some 0 := by
      unfold t13
      rw [evalInt_setp_s32 ht4 (evalInt_const env M₀ 4294967295)]
      simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : cu_b < 2147483648),
        show toSigned .w32 4294967295 = -1 by decide]
      rw [if_neg (by omega)]
    have hne : evalInt env M₀ t50 = some 1 := by
      unfold t50
      rw [evalInt_setp_s32 ht4 (evalInt_const env M₀ 4294967295)]
      simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : cu_b < 2147483648),
        show toSigned .w32 4294967295 = -1 by decide]
      rw [if_pos (by omega)]
    have hcu64 : evalInt env M₀ t52 = some cu_b := evalInt_cvt_u32_64 (sd := false) ht4 hc0 (by omega)
    exact ⟨cu_b, cu_b1, hint0, hint1, hl1, hc0, hle, hc1_31, hdiff, hseq_le, ht1, heq, hne, hcu64, ht4⟩

private theorem eval_t5 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcy : cid.y < sz.B) :
    evalInt env M₀ t5 = some (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧
    (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ≤ paramInt L 180 .w32 := by
  unfold t5
  obtain ⟨ht0, _⟩ := eval_t0_t3 F he
  obtain ⟨_, h4_nz⟩ := eval_t4_flags F he hcy
  by_cases hcu : paramInt L 224 .w64 = 0
  · simp only [hcu, ne_eq, not_true_eq_false, ↓reduceIte] at ht0
    rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht0), ← evalInt, evalInt_env_param he M₀ F.hload_180]
    have hseq := (F.h_cu_zero hcu).1 ⟨cid.y, hcy⟩
    exact ⟨by rw [hseq], by omega⟩
  · simp only [hcu, ne_eq, not_false_eq_true, ↓reduceIte] at ht0
    rw [evalInt, evalVal_selp_true (evalVal_of_evalInt ht0), ← evalInt]
    obtain ⟨hcu_pos, hcu_mem, _, _, _, _, _⟩ := F.h_cu_nz hcu
    obtain ⟨cu_b, cu_b1, _, _, hl1, _, _, _, hdiff, hseq_le, ht1, _, _, _, ht4⟩ := h4_nz hcu
    have ht2 : evalInt env M₀ t2 = some (paramInt L 224 .w64 + ((cid.y : ℤ) + 1) * 4) := by
      unfold t2
      rw [evalInt_add64 (bas := .b) ht1 (evalInt_const env M₀ 4),
          show paramInt L 224 .w64 + (cid.y : ℤ) * 4 + 4 = paramInt L 224 .w64 + ((cid.y : ℤ) + 1) * 4 by ring,
          Int.emod_eq_of_lt (by omega) (by omega)]
    have hc2 : evalInt env M₀ (.app1 (.initCell .w32) t2) = some cu_b1 := evalInt_initCell ht2 (by omega) hl1
    rw [evalInt_sub32_mod (bas := .s) hc2 ht4, hdiff, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := F.hlq.2; omega)]
    exact ⟨rfl, hseq_le⟩

private theorem eval_t6 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) :
    evalInt env M₀ t6 = some (64 * (cid.x : ℤ)) := by
  unfold t6
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hb := ctaidX_mul64_lt31 F hcx
  rw [evalInt_shl32_lit (bas := .b) 6 6 (by decide) (by decide) hcx_v,
      show (cid.x : ℤ) * 2 ^ 6 = 64 * (cid.x : ℤ) by ring,
      Int.emod_eq_of_lt hb.1 (by omega)]

private theorem eval_t7 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) :
    evalInt env M₀ t7 = some (if 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) then 1 else 0) := by
  unfold t7
  obtain ⟨ht5, hseq_le⟩ := eval_t5 F he hcy
  have ht6 := eval_t6 F he hcx
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hseq_31 : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) < 2147483648 := by have := F.hlq.2; omega
  have hb5_31 : 64 * (cid.x : ℤ) < 2147483648 := by omega
  have hsetp : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w32⟩) t5 t6) =
      some (if (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ≤ 64 * (cid.x : ℤ) then 1 else 0) := by
    rw [evalInt_setp_s32 ht5 ht6]
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hseq_31, toSigned_w32_of_lt hb5_31]
  rw [evalInt_pnot hsetp]
  congr 1; split_ifs <;> omega

private theorem holdsIn_t8 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (ht : t < 256) :
    HoldsIn env M₀ t8 ↔ 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ t % 8 = 0 := by
  unfold t8
  have ht7 := eval_t7 F he hcx hcy
  have hmod8 := eval_tid_mod8 M₀ he ht
  have hsp := evalInt_setp_s32 (c := .ne) hmod8 (evalInt_const env M₀ 0)
  simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : ((t % 8 : ℕ) : ℤ) < 2147483648),
    show toSigned .w32 0 = 0 by decide] at hsp
  have hpnot := evalInt_pnot hsp
  have hand := evalInt_pbin_and ht7 hpnot
  rw [holdsIn_iff_evalInt hand]
  split_ifs <;> omega

/-! ## 7. Unconditional Proof of `read_events_land` -/

private theorem holdsIn_read_guards {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (ht : t < 256) :
    (HoldsIn env M₀ t276 ↔ 64 * (cid.x : ℤ) + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ ((t % 8) * 8 : ℕ) < (sz.D : ℤ)) ∧
    (HoldsIn env M₀ t288 ↔ 64 * (cid.x : ℤ) + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ ((t % 8) * 8 + 64 : ℕ) < (sz.D : ℤ)) ∧
    (HoldsIn env M₀ t295 ↔ 64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ ((t % 8) * 8 : ℕ) < (sz.D : ℤ)) ∧
    (HoldsIn env M₀ t300 ↔ 64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ ((t % 8) * 8 + 64 : ℕ) < (sz.D : ℤ)) ∧
    (HoldsIn env M₀ t276 ↔ 64 * (cid.x : ℤ) + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ ((t % 8) * 8 : ℕ) < (sz.D : ℤ)) ∧
    (HoldsIn env M₀ t288 ↔ 64 * (cid.x : ℤ) + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ ((t % 8) * 8 + 64 : ℕ) < (sz.D : ℤ)) := by
  obtain ⟨ht5, hseq_le⟩ := eval_t5 F he hcy
  have ht6 := eval_t6 F he hcx
  have ht7 := eval_t7 F he hcx hcy
  have hrt := eval_t9 M₀ he ht
  have hrt32 : evalInt env M₀ (.app1 (.cvt false .w64 false .w32 .w32) t10) = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tid_of_check (f := fun tid => ((tid / 8 : ℕ) : ℤ)) he.htid ht rfl rfl
  have hct := eval_rd_col_tid M₀ he ht
  have hct64 := eval_rd_col_or64 M₀ he ht
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hseq_31 : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) < 2 ^ 31 := lt_of_le_of_lt hseq_le F.hlq.2
  have hD_b := F.hD_bounds
  have hD_31 : (sz.D : ℤ) < 2147483648 := by omega
  have hp192 : evalInt env M₀ (.var (.param 192 .w32)) = some (sz.D : ℤ) := by
    rw [← F.h_d]; exact evalInt_env_param he M₀ F.hload_192
  have hrem_seq : evalInt env M₀ t272 = some (((sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ)) % 2 ^ 32) :=
    evalInt_sub32_mod (bas := .s) ht5 ht6
  have hc0 : evalInt env M₀ t275 = some (if ((t % 8) * 8 : ℕ) < (sz.D : ℤ) then 1 else 0) := by
    unfold t275
    have hsp := evalInt_setp_s32 (c := .ge) hct hp192
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : (((t % 8) * 8 : ℕ) : ℤ) < 2147483648), toSigned_w32_of_lt hD_31] at hsp
    rw [evalInt_pnot hsp]; congr 1; split_ifs <;> omega
  have hc64 : evalInt env M₀ t287 = some (if ((t % 8) * 8 + 64 : ℕ) < (sz.D : ℤ) then 1 else 0) := by
    unfold t287
    have hsp := evalInt_setp_s32 (c := .ge) hct64 hp192
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) < 2147483648), toSigned_w32_of_lt hD_31] at hsp
    rw [evalInt_pnot hsp]; congr 1; split_ifs <;> omega
  have mk_rg : ∀ (rt : SymTerm), evalInt env M₀ rt = some ((t / 8 : ℕ) : ℤ) →
      evalInt env M₀ (.app2 (.pbin .and) t7 (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) rt t272))) =
        some (if 64 * (cid.x : ℤ) + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) then 1 else 0) := by
    intro rt hrt_ev
    have hsp := evalInt_setp_s32 (c := .ge) hrt_ev hrem_seq
    have hpnot := evalInt_pnot hsp
    rw [evalInt_pbin_and ht7 hpnot]
    congr 1
    by_cases hlt : 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ)
    · have hdm : ((sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ)) % 2 ^ 32 =
          (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by linarith [hseq_31, hb5.1])
      simp only [Cmp.eval, decide_eq_true_eq, hlt, ↓reduceIte, true_and, hdm,
        toSigned_w32_of_lt (by linarith [hseq_31, hb5.1] : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ) < 2147483648),
        toSigned_w32_of_lt (by omega : ((t / 8 : ℕ) : ℤ) < 2147483648)]
      split_ifs <;> omega
    · simp only [hlt, ↓reduceIte, reduceCtorEq, false_and]; split_ifs <;> omega
  have hgr0 : evalInt env M₀ t273 = some (if 64 * (cid.x : ℤ) + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) then 1 else 0) :=
    mk_rg t9 hrt
  have hgr32 : evalInt env M₀ t294 = some (if 64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) then 1 else 0) := by
    unfold t294
    have hadd := evalInt_add32_exact (bas := .s) hrt32 (evalInt_const env M₀ 32) (by omega) (by omega)
    have hsp := evalInt_setp_s32 (c := .ge) hadd hrem_seq
    have hpnot := evalInt_pnot hsp
    rw [evalInt_pbin_and ht7 hpnot]
    congr 1
    by_cases hlt : 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ)
    · have hdm : ((sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ)) % 2 ^ 32 =
          (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by linarith [hseq_31, hb5.1])
      simp only [Cmp.eval, decide_eq_true_eq, hlt, ↓reduceIte, true_and, hdm,
        toSigned_w32_of_lt (by linarith [hseq_31, hb5.1] : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * (cid.x : ℤ) < 2147483648),
        toSigned_w32_of_lt (by omega : ((t / 8 : ℕ) : ℤ) + 32 < 2147483648)]
      split_ifs <;> omega
    · simp only [hlt, ↓reduceIte, reduceCtorEq, false_and]; split_ifs <;> omega
  have hg0 := evalInt_pbin_and hgr0 hc0
  have hg1 := evalInt_pbin_and hgr0 hc64
  have hg2 := evalInt_pbin_and hgr32 hc0
  have hg3 := evalInt_pbin_and hgr32 hc64

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold t276; rw [holdsIn_iff_evalInt hg0]; split_ifs <;> omega
  · unfold t288; rw [holdsIn_iff_evalInt hg1]; split_ifs <;> omega
  · unfold t295; rw [holdsIn_iff_evalInt hg2]; split_ifs <;> omega
  · unfold t300; rw [holdsIn_iff_evalInt hg3]; split_ifs <;> omega
  · unfold t276; rw [holdsIn_iff_evalInt hg0]; split_ifs <;> omega
  · unfold t288; rw [holdsIn_iff_evalInt hg1]; split_ifs <;> omega

set_option maxHeartbeats 8000000 in
private theorem eval_read_bf16_addrs {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    (vidx : Nat) (hvidx : vidx = 0 ∨ vidx = 1)
    {batchBase : ℤ}
    (hbatch : (paramInt L 224 .w64 = 0 ∧ batchBase = (cid.y : ℤ) * paramInt L (if vidx = 0 then 128 else 528) .w64) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        batchBase = cu_b * paramInt L (if vidx = 0 then 136 else 536) .w64)) :
    let ptrOff := if vidx = 0 then 112 else 472
    let srOff  := if vidx = 0 then 136 else 536
    let shOff  := if vidx = 0 then 144 else 544
    let a0 := if vidx = 0 then t304 else t281
    let a1 := if vidx = 0 then t305 else t289
    let b0 := if vidx = 0 then t307 else t298
    let b1 := if vidx = 0 then t308 else t301
    let base0 := paramInt L ptrOff .w64 + (batchBase + (64 * (cid.x : ℤ) + (t / 8 : ℕ)) * paramInt L srOff .w64 + (cid.z : ℤ) * paramInt L shOff .w64 + ((t % 8) * 8 : ℕ)) * 2
    let base1 := paramInt L ptrOff .w64 + (batchBase + (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) * paramInt L srOff .w64 + (cid.z : ℤ) * paramInt L shOff .w64 + ((t % 8) * 8 : ℕ)) * 2
    evalInt env M₀ t283 = some (64 * (cid.x : ℤ) + (t / 8 : ℕ)) ∧
    evalInt env M₀ t299 = some (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) ∧
    evalInt env M₀ a0 = some (base0 % 2 ^ 64) ∧
    evalInt env M₀ a1 = some ((base0 + 128) % 2 ^ 64) ∧
    evalInt env M₀ b0 = some (base1 % 2 ^ 64) ∧
    evalInt env M₀ b1 = some ((base1 + 128) % 2 ^ 64) := by
  dsimp only
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hB := F.hB_lt; have hH := F.hH_lt
  have ht6 := eval_t6 F he hcx
  have hcx64 : evalInt env M₀ t56 = some (64 * (cid.x : ℤ)) := evalInt_cvt_u32_64 (sd := false) ht6 hb5.1 (by omega)
  have hcol64 := eval_rd_col_64 M₀ he ht
  have ht10 := eval_t10 M₀ he ht
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy]
  have hcz_v : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcz]
  have hcy64 : evalInt env M₀ t53 = some (cid.y : ℤ) := evalInt_cvt_u32_64 (sd := false) hcy_v (Nat.cast_nonneg _) (by omega)
  have hcz64 : evalInt env M₀ t278 = some (cid.z : ℤ) := evalInt_cvt_u32_64 (sd := false) hcz_v (Nat.cast_nonneg _) (by omega)
  have hmul64 : evalInt env M₀ t282 = some (64 * (cid.x : ℤ)) := by
    unfold t282
    rw [evalInt_mulLo64 (bas := .s) hcx_v (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring, Int.emod_eq_of_lt hb5.1 (by omega)]
  have hr0_ev : evalInt env M₀ t283 = some (64 * (cid.x : ℤ) + (t / 8 : ℕ)) := by
    unfold t283
    rw [evalInt_add64 (bas := .s) hmul64 ht10, Int.emod_eq_of_lt (by omega) (by omega)]
  have hr1_ev : evalInt env M₀ t299 = some (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) := by
    unfold t299
    have ha32 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 32) hmul64
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at ha32
    rw [evalInt_add64 (bas := .s) ha32 ht10,
        show 32 + 64 * (cid.x : ℤ) + ↑(t / 8) = 64 * (cid.x : ℤ) + 32 + ↑(t / 8) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  obtain ⟨h4_z, h4_nz⟩ := eval_t4_flags F he hcy
  have hp32 : evalInt env M₀ t296 = some (((t / 8 : ℕ) : ℤ) + 32) := by
    unfold t296
    rw [evalInt_add64 (bas := .s) ht10 (evalInt_const env M₀ 32), Int.emod_eq_of_lt (by omega) (by omega)]
  rcases hvidx with rfl | rfl
  · simp only [↓reduceIte] at hbatch ⊢
    have hp112 := evalInt_env_param he M₀ F.hload_112
    have hp128 := evalInt_env_param he M₀ F.hload_128
    have hp136 := evalInt_env_param he M₀ F.hload_136
    have hp144 := evalInt_env_param he M₀ F.hload_144
    have hsel : evalInt env M₀ (.app3 .selp t50 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 136 .w64)) t52)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 128 .w64)) t53)) = some (batchBase % 2 ^ 64) := by
      rcases hbatch with ⟨hcu, rfl⟩ | ⟨cu_b, hcu, _, _, hint0, rfl⟩
      · rw [evalInt, evalVal_selp_false (evalVal_of_evalInt (h4_z hcu).2.1), ← evalInt, evalInt_mulLo64 (bas := .s) hp128 hcy64, mul_comm]
      · obtain ⟨cu_b', _, hint0', _, _, _, _, _, _, _, _, _, hne1, hcu64, _⟩ := h4_nz hcu
        rw [hint0] at hint0'; injection hint0' with hceq; subst hceq
        rw [evalInt, evalVal_selp_true (evalVal_of_evalInt hne1), ← evalInt, evalInt_mulLo64 (bas := .s) hp136 hcu64, mul_comm]
    have hmid : evalInt env M₀ t302 =
        some ((paramInt L 136 .w64 * (64 * (cid.x : ℤ)) + ((t % 8) * 8 : ℕ) + batchBase + paramInt L 144 .w64 * (cid.z : ℤ)) % 2 ^ 64) := by
      unfold t302
      have hm1 := evalInt_mulLo64 (bas := .s) hp136 hcx64
      have ha1 := evalInt_add64 (bas := .s) hm1 hcol64
      have ha2 := evalInt_add64 (bas := .s) ha1 hsel
      have hm2 := evalInt_mulLo64 (bas := .s) hp144 hcz64
      rw [evalInt_add64 (bas := .s) ha2 hm2]; congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod]
    let base0 := paramInt L 112 .w64 + (batchBase + (64 * (cid.x : ℤ) + (t / 8 : ℕ)) * paramInt L 136 .w64 + (cid.z : ℤ) * paramInt L 144 .w64 + ((t % 8) * 8 : ℕ)) * 2
    let base1 := paramInt L 112 .w64 + (batchBase + (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) * paramInt L 136 .w64 + (cid.z : ℤ) * paramInt L 144 .w64 + ((t % 8) * 8 : ℕ)) * 2
    have ha0 : evalInt env M₀ t304 = some (base0 % 2 ^ 64) := by
      unfold t304
      have hel : evalInt env M₀ t303 = some (((paramInt L 136 .w64 * (64 * (cid.x : ℤ)) + ((t % 8) * 8 : ℕ) + batchBase + paramInt L 144 .w64 * (cid.z : ℤ)) + paramInt L 136 .w64 * (t / 8 : ℕ)) % 2 ^ 64) := by
        unfold t303
        have hm9 := evalInt_mulLo64 (bas := .s) hp136 ht10
        rw [evalInt_add64 (bas := .s) hmid hm9]; congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod]
      have hdbl := evalInt_add64 (bas := .s) hel hel
      rw [evalInt_add64 (bas := .s) hp112 hdbl]; congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod, base0]; congr 1; ring
    have hb0 : evalInt env M₀ t307 = some (base1 % 2 ^ 64) := by
      unfold t307
      have hel : evalInt env M₀ t306 = some (((paramInt L 136 .w64 * (64 * (cid.x : ℤ)) + ((t % 8) * 8 : ℕ) + batchBase + paramInt L 144 .w64 * (cid.z : ℤ)) + ((t / 8 : ℕ) + 32) * paramInt L 136 .w64) % 2 ^ 64) := by
        unfold t306
        have hm9 := evalInt_mulLo64 (bas := .s) hp32 hp136
        rw [evalInt_add64 (bas := .s) hmid hm9]; congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod]
      have hdbl := evalInt_add64 (bas := .s) hel hel
      rw [evalInt_add64 (bas := .s) hp112 hdbl]; congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod, base1]; congr 1; ring
    have ha1 : evalInt env M₀ t305 = some ((base0 + 128) % 2 ^ 64) := by
      unfold t305; rw [evalInt_add64 (bas := .b) ha0 (evalInt_const env M₀ 128), Int.emod_add_emod]
    have hb1 : evalInt env M₀ t308 = some ((base1 + 128) % 2 ^ 64) := by
      unfold t308; rw [evalInt_add64 (bas := .b) hb0 (evalInt_const env M₀ 128), Int.emod_add_emod]
    exact ⟨hr0_ev, hr1_ev, ha0, ha1, hb0, hb1⟩
  · simp only [show ¬ (1 = 0) by decide, ↓reduceIte] at hbatch ⊢
    have hp472 := evalInt_env_param he M₀ F.hload_472
    have hp528 := evalInt_env_param he M₀ F.hload_528
    have hp536 := evalInt_env_param he M₀ F.hload_536
    have hp544 := evalInt_env_param he M₀ F.hload_544
    have hsel : evalInt env M₀ (.app3 .selp t50 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 536 .w64)) t52)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 528 .w64)) t53)) = some (batchBase % 2 ^ 64) := by
      rcases hbatch with ⟨hcu, rfl⟩ | ⟨cu_b, hcu, _, _, hint0, rfl⟩
      · rw [evalInt, evalVal_selp_false (evalVal_of_evalInt (h4_z hcu).2.1), ← evalInt, evalInt_mulLo64 (bas := .s) hp528 hcy64, mul_comm]
      · obtain ⟨cu_b', _, hint0', _, _, _, _, _, _, _, _, _, hne1, hcu64, _⟩ := h4_nz hcu
        rw [hint0] at hint0'; injection hint0' with hceq; subst hceq
        rw [evalInt, evalVal_selp_true (evalVal_of_evalInt hne1), ← evalInt, evalInt_mulLo64 (bas := .s) hp536 hcu64, mul_comm]
    have hmid : evalInt env M₀ t279 =
        some ((paramInt L 536 .w64 * (64 * (cid.x : ℤ)) + ((t % 8) * 8 : ℕ) + batchBase + paramInt L 544 .w64 * (cid.z : ℤ)) % 2 ^ 64) := by
      unfold t279
      have hm1 := evalInt_mulLo64 (bas := .s) hp536 hcx64
      have ha1 := evalInt_add64 (bas := .s) hm1 hcol64
      have ha2 := evalInt_add64 (bas := .s) ha1 hsel
      have hm2 := evalInt_mulLo64 (bas := .s) hp544 hcz64
      rw [evalInt_add64 (bas := .s) ha2 hm2]; congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod]
    let base0 := paramInt L 472 .w64 + (batchBase + (64 * (cid.x : ℤ) + (t / 8 : ℕ)) * paramInt L 536 .w64 + (cid.z : ℤ) * paramInt L 544 .w64 + ((t % 8) * 8 : ℕ)) * 2
    let base1 := paramInt L 472 .w64 + (batchBase + (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) * paramInt L 536 .w64 + (cid.z : ℤ) * paramInt L 544 .w64 + ((t % 8) * 8 : ℕ)) * 2
    have ha0 : evalInt env M₀ t281 = some (base0 % 2 ^ 64) := by
      unfold t281
      have hel : evalInt env M₀ t280 = some (((paramInt L 536 .w64 * (64 * (cid.x : ℤ)) + ((t % 8) * 8 : ℕ) + batchBase + paramInt L 544 .w64 * (cid.z : ℤ)) + paramInt L 536 .w64 * (t / 8 : ℕ)) % 2 ^ 64) := by
        unfold t280
        have hm9 := evalInt_mulLo64 (bas := .s) hp536 ht10
        rw [evalInt_add64 (bas := .s) hmid hm9]; congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod]
      have hdbl := evalInt_add64 (bas := .s) hel hel
      rw [evalInt_add64 (bas := .s) hp472 hdbl]; congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod, base0]; congr 1; ring
    have hb0 : evalInt env M₀ t298 = some (base1 % 2 ^ 64) := by
      unfold t298
      have hel : evalInt env M₀ t297 = some (((paramInt L 536 .w64 * (64 * (cid.x : ℤ)) + ((t % 8) * 8 : ℕ) + batchBase + paramInt L 544 .w64 * (cid.z : ℤ)) + ((t / 8 : ℕ) + 32) * paramInt L 536 .w64) % 2 ^ 64) := by
        unfold t297
        have hm9 := evalInt_mulLo64 (bas := .s) hp32 hp536
        rw [evalInt_add64 (bas := .s) hmid hm9]; congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod]
      have hdbl := evalInt_add64 (bas := .s) hel hel
      rw [evalInt_add64 (bas := .s) hp472 hdbl]; congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod, base1]; congr 1; ring
    have ha1 : evalInt env M₀ t289 = some ((base0 + 128) % 2 ^ 64) := by
      unfold t289; rw [evalInt_add64 (bas := .b) ha0 (evalInt_const env M₀ 128), Int.emod_add_emod]
    have hb1 : evalInt env M₀ t301 = some ((base1 + 128) % 2 ^ 64) := by
      unfold t301; rw [evalInt_add64 (bas := .b) hb0 (evalInt_const env M₀ 128), Int.emod_add_emod]
    exact ⟨hr0_ev, hr1_ev, ha0, ha1, hb0, hb1⟩

set_option maxHeartbeats 8000000 in
private theorem read_bf16_lands_helper {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) (cuts : CutVal)
    (site vidx : Nat) (hvidx : vidx = 0 ∨ vidx = 1)
    (guardTerm addrTerm rowTerm colTerm : SymTerm)
    (rowOff colOff : ℤ) (hcol2 : colOff % 2 = 0) (hc0 : 0 ≤ colOff)
    (hguard : ∀ cid t (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (ht : t < 256),
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ guardTerm →
        0 ≤ 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ) ∧
        64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧
        ((t % 8) * 8 : ℕ) + colOff + 1 < (sz.D : ℤ))
    (hrow : ∀ cid t (hcx : cid.x < L.nctaid.x) (ht : t < 256),
      evalInt (cutIterEnv cuts L cid t none 0) M₀ rowTerm = some (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)))
    (hcol : ∀ cid t (ht : t < 256),
      evalInt (cutIterEnv cuts L cid t none 0) M₀ colTerm = some (((t % 8) * 8 : ℕ) + colOff))
    (haddr : ∀ cid t (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256) (batchBase : ℤ),
      ((paramInt L 224 .w64 = 0 ∧ batchBase = (cid.y : ℤ) * paramInt L (if vidx = 0 then 128 else 528) .w64) ∨
        (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
          MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
          batchBase = cu_b * paramInt L (if vidx = 0 then 136 else 536) .w64)) →
      evalInt (cutIterEnv cuts L cid t none 0) M₀ addrTerm =
        some ((paramInt L (if vidx = 0 then 112 else 472) .w64 +
          (batchBase + (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)) * paramInt L (if vidx = 0 then 136 else 536) .w64 +
            (cid.z : ℤ) * paramInt L (if vidx = 0 then 144 else 544) .w64 + (((t % 8) * 8 : ℕ) + colOff)) * 2) % 2 ^ 64)) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site, guard := guardTerm, addr := addrTerm, bytes := 4, loop := none,
         lift := .elems { view := vidx, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), rowTerm, SymTerm.var (Var.sreg (SReg.ctaidZ)), colTerm] } 2,
         cells := [] } := by
  intro cid t hgrid
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, hcy_raw, hcz_raw, ht⟩ := hgrid
  have hcy : cid.y < sz.B := F.hgy ▸ hcy_raw
  have hcz : cid.z < sz.H := F.hgz ▸ hcz_raw
  have hcy0 : (0 : ℤ) ≤ cid.y := Nat.cast_nonneg _
  have hcz0 : (0 : ℤ) ≤ cid.z := Nat.cast_nonneg _
  refine ⟨trivial, ?_⟩
  intro iter hiter hgd layout hlay
  obtain rfl : iter = 0 := hiter
  obtain ⟨hrow0, hrow_lt, hcol_lt⟩ := hguard cid t hcx hcy ht hgd
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy]
  have hcz_v : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcz]
  have hidx_ev := indicesAt_4_eq (v := vidx) hcy_v (hrow cid t hcx ht) hcz_v (hcol cid t ht)
  obtain ⟨view, hv, f_layout, hfl, hinSh, hval_e, heval_e⟩ := eval_input_bf16_views (s := s) (i := i) F hlay vidx hvidx
  have hp_align : paramInt L (if vidx = 0 then 112 else 472) .w64 % 16 = 0 := by rcases hvidx with rfl | rfl; exact F.hp_o.2.2; exact F.hp_do.2.2
  have hsb_align : paramInt L (if vidx = 0 then 128 else 528) .w64 % 8 = 0 := by rcases hvidx with rfl | rfl; exact F.hs_o_b.2.2; exact F.hs_do_b.2.2
  have hsr_align : paramInt L (if vidx = 0 then 136 else 536) .w64 % 8 = 0 := by rcases hvidx with rfl | rfl; exact F.hs_o_r.2.2; exact F.hs_do_r.2.2
  have hsh_align : paramInt L (if vidx = 0 then 144 else 544) .w64 % 8 = 0 := by rcases hvidx with rfl | rfl; exact F.hs_o_h.2.2; exact F.hs_do_h.2.2
  refine ⟨view, hv, f_layout, hfl, _, hidx_ev, ?_⟩
  by_cases hcu : paramInt L 224 .w64 = 0
  · refine ⟨_, haddr cid t hcx hcy hcz ht ((cid.y : ℤ) * paramInt L (if vidx = 0 then 128 else 528) .w64) (Or.inl ⟨hcu, rfl⟩), by decide, ?_⟩
    intro j hj
    simp only [bumpLast]
    have hinj : view.shape.InShape [(cid.y : ℤ), 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ), (cid.z : ℤ), (((t % 8) * 8 : ℕ) + colOff) + j] := by
      rw [hinSh]
      exact ⟨⟨hcy0, by exact_mod_cast hcy⟩, ⟨hrow0, by simpa [Int.toNat_natCast] using hrow_lt⟩, ⟨hcz0, by exact_mod_cast hcz⟩, ⟨by omega, by omega⟩⟩
    refine ⟨Or.inr hinj, ?_⟩
    intro e he
    have hev := (heval_e e (cid.y : ℤ) (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)) (cid.z : ℤ) ((((t % 8) * 8 : ℕ) + colOff) + j) he).1 hcu
    let p := paramInt L (if vidx = 0 then 112 else 472) .w64 +
      ((cid.y : ℤ) * paramInt L (if vidx = 0 then 128 else 528) .w64 +
       (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)) * paramInt L (if vidx = 0 then 136 else 536) .w64 +
       (cid.z : ℤ) * paramInt L (if vidx = 0 then 144 else 544) .w64 + ((((t % 8) * 8 : ℕ) + colOff) + j)) * 2
    refine ⟨p, .float .bf16, .w16, hev, rfl, rfl, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, hval_e e⟩⟩
    · simp only [Width.bytes, Nat.cast_ofNat, p]; congr 1; ring
    · simp only [Width.bytes, Nat.cast_ofNat, p]
      have hrew : (paramInt L (if vidx = 0 then 112 else 472) .w64 +
          ((cid.y : ℤ) * paramInt L (if vidx = 0 then 128 else 528) .w64 +
           (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)) * paramInt L (if vidx = 0 then 136 else 536) .w64 +
           (cid.z : ℤ) * paramInt L (if vidx = 0 then 144 else 544) .w64 + ((((t % 8) * 8 : ℕ) + colOff) + j)) * 2) - (j : ℤ) * 2 =
          (paramInt L (if vidx = 0 then 112 else 472) .w64 +
          ((cid.y : ℤ) * paramInt L (if vidx = 0 then 128 else 528) .w64 +
           (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)) * paramInt L (if vidx = 0 then 136 else 536) .w64 +
           (cid.z : ℤ) * paramInt L (if vidx = 0 then 144 else 544) .w64 + (((t % 8 : ℕ) : ℤ) * 8 + colOff + j)) * 2) - (j : ℤ) * 2 := by
        push_cast; ring
      rw [hrew]; exact dq_addr_mod4 hp_align hsb_align hsr_align hsh_align hcol2
  · obtain ⟨_, _, _, _, _, _, hall_b⟩ := F.h_cu_nz hcu
    obtain ⟨cu_b, cu_b1, hint0, _, _, _, hc0_b, _, hc1_31, _, _, _⟩ := hall_b ⟨cid.y, hcy⟩
    simp only [Fin.val_mk] at hint0
    have hcu_31 : cu_b < 2 ^ 31 := by omega
    refine ⟨_, haddr cid t hcx hcy hcz ht (cu_b * paramInt L (if vidx = 0 then 136 else 536) .w64) (Or.inr ⟨cu_b, hcu, hc0_b, hcu_31, hint0, rfl⟩), by decide, ?_⟩
    intro j hj
    simp only [bumpLast]
    have hinj : view.shape.InShape [(cid.y : ℤ), 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ), (cid.z : ℤ), (((t % 8) * 8 : ℕ) + colOff) + j] := by
      rw [hinSh]
      exact ⟨⟨hcy0, by exact_mod_cast hcy⟩, ⟨hrow0, by simpa [Int.toNat_natCast] using hrow_lt⟩, ⟨hcz0, by exact_mod_cast hcz⟩, ⟨by omega, by omega⟩⟩
    refine ⟨Or.inr hinj, ?_⟩
    intro e he
    have hev := (heval_e e (cid.y : ℤ) (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)) (cid.z : ℤ) ((((t % 8) * 8 : ℕ) + colOff) + j) he).2 cu_b hcu hc0_b hcu_31 hint0
    let p := paramInt L (if vidx = 0 then 112 else 472) .w64 +
      (cu_b * paramInt L (if vidx = 0 then 136 else 536) .w64 +
       (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)) * paramInt L (if vidx = 0 then 136 else 536) .w64 +
       (cid.z : ℤ) * paramInt L (if vidx = 0 then 144 else 544) .w64 + ((((t % 8) * 8 : ℕ) + colOff) + j)) * 2
    refine ⟨p, .float .bf16, .w16, hev, rfl, rfl, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, hval_e e⟩⟩
    · simp only [Width.bytes, Nat.cast_ofNat, p]; congr 1; ring
    · simp only [Width.bytes, Nat.cast_ofNat, p]
      have hrew : (paramInt L (if vidx = 0 then 112 else 472) .w64 +
          (cu_b * paramInt L (if vidx = 0 then 136 else 536) .w64 +
           (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)) * paramInt L (if vidx = 0 then 136 else 536) .w64 +
           (cid.z : ℤ) * paramInt L (if vidx = 0 then 144 else 544) .w64 + ((((t % 8) * 8 : ℕ) + colOff) + j)) * 2) - (j : ℤ) * 2 =
          (paramInt L (if vidx = 0 then 112 else 472) .w64 +
          (cu_b * paramInt L (if vidx = 0 then 136 else 536) .w64 +
           (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)) * paramInt L (if vidx = 0 then 136 else 536) .w64 +
           (cid.z : ℤ) * paramInt L (if vidx = 0 then 144 else 544) .w64 + (((t % 8 : ℕ) : ℤ) * 8 + colOff + j)) * 2) - (j : ℤ) * 2 := by
        push_cast; ring
      rw [hrew]; exact dq_addr_mod4 hp_align hsr_align hsr_align hsh_align hcol2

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
  have hD_mod := F.hD_bounds.2.2
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have hrow0 : ∀ cid t (hcx : cid.x < L.nctaid.x) (ht : t < 256),
      evalInt (cutIterEnv cuts L cid t none 0) M₀ t283 = some (64 * (cid.x : ℤ) + 0 + (t / 8 : ℕ)) := by
    intro cid t hcx ht
    have hb5 := ctaidX_mul64_lt31 F hcx
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have ht10 := eval_t10 M₀ he ht
    have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
    have hmul64 : evalInt env M₀ t282 = some (64 * (cid.x : ℤ)) := by
      unfold t282
      rw [evalInt_mulLo64 (bas := .s) hcx_v (evalInt_const env M₀ 64), show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring, Int.emod_eq_of_lt hb5.1 (by omega)]
    unfold t283
    rw [evalInt_add64 (bas := .s) hmul64 ht10, add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
  have hrow32 : ∀ cid t (hcx : cid.x < L.nctaid.x) (ht : t < 256),
      evalInt (cutIterEnv cuts L cid t none 0) M₀ t299 = some (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) := by
    intro cid t hcx ht
    have hb5 := ctaidX_mul64_lt31 F hcx
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have ht10 := eval_t10 M₀ he ht
    have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
    have hmul64 : evalInt env M₀ t282 = some (64 * (cid.x : ℤ)) := by
      unfold t282
      rw [evalInt_mulLo64 (bas := .s) hcx_v (evalInt_const env M₀ 64), show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring, Int.emod_eq_of_lt hb5.1 (by omega)]
    unfold t299
    have ha32 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 32) hmul64
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at ha32
    rw [evalInt_add64 (bas := .s) ha32 ht10, show 32 + 64 * (cid.x : ℤ) + ↑(t / 8) = 64 * (cid.x : ℤ) + 32 + ↑(t / 8) by ring, Int.emod_eq_of_lt (by omega) (by omega)]
  have hc0 : ∀ cid t (ht : t < 256), evalInt (cutIterEnv cuts L cid t none 0) M₀ t277 = some (((t % 8) * 8 : ℕ) + 0) :=
    fun cid t ht => by simpa using eval_rd_col_64 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht
  have hc2 : ∀ cid t (ht : t < 256), evalInt (cutIterEnv cuts L cid t none 0) M₀ t284 = some (((t % 8) * 8 : ℕ) + 2) :=
    fun cid t ht => by simpa [Nat.cast_add] using eval_rd_idx_c2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht
  have hc4 : ∀ cid t (ht : t < 256), evalInt (cutIterEnv cuts L cid t none 0) M₀ t285 = some (((t % 8) * 8 : ℕ) + 4) :=
    fun cid t ht => by simpa [Nat.cast_add] using eval_rd_idx_c4 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht
  have hc6 : ∀ cid t (ht : t < 256), evalInt (cutIterEnv cuts L cid t none 0) M₀ t286 = some (((t % 8) * 8 : ℕ) + 6) :=
    fun cid t ht => by simpa [Nat.cast_add] using eval_rd_idx_c6 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht
  have hc64 : ∀ cid t (ht : t < 256), evalInt (cutIterEnv cuts L cid t none 0) M₀ t290 = some (((t % 8) * 8 : ℕ) + 64) :=
    fun cid t ht => by simpa [Nat.cast_add] using eval_rd_idx_c64 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht
  have hc66 : ∀ cid t (ht : t < 256), evalInt (cutIterEnv cuts L cid t none 0) M₀ t291 = some (((t % 8) * 8 : ℕ) + 66) :=
    fun cid t ht => by simpa [Nat.cast_add] using eval_rd_idx_c66 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht
  have hc68 : ∀ cid t (ht : t < 256), evalInt (cutIterEnv cuts L cid t none 0) M₀ t292 = some (((t % 8) * 8 : ℕ) + 68) :=
    fun cid t ht => by simpa [Nat.cast_add] using eval_rd_idx_c68 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht
  have hc70 : ∀ cid t (ht : t < 256), evalInt (cutIterEnv cuts L cid t none 0) M₀ t293 = some (((t % 8) * 8 : ℕ) + 70) :=
    fun cid t ht => by simpa [Nat.cast_add] using eval_rd_idx_c70 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht
  rcases hr with rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact trivial
  · exact trivial
  · refine read_bf16_lands_helper F cuts 138 1 (Or.inr rfl) t276 t281 t283 t277 0 0 (by decide) (by decide) ?_ hrow0 hc0 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [ha]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 138 1 (Or.inr rfl) t276 _ t283 t284 0 2 (by decide) (by decide) ?_ hrow0 hc2 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 4), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 138 1 (Or.inr rfl) t276 _ t283 t285 0 4 (by decide) (by decide) ?_ hrow0 hc4 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 8), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 138 1 (Or.inr rfl) t276 _ t283 t286 0 6 (by decide) (by decide) ?_ hrow0 hc6 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 12), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 145 1 (Or.inr rfl) t288 t289 t283 t290 0 64 (by decide) (by decide) ?_ hrow0 hc64 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [ha]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 145 1 (Or.inr rfl) t288 _ t283 t291 0 66 (by decide) (by decide) ?_ hrow0 hc66 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 4), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 145 1 (Or.inr rfl) t288 _ t283 t292 0 68 (by decide) (by decide) ?_ hrow0 hc68 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 8), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 145 1 (Or.inr rfl) t288 _ t283 t293 0 70 (by decide) (by decide) ?_ hrow0 hc70 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 12), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 166 1 (Or.inr rfl) t295 t298 t299 t277 32 0 (by decide) (by decide) ?_ hrow32 hc0 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [ha]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 166 1 (Or.inr rfl) t295 _ t299 t284 32 2 (by decide) (by decide) ?_ hrow32 hc2 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 4), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 166 1 (Or.inr rfl) t295 _ t299 t285 32 4 (by decide) (by decide) ?_ hrow32 hc4 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 8), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 166 1 (Or.inr rfl) t295 _ t299 t286 32 6 (by decide) (by decide) ?_ hrow32 hc6 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.2.1; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 12), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 173 1 (Or.inr rfl) t300 t301 t299 t290 32 64 (by decide) (by decide) ?_ hrow32 hc64 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.2.2; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [ha]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 173 1 (Or.inr rfl) t300 _ t299 t291 32 66 (by decide) (by decide) ?_ hrow32 hc66 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.2.2; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 4), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 173 1 (Or.inr rfl) t300 _ t299 t292 32 68 (by decide) (by decide) ?_ hrow32 hc68 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.2.2; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 8), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 173 1 (Or.inr rfl) t300 _ t299 t293 32 70 (by decide) (by decide) ?_ hrow32 hc70 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 1 (Or.inr rfl) hbb).2.2.2.2.2; simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 12), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 195 0 (Or.inl rfl) t276 t304 t283 t277 0 0 (by decide) (by decide) ?_ hrow0 hc0 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.2.1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [ha]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 195 0 (Or.inl rfl) t276 _ t283 t284 0 2 (by decide) (by decide) ?_ hrow0 hc2 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.2.1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 4), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 195 0 (Or.inl rfl) t276 _ t283 t285 0 4 (by decide) (by decide) ?_ hrow0 hc4 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.2.1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 8), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 195 0 (Or.inl rfl) t276 _ t283 t286 0 6 (by decide) (by decide) ?_ hrow0 hc6 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.2.1.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 12), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 202 0 (Or.inl rfl) t288 t305 t283 t290 0 64 (by decide) (by decide) ?_ hrow0 hc64 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.2.2.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [ha]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 202 0 (Or.inl rfl) t288 _ t283 t291 0 66 (by decide) (by decide) ?_ hrow0 hc66 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.2.2.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 4), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 202 0 (Or.inl rfl) t288 _ t283 t292 0 68 (by decide) (by decide) ?_ hrow0 hc68 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.2.2.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 8), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 202 0 (Or.inl rfl) t288 _ t283 t293 0 70 (by decide) (by decide) ?_ hrow0 hc70 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.2.2.mp hg; exact ⟨by positivity, by simpa using hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 12), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 221 0 (Or.inl rfl) t295 t307 t299 t277 32 0 (by decide) (by decide) ?_ hrow32 hc0 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [ha]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 221 0 (Or.inl rfl) t295 _ t299 t284 32 2 (by decide) (by decide) ?_ hrow32 hc2 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 4), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 221 0 (Or.inl rfl) t295 _ t299 t285 32 4 (by decide) (by decide) ?_ hrow32 hc4 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 8), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 221 0 (Or.inl rfl) t295 _ t299 t286 32 6 (by decide) (by decide) ?_ hrow32 hc6 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.2.1; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 12), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 228 0 (Or.inl rfl) t300 t308 t299 t290 32 64 (by decide) (by decide) ?_ hrow32 hc64 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.2.2; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [ha]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 228 0 (Or.inl rfl) t300 _ t299 t291 32 66 (by decide) (by decide) ?_ hrow32 hc66 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.2.2; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 4), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 228 0 (Or.inl rfl) t300 _ t299 t292 32 68 (by decide) (by decide) ?_ hrow32 hc68 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.2.2; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 8), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  · refine read_bf16_lands_helper F cuts 228 0 (Or.inl rfl) t300 _ t299 t293 32 70 (by decide) (by decide) ?_ hrow32 hc70 ?_
    · intro cid t hcx hcy ht hg; obtain ⟨hr, hc⟩ := (holdsIn_read_guards F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy ht).2.2.2.1.mp hg; exact ⟨by positivity, hr, by omega⟩
    · intro cid t hcx hcy hcz ht bb hbb; have ha := (eval_read_bf16_addrs F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht 0 (Or.inl rfl) hbb).2.2.2.2.2; simp only [eq_self_iff_true, ↓reduceIte] at ha ⊢; rw [evalInt_add64 (bas := .b) ha (evalInt_const _ M₀ 12), Int.emod_add_emod]; apply congrArg some; apply congrArg (· % 2 ^ 64); ring

/-! ## 8. Conditional `writes_land_under_safe3162`, `one_writer_under_safe3162`, `output_places_under_safe3162`, `elements_written_under_safe3162`, & `all_structural_under_safe3162` -/

private theorem eval_dp_flags {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcy : cid.y < sz.B) :
    evalInt env M₀ t16 = some (if paramInt L 224 .w64 = 0 then 1 else 0) ∧
    evalInt env M₀ t19 = some 0 := by
  obtain ⟨_, ht3⟩ := eval_t0_t3 F he
  have hp464 := evalInt_env_param he M₀ F.hload_464
  have hunp0 : evalInt env M₀ t16 = some (if paramInt L 224 .w64 = 0 then 1 else 0) := by
    unfold t16
    rw [evalInt_setp_s64 hp464 (evalInt_const env M₀ 0), F.h_unpad]
    by_cases hcu : paramInt L 224 .w64 = 0 <;> simp only [hcu, ↓reduceIte] <;> decide
  have hunp1 : evalInt env M₀ t18 = some (if paramInt L 224 .w64 = 0 then 0 else 1) := by
    unfold t18; rw [evalInt_pnot hunp0]; split_ifs <;> rfl
  obtain ⟨h4_z, h4_nz⟩ := eval_t4_flags F he hcy
  refine ⟨hunp0, ?_⟩
  unfold t19
  by_cases hcu : paramInt L 224 .w64 = 0
  · simp only [hcu, ↓reduceIte] at ht3 hunp1
    have ha1 := evalInt_pbin_and hunp1 (h4_z hcu).1
    rw [evalInt_pbin_and ha1 ht3]; simp
  · simp only [hcu, ↓reduceIte] at ht3 hunp1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, heq_ff, _, _, _⟩ := h4_nz hcu
    have ha1 := evalInt_pbin_and hunp1 heq_ff
    rw [evalInt_pbin_and ha1 ht3]; simp

private theorem eval_dpsum_elem_indices {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256) :
    let bTerm0 := SymTerm.app3 .selp t16 t17 (.app3 .selp t19 (.app2 (.ibin .add ⟨.u, .w64⟩) t17 (.app2 (.ibin .div ⟨.u, .w64⟩) t21 (.const 128))) (.var (.sreg .ctaidY)))
    let bTerm1 := SymTerm.app3 .selp t16 t17 (.app3 .selp t19 (.app2 (.ibin .add ⟨.u, .w64⟩) t17 (.app2 (.ibin .div ⟨.u, .w64⟩) t47 (.const 128))) (.var (.sreg .ctaidY)))
    let iTerm0 := SymTerm.app3 .selp t16 t21 (.app3 .selp t19 (.app2 (.ibin .rem ⟨.u, .w64⟩) t21 (.const 128)) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t23 t20) t24) t10))
    let iTerm1 := SymTerm.app3 .selp t16 t47 (.app3 .selp t19 (.app2 (.ibin .rem ⟨.u, .w64⟩) t47 (.const 128)) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 32) t23) t20) t24) t10))
    evalInt env M₀ bTerm0 = some (cid.y : ℤ) ∧
    evalInt env M₀ bTerm1 = some (cid.y : ℤ) ∧
    evalInt env M₀ t22 = some (cid.z : ℤ) ∧
    evalInt env M₀ iTerm0 = some (64 * (cid.x : ℤ) + (t / 8 : ℕ)) ∧
    evalInt env M₀ iTerm1 = some (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) := by
  dsimp only
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hB := F.hB_lt; have hH := F.hH_lt
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy]
  have hcz_v : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcz]
  have hcy64 : evalInt env M₀ t17 = some (cid.y : ℤ) := evalInt_cvt_s32_64_nonneg (sd := false) hcy_v (Nat.cast_nonneg _) (by omega)
  have hcz64 : evalInt env M₀ t22 = some (cid.z : ℤ) := evalInt_cvt_s32_64_nonneg (sd := false) hcz_v (Nat.cast_nonneg _) (by omega)
  have ht10 := eval_t10 M₀ he ht
  have hcx_u64 := evalInt_cvt_s32_64_nonneg (sd := false) hcx_v (Nat.cast_nonneg _) (by omega)
  have hmul64 : evalInt env M₀ t20 = some (64 * (cid.x : ℤ)) := by
    unfold t20
    rw [evalInt_mulLo64 (bas := .s) hcx_u64 (evalInt_const env M₀ 64), show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring, Int.emod_eq_of_lt hb5.1 (by omega)]
  have hrow0 : evalInt env M₀ t21 = some (64 * (cid.x : ℤ) + (t / 8 : ℕ)) := by
    unfold t21
    rw [evalInt_add64 (bas := .s) hmul64 ht10, Int.emod_eq_of_lt (by omega) (by omega)]
  have hrow1 : evalInt env M₀ t47 = some (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) := by
    unfold t47
    have ha32 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 32) hmul64
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at ha32
    rw [evalInt_add64 (bas := .s) ha32 ht10, show 32 + 64 * (cid.x : ℤ) + ↑(t / 8) = 64 * (cid.x : ℤ) + 32 + ↑(t / 8) by ring, Int.emod_eq_of_lt (by omega) (by omega)]
  have hm128 : evalInt env M₀ t23 = some (((cid.y : ℤ) * (-128)) % 2 ^ 64) := by
    unfold t23; exact evalInt_mulLo64 (bas := .s) hcy_v (evalInt_const env M₀ (-128))
  have hp128 : evalInt env M₀ t24 = some (((cid.y : ℤ) * 128) % 2 ^ 64) := by
    unfold t24; exact evalInt_mulLo64 (bas := .s) hcy64 (evalInt_const env M₀ 128)
  have hrow0_alt : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t23 t20) t24) t10) =
      some (64 * (cid.x : ℤ) + (t / 8 : ℕ)) := by
    have ha1 := evalInt_add64 (bas := .s) hm128 hmul64
    have ha2 := evalInt_add64 (bas := .s) ha1 hp128
    rw [evalInt_add64 (bas := .s) ha2 ht10]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    rw [show (cid.y : ℤ) * -128 + 64 * (cid.x : ℤ) + (cid.y : ℤ) * 128 + ↑(t / 8) = 64 * (cid.x : ℤ) + ↑(t / 8) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have hrow1_alt : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 32) t23) t20) t24) t10) =
      some (64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) := by
    have ha0 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 32) hm128
    have ha1 := evalInt_add64 (bas := .s) ha0 hmul64
    have ha2 := evalInt_add64 (bas := .s) ha1 hp128
    rw [evalInt_add64 (bas := .s) ha2 ht10]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    rw [show 32 + (cid.y : ℤ) * -128 + 64 * (cid.x : ℤ) + (cid.y : ℤ) * 128 + ↑(t / 8) = 64 * (cid.x : ℤ) + 32 + ↑(t / 8) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  obtain ⟨hunp0, hand3⟩ := eval_dp_flags F he hcy
  have sel_collapse : ∀ (x mid y : SymTerm) (v : ℤ), evalInt env M₀ x = some v → evalInt env M₀ y = some v →
      evalInt env M₀ (.app3 .selp t16 x (.app3 .selp t19 mid y)) = some v := by
    intro x mid y v hx hy
    by_cases hcu : paramInt L 224 .w64 = 0
    · simp only [hcu, ↓reduceIte] at hunp0
      rw [evalInt, evalVal_selp_true (evalVal_of_evalInt hunp0), ← evalInt, hx]
    · simp only [hcu, ↓reduceIte] at hunp0
      rw [evalInt, evalVal_selp_false (evalVal_of_evalInt hunp0),
          evalVal_selp_false (evalVal_of_evalInt hand3), ← evalInt, hy]
  exact ⟨sel_collapse _ _ _ _ hcy64 hcy_v, sel_collapse _ _ _ _ hcy64 hcy_v, hcz64,
    sel_collapse _ _ _ _ hrow0 hrow0_alt, sel_collapse _ _ _ _ hrow1 hrow1_alt⟩

set_option maxHeartbeats 8000000 in
private theorem eval_dp_addr_safe {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (hNoOv : NoDpsumInt32Overflow L sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    (htile : 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ))
    {dpBase : ℤ}
    (hdp : (paramInt L 224 .w64 = 0 ∧ dpBase = ((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dpBase = (cid.z : ℤ) * (paramInt L 212 .w32 + 128 * (sz.B : ℤ)) + 128 * (cid.y : ℤ) + cu_b)) :
    evalInt env M₀ t15 = some ((paramInt L 624 .w64 + (dpBase + 64 * (cid.x : ℤ) + (t / 8 : ℕ)) * 4) % 2 ^ 64) ∧
    evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t15 (.const 128)) =
      some ((paramInt L 624 .w64 + (dpBase + 64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) * 4) % 2 ^ 64) := by
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hB := F.hB_lt; have hH := F.hH_lt; have hlqr := F.hlqrnd
  have hcx0 : (0 : ℤ) ≤ cid.x := Nat.cast_nonneg _
  have hcy0 : (0 : ℤ) ≤ cid.y := Nat.cast_nonneg _
  have hcz0 : (0 : ℤ) ≤ cid.z := Nat.cast_nonneg _
  have hp624 := evalInt_env_param he M₀ F.hload_624
  have hp464 := evalInt_env_param he M₀ F.hload_464
  have hp96  : evalInt env M₀ (.var (.param 96 .w32)) = some (sz.H : ℤ) := by rw [← F.h_h]; exact evalInt_env_param he M₀ F.hload_96
  have hp176 : evalInt env M₀ (.var (.param 176 .w32)) = some (sz.B : ℤ) := by rw [← F.h_b]; exact evalInt_env_param he M₀ F.hload_176
  have hp196 := evalInt_env_param he M₀ F.hload_196
  have hp212 := evalInt_env_param he M₀ F.hload_212
  have hp212_0 : 0 ≤ paramInt L 212 .w32 := F.hp_212_fit.1
  have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy]
  have hcz_v : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcz]
  have ht10 := eval_t10 M₀ he ht
  have ht6 := eval_t6 F he hcx
  have ht11 : evalInt env M₀ t11 = some (sz.H : ℤ) := evalInt_cvt_s32_64_nonneg (sd := true) hp96 (Nat.cast_nonneg _) (by omega)
  have hp96_mad : evalInt env M₀ t12 = some (sz.H : ℤ) := by
    unfold t12; rw [evalInt_cvt_u64_u32 ht11, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have hc464 := evalInt_cvt_u8_u16 hp464 (by rw [F.h_unpad]; split_ifs <;> decide) (by rw [F.h_unpad]; split_ifs <;> decide)
  have hsp464 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) (.const 0)) =
      some (if paramInt L 224 .w64 = 0 then 1 else 0) := by
    rw [evalInt_setp_s16 hc464 (evalInt_const env M₀ 0), F.h_unpad]
    by_cases hcu : paramInt L 224 .w64 = 0 <;> simp only [hcu, ↓reduceIte] <;> decide
  obtain ⟨h4_z, h4_nz⟩ := eval_t4_flags F he hcy
  have hs32_ev : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app3 .selp (.app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) (.const 0))
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app3 (.madLo ⟨.s, .w32⟩) t12 (.var (.sreg .ctaidY)) (.var (.sreg .ctaidZ))) (.var (.param 196 .w32)))
        (.app3 (.madLo ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.param 176 .w32)) (.const 7)) (.var (.param 212 .w32))) (.var (.sreg .ctaidZ))
          (.app2 (.ibin .add ⟨.s, .w32⟩) (.app3 .selp t13 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 196 .w32)) (.var (.sreg .ctaidY))) t4)
            t14)))
      t6) = some (dpBase + 64 * (cid.x : ℤ)) ∧ 0 ≤ dpBase + 64 * (cid.x : ℤ) ∧ dpBase + 64 * (cid.x : ℤ) < 2 ^ 31 := by
    rcases hdp with ⟨hcu, rfl⟩ | ⟨cu_b, hcu, hc0_b, hcu_31, hint0, rfl⟩
    · simp only [hcu, ↓reduceIte] at hsp464
      have hnov := hNoOv.1 hcu
      have htile_rnd := cta_tile_le_lqrnd F htile
      have hbh_lt : (sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) < (sz.B : ℤ) * (sz.H : ℤ) := by
        have hcy1 : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by omega
        have hcz1 : (cid.z : ℤ) + 1 ≤ (sz.H : ℤ) := by omega
        nlinarith
      have hlqr_pos : 1 ≤ paramInt L 196 .w32 := hlqr.2.1
      have hbh_31 : (sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) < 2 ^ 31 := by nlinarith
      have hprod_lt31 : ((sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) < 2 ^ 31 := by
        have hbh1 : (sz.H : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) + 1 ≤ (sz.B : ℤ) * (sz.H : ℤ) := hbh_lt
        nlinarith
      have hmad := evalInt_madLo32_exact (bas := .s) hp96_mad hcy_v hcz_v (by positivity) (by omega)
      have hmul := evalInt_mulLo32_exact (bas := .s) hmad hp196 (by positivity) (by omega)
      have hsel : evalInt env M₀ (.app3 .selp (.app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) (.const 0))
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app3 (.madLo ⟨.s, .w32⟩) t12 (.var (.sreg .ctaidY)) (.var (.sreg .ctaidZ))) (.var (.param 196 .w32)))
          (.app3 (.madLo ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.param 176 .w32)) (.const 7)) (.var (.param 212 .w32))) (.var (.sreg .ctaidZ))
            (.app2 (.ibin .add ⟨.s, .w32⟩) (.app3 .selp t13 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 196 .w32)) (.var (.sreg .ctaidY))) t4)
              t14))) =
          some (((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32) := by
        rw [evalInt, evalVal_selp_true (evalVal_of_evalInt hsp464), ← evalInt, hmul]; congr 1; ring
      exact ⟨evalInt_add32_exact (bas := .s) hsel ht6 (by positivity) (by linarith), by positivity, by linarith⟩
    · simp only [hcu, ↓reduceIte] at hsp464
      obtain ⟨_, _, tq_raw, h212, htq_eq, _, hall_b⟩ := F.h_cu_nz hcu
      have hp212_eq : paramInt L 212 .w32 = tq_raw := by simp [paramInt, Mem.intAt?, h212]
      have hBpos : 0 < sz.B := Nat.lt_of_le_of_lt (Nat.zero_le _) hcy
      obtain ⟨htq_lt31, htq_sb⟩ := htq_eq hBpos
      rw [← hp212_eq] at htq_lt31 htq_sb
      have hnov := hNoOv.2 hcu
      rw [htq_sb] at hnov
      obtain ⟨cu_b', cu_b1, hint0', _, _, _, _, _, _, hc1_tq, hdiff, _⟩ := hall_b ⟨cid.y, hcy⟩
      simp only [Fin.val_mk] at hint0'
      rw [hint0] at hint0'; injection hint0' with hceq; subst hceq
      rw [← hp212_eq, htq_sb] at hc1_tq
      obtain ⟨cu_b'', _, hint0'', _, _, _, _, _, _, _, _, heq_ff, _, _, ht4⟩ := h4_nz hcu
      rw [hint0] at hint0''; injection hint0'' with hceq2; subst hceq2
      have hHpos : (1 : ℤ) ≤ sz.H := by omega
      have hcy1 : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by omega
      have hcz1 : (cid.z : ℤ) + 1 ≤ (sz.H : ℤ) := by omega
      have htot_le : paramInt L 212 .w32 + 128 * (sz.B : ℤ) ≤ 2 ^ 31 := by nlinarith
      have hb_shl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.param 176 .w32)) (.const 7)) = some (128 * (sz.B : ℤ)) := by
        rw [evalInt_shl32_lit (bas := .b) 7 7 (by decide) (by decide) hp176,
            show (sz.B : ℤ) * 2 ^ 7 = 128 * (sz.B : ℤ) by ring, Int.emod_eq_of_lt (by omega) (by omega)]
      have hcy_shl : evalInt env M₀ t14 = some (128 * (cid.y : ℤ)) := by
        unfold t14
        rw [evalInt_shl32_lit (bas := .b) 7 7 (by decide) (by decide) hcy_v,
            show (cid.y : ℤ) * 2 ^ 7 = 128 * (cid.y : ℤ) by ring, Int.emod_eq_of_lt (by omega) (by omega)]
      have hstride32 := evalInt_add32_exact (bas := .s) hb_shl hp212 (by omega) (by omega)
      have hsel_cu : evalInt env M₀ (.app3 .selp t13 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 196 .w32)) (.var (.sreg .ctaidY))) t4) = some cu_b := by
        rw [evalInt, evalVal_selp_false (evalVal_of_evalInt heq_ff), ← evalInt, ht4]
      have hcu_pad := evalInt_add32_exact (bas := .s) hsel_cu hcy_shl (by omega) (by omega)
      have hsum_lt31 : (128 * (sz.B : ℤ) + paramInt L 212 .w32) * (cid.z : ℤ) + (cu_b + 128 * (cid.y : ℤ)) + 64 * (cid.x : ℤ) < 2 ^ 31 := by
        have hcu_row : cu_b + 64 * (cid.x : ℤ) < paramInt L 212 .w32 := by omega
        nlinarith
      have hmad := evalInt_madLo32_exact (bas := .s) hstride32 hcz_v hcu_pad (by nlinarith) (by omega)
      have hsel : evalInt env M₀ (.app3 .selp (.app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) (.const 0))
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app3 (.madLo ⟨.s, .w32⟩) t12 (.var (.sreg .ctaidY)) (.var (.sreg .ctaidZ))) (.var (.param 196 .w32)))
          (.app3 (.madLo ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.param 176 .w32)) (.const 7)) (.var (.param 212 .w32))) (.var (.sreg .ctaidZ))
            (.app2 (.ibin .add ⟨.s, .w32⟩) (.app3 .selp t13 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 196 .w32)) (.var (.sreg .ctaidY))) t4)
              t14))) =
          some ((cid.z : ℤ) * (paramInt L 212 .w32 + 128 * (sz.B : ℤ)) + 128 * (cid.y : ℤ) + cu_b) := by
        rw [evalInt, evalVal_selp_false (evalVal_of_evalInt hsp464), ← evalInt, hmad]; congr 1; ring
      exact ⟨evalInt_add32_exact (bas := .s) hsel ht6 (by nlinarith) (by linarith), by nlinarith, by linarith⟩
  have hcvt := evalInt_cvt_s32_64_nonneg (sd := true) hs32_ev.1 hs32_ev.2.1 hs32_ev.2.2
  have ha64 := evalInt_add64 (bas := .s) ht10 hcvt
  have hsh := evalInt_shl64_lit (bas := .b) 2 2 (by decide) (by decide) ha64
  have hdp_a : evalInt env M₀ t15 = some ((paramInt L 624 .w64 + (dpBase + 64 * (cid.x : ℤ) + (t / 8 : ℕ)) * 4) % 2 ^ 64) := by
    unfold t15
    rw [evalInt_add64 (bas := .s) hp624 hsh]
    congr 1; simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left]; congr 1; ring
  have hdp_a128 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t15 (.const 128)) =
      some ((paramInt L 624 .w64 + (dpBase + 64 * (cid.x : ℤ) + 32 + (t / 8 : ℕ)) * 4) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) hdp_a (evalInt_const env M₀ 128), Int.emod_add_emod]
    congr 1; congr 1; ring
  exact ⟨hdp_a, hdp_a128⟩

set_option maxHeartbeats 8000000 in
private theorem write_dpsum_lands_helper {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) (hSafe : SafeFromIssue3162 L M₀ sz) (cuts : CutVal)
    (w : WriteEventSummary) (half site : Nat)
    (addrTerm bTerm iTerm : SymTerm) (wtCta : List (Var × SymTerm)) (wtTh : SymTerm) (wtDom : List SymTerm)
    (hspec :
      (half = 0 ∧ addrTerm = t15 ∧
        bTerm = SymTerm.app3 .selp t16 t17 (.app3 .selp t19 (.app2 (.ibin .add ⟨.u, .w64⟩) t17 (.app2 (.ibin .div ⟨.u, .w64⟩) t21 (.const 128))) (.var (.sreg .ctaidY))) ∧
        iTerm = SymTerm.app3 .selp t16 t21 (.app3 .selp t19 (.app2 (.ibin .rem ⟨.u, .w64⟩) t21 (.const 128)) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t23 t20) t24) t10))) ∨
      (half = 1 ∧ addrTerm = .app2 (.ibin .add ⟨.b, .w64⟩) t15 (.const 128) ∧
        bTerm = SymTerm.app3 .selp t16 t17 (.app3 .selp t19 (.app2 (.ibin .add ⟨.u, .w64⟩) t17 (.app2 (.ibin .div ⟨.u, .w64⟩) t47 (.const 128))) (.var (.sreg .ctaidY))) ∧
        iTerm = SymTerm.app3 .selp t16 t47 (.app3 .selp t19 (.app2 (.ibin .rem ⟨.u, .w64⟩) t47 (.const 128)) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 32) t23) t20) t24) t10))))
    (hw : w = { site := site, guard := t8, addr := addrTerm, bytes := 4, span := 1,
                elem := { view := 0, indices := [bTerm, t22, iTerm] },
                loop := none, atomic := false,
                writerCta := wtCta, writerThread := wtTh, writerInst := [], writerDomain := wtDom } := by rfl) :
    summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  subst hw
  intro cid t hgrid
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, hcy_raw, hcz_raw, ht⟩ := hgrid
  have hcy : cid.y < sz.B := F.hgy ▸ hcy_raw
  have hcz : cid.z < sz.H := F.hgz ▸ hcz_raw
  have hcx0 : (0 : ℤ) ≤ cid.x := Nat.cast_nonneg _
  have hcy0 : (0 : ℤ) ≤ cid.y := Nat.cast_nonneg _
  have hcz0 : (0 : ℤ) ≤ cid.z := Nat.cast_nonneg _
  refine ⟨trivial, ?_⟩
  intro iter hiter hgd layout hlay
  obtain rfl : iter = 0 := hiter
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  obtain ⟨htile_lt, _⟩ := (holdsIn_t8 F he hcx hcy ht).mp hgd
  obtain ⟨hb0_ev, hb1_ev, hcz_ev, hi0_ev, hi1_ev⟩ := eval_dpsum_elem_indices F he hcx hcy hcz ht
  let rowOff : ℤ := if half = 0 then 0 else 32
  have hidx_ev : (ViewElem.mk 0 [bTerm, t22, iTerm]).indicesAt env M₀ =
      some [(cid.y : ℤ), (cid.z : ℤ), 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)] := by
    rcases hspec with ⟨rfl, _, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩
    · simp only [rowOff, ↓reduceIte, add_zero]
      exact indicesAt_3_eq hb0_ev hcz_ev hi0_ev
    · simp only [rowOff, show ¬ (1 = 0) by decide, ↓reduceIte]
      exact indicesAt_3_eq hb1_ev hcz_ev hi1_ev
  obtain ⟨view, hv0, f_layout, hfl, hinSh, hdp_z, hdp_nz⟩ := eval_dpsum_view F hlay
  refine ⟨view, hv0, f_layout, hfl, _, hidx_ev, ?_⟩
  have hroff_bound : 0 ≤ rowOff + (t / 8 : ℕ) ∧ rowOff + (t / 8 : ℕ) < 64 := by
    dsimp only [rowOff]; split_ifs <;> omega
  by_cases hcu : paramInt L 224 .w64 = 0
  · obtain ⟨hhasBuf, hbufCell, heval_e⟩ := hdp_z hcu
    obtain ⟨hseq_all, _⟩ := F.h_cu_zero hcu
    have htile_rnd := cta_tile_le_lqrnd F htile_lt
    let dpBase := ((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32
    obtain ⟨hdp_0, hdp_1⟩ := eval_dp_addr_safe F hSafe.1 he hcx hcy hcz ht htile_lt (Or.inl ⟨hcu, rfl⟩)
    let c := dpBase + 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)
    have haddr_ev : evalInt (cutIterEnv cuts L cid t none 0) M₀ addrTerm = some ((paramInt L 624 .w64 + c * 4) % 2 ^ 64) := by
      rcases hspec with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
      · simp only [rowOff, ↓reduceIte, add_zero, c]; exact hdp_0
      · simp only [rowOff, show ¬ (1 = 0) by decide, ↓reduceIte, c]; exact hdp_1
    have hlqr_nn : 0 ≤ paramInt L 196 .w32 := le_of_lt F.hlqrnd.2.1
    have hdp0 : 0 ≤ dpBase := by dsimp only [dpBase]; positivity
    have hc0 : 0 ≤ c := by dsimp only [c]; omega
    have hcn : c < (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32 := by
      dsimp only [c, dpBase]
      have hbh1 : (cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ) + 1 ≤ (sz.B : ℤ) * (sz.H : ℤ) := by
        have hcy1 : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by omega
        have hcz1 : (cid.z : ℤ) + 1 ≤ (sz.H : ℤ) := by omega
        nlinarith
      nlinarith [hroff_bound.2]
    let p := paramInt L 624 .w64 + c * 4
    refine ⟨_, haddr_ev, Nat.zero_lt_one, rfl, ?_⟩
    by_cases hin : 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ)
    · left
      rw [forall_lt_one_iff]
      simp only [bumpLast, Nat.cast_zero, add_zero]
      refine ⟨(hinSh _ _ _).mpr ⟨⟨hcy0, by exact_mod_cast hcy⟩, ⟨hcz0, by exact_mod_cast hcz⟩, ⟨by omega, by simpa [Int.toNat_natCast] using hin⟩⟩, ?_⟩
      intro e he_idx
      have hev := heval_e e (cid.y : ℤ) (cid.z : ℤ) (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)) he_idx
      have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float .fp32)) := by
        convert hev using 3; dsimp only [p, c, dpBase]; ring
      exact ⟨p, .float .fp32, .w32, hev', rfl, rfl, by simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, p], Or.inl (by simp)⟩
    · right
      refine ⟨hhasBuf, ?_⟩
      rw [forall_lt_one_iff]
      simp only [bumpLast, Nat.cast_zero, add_zero]
      have hnotIn : ¬ view.shape.InShape [(cid.y : ℤ), (cid.z : ℤ), 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)] := by
        rw [hinSh]; rintro ⟨_, _, hi'⟩; simp only [Int.toNat_natCast] at hi'; exact hin hi'.2
      refine ⟨hnotIn, p, .w32, hbufCell c hc0 hcn, rfl, by simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, p], Or.inl (by simp), ?_⟩
      intro k' o ho' e' q wo hcell'
      obtain ⟨view1, hv1, f1, hfl1, _, hdqa_z, hdqa_nz⟩ := eval_dqa_out_view F hlay
      dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
      rw [F.h_clear] at hlay; injection hlay with hlay_eq'; subst hlay_eq'
      injection hv0 with hv0_eq; subst hv0_eq
      injection hv1 with hv1_eq; subst hv1_eq
      rcases k' with _ | k'
      · injection ho' with ho_eq; subst ho_eq
        rcases hcell' with ⟨fo, hfo, target, hev', hwt'⟩
        rw [hfl] at hfo; injection hfo with hfo_eq; subst hfo_eq
        rcases e' with ⟨b', h', i', ⟨⟩⟩
        have hev0 := heval_e ⟨b', h', i', ⟨⟩⟩ b' h' i' rfl
        dsimp only [MemSpec.of, memSpec] at hev'
        have hptr := Option.some.inj (hev'.symm.trans hev0)
        injection hptr with hq_eq htg_eq; subst hq_eq htg_eq
        injection hwt' with hwo_eq; subst hwo_eq
        dsimp only [Width.bytes, p]
        suffices hc_ne : c ≠ ((b' : ℤ) * (sz.H : ℤ) + (h' : ℤ)) * paramInt L 196 .w32 + (i' : ℤ) from ne_mul4_disj hc_ne
        intro hc_eq
        dsimp only [c, dpBase] at hc_eq
        have hi'_lt_lqr : (i' : ℤ) < paramInt L 196 .w32 := by have := hseq_all b'; have := i'.isLt; have := F.hlqrnd; omega
        have hr_lt_lqr : 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ) < paramInt L 196 .w32 := by omega
        have hrem_eq := congrArg (· % paramInt L 196 .w32) hc_eq
        rw [show ((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + rowOff + ↑(t / 8) =
            (64 * (cid.x : ℤ) + rowOff + ↑(t / 8)) + ((cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ)) * paramInt L 196 .w32 by ring,
            show ((b' : ℤ) * (sz.H : ℤ) + (h' : ℤ)) * paramInt L 196 .w32 + (i' : ℤ) =
            (i' : ℤ) + ((b' : ℤ) * (sz.H : ℤ) + (h' : ℤ)) * paramInt L 196 .w32 by ring,
            Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (by omega) hr_lt_lqr, Int.emod_eq_of_lt (Nat.cast_nonneg _) hi'_lt_lqr] at hrem_eq
        have hbh_eq : (cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ) = (b' : ℤ) * (sz.H : ℤ) + (h' : ℤ) :=
          mul_right_cancel₀ (by omega : paramInt L 196 .w32 ≠ 0) (by linarith [hc_eq, hrem_eq])
        have hrem_h := congrArg (· % (sz.H : ℤ)) hbh_eq
        rw [show (cid.y : ℤ) * (sz.H : ℤ) + (cid.z : ℤ) = (cid.z : ℤ) + (cid.y : ℤ) * (sz.H : ℤ) by ring,
            show (b' : ℤ) * (sz.H : ℤ) + (h' : ℤ) = (h' : ℤ) + (b' : ℤ) * (sz.H : ℤ) by ring,
            Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt hcz0 (by exact_mod_cast hcz),
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast h'.isLt)] at hrem_h
        have hb_eq : cid.y = (b' : ℕ) := by
          have hbmul : (cid.y : ℤ) * (sz.H : ℤ) = (b' : ℤ) * (sz.H : ℤ) := by linarith [hbh_eq, hrem_h]
          exact Int.ofNat.inj (mul_right_cancel₀ (by omega : (sz.H : ℤ) ≠ 0) hbmul)
        have hb_fin : (⟨cid.y, hcy⟩ : Fin sz.B) = b' := Fin.ext hb_eq
        exact hin (by rw [hrem_eq, hb_fin]; exact_mod_cast i'.isLt)
      · rcases k' with _ | k'
        · injection ho' with ho_eq; subst ho_eq
          rcases hcell' with ⟨fo, hfo, target, hev', hwt'⟩
          rw [hfl1] at hfo; injection hfo with hfo_eq; subst hfo_eq
          rcases e' with ⟨b', i', h', d', ⟨⟩⟩
          have hev1 := (hdqa_z hcu).2.2 ⟨b', i', h', d', ⟨⟩⟩ b' i' h' d' rfl
          dsimp only [MemSpec.of, memSpec] at hev'
          have hptr := Option.some.inj (hev'.symm.trans hev1)
          injection hptr with hq_eq htg_eq; subst hq_eq htg_eq
          injection hwt' with hwo_eq; subst hwo_eq
          have hdisj := hSafe.2.2.2 F.h_clear
          simp only [allocDpsum, allocDqa, hcu, ↓reduceIte] at hdisj
          have hd'_128 : (d' : ℕ) < 128 := by have := d'.isLt; have := F.hD_bounds; omega
          have hi'_mod : (i' : ℕ) % 64 < 64 := Nat.mod_lt _ (by decide)
          obtain ⟨hr'0, hr'64, hc'0, hc'128, _, _, _, _, _, _, _, _⟩ := dqaClear_inv ((i' : ℕ) % 64) d' hi'_mod hd'_128
          have hdecomp : (i' : ℤ) = 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + (((i' : ℕ) % 64 : ℕ) : ℤ) := by omega
          have hrowZ' : dqAccumRowZ (i' : ℤ) (d' : ℤ) = 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + dqAccumRowZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by
            conv_lhs => rw [hdecomp]; exact dqAccumRowZ_tile _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hi'_mod)
          have hcolZ' : dqAccumColZ (i' : ℤ) (d' : ℤ) = dqAccumColZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by
            conv_lhs => rw [hdecomp]; exact dqAccumColZ_tile _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hi'_mod)
          have hi'_lqrnd : 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + 64 ≤ paramInt L 196 .w32 := by
            apply cta_tile_le_lqrnd F (b := b'); have := i'.isLt; omega
          have hr_lt : (b' : ℤ) * paramInt L 196 .w32 + dqAccumRowZ (i' : ℤ) (d' : ℤ) < (sz.B : ℤ) * paramInt L 196 .w32 := by
            rw [hrowZ']; have hb1 : (b' : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast b'.isLt
            have : dqAccumRowZ ↑((i' : ℕ) % 64) ↑(d' : ℕ) < 64 := by omega
            nlinarith
          have hc1_nn : 0 ≤ ((b' : ℤ) * paramInt L 196 .w32 + dqAccumRowZ (i' : ℤ) (d' : ℤ)) * ((sz.H : ℤ) * 128) + (h' : ℤ) * 128 + dqAccumColZ (i' : ℤ) (d' : ℤ) := by
            rw [hrowZ', hcolZ']; positivity
          have hc1_lt : ((b' : ℤ) * paramInt L 196 .w32 + dqAccumRowZ (i' : ℤ) (d' : ℤ)) * ((sz.H : ℤ) * 128) + (h' : ℤ) * 128 + dqAccumColZ (i' : ℤ) (d' : ℤ) <
              ((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128 := by
            have hh1 : (h' : ℤ) + 1 ≤ (sz.H : ℤ) := by exact_mod_cast h'.isLt
            have hclt : dqAccumColZ (i' : ℤ) (d' : ℤ) < 128 := by rw [hcolZ']; omega
            nlinarith
          dsimp only [Width.bytes, p]; exact disj_4bytes hc0 hcn hc1_nn hc1_lt hdisj
        · nomatch ho'
  · obtain ⟨_, _, tq_raw, h212, htq_eq, _, hall_b⟩ := F.h_cu_nz hcu
    have hp212_eq : paramInt L 212 .w32 = tq_raw := by simp [paramInt, Mem.intAt?, h212]
    have hBpos : 0 < sz.B := Nat.lt_of_le_of_lt (Nat.zero_le _) hcy
    obtain ⟨htq_lt31, htq_sb⟩ := htq_eq hBpos
    rw [← hp212_eq] at htq_lt31 htq_sb
    obtain ⟨hhasBuf, hbufCell, heval_e⟩ := hdp_nz tq_raw hcu h212
    obtain ⟨cu_b, cu_b1, hint0, _, hint1, _, hc0_b, _, hc1_31, hc1_tq, hdiff, _⟩ := hall_b ⟨cid.y, hcy⟩
    simp only [Fin.val_mk] at hint0 hint1
    have hcu_31 : cu_b < 2 ^ 31 := by omega
    let allocR := paramInt L 212 .w32 + 128 * (sz.B : ℤ)
    let dpBase := (cid.z : ℤ) * allocR + 128 * (cid.y : ℤ) + cu_b
    obtain ⟨hdp_0, hdp_1⟩ := eval_dp_addr_safe F hSafe.1 he hcx hcy hcz ht htile_lt (Or.inr ⟨cu_b, hcu, hc0_b, hcu_31, hint0, rfl⟩)
    let c := dpBase + 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)
    have haddr_ev : evalInt (cutIterEnv cuts L cid t none 0) M₀ addrTerm = some ((paramInt L 624 .w64 + c * 4) % 2 ^ 64) := by
      rcases hspec with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
      · simp only [rowOff, ↓reduceIte, add_zero, c]; exact hdp_0
      · simp only [rowOff, show ¬ (1 = 0) by decide, ↓reduceIte, c]; exact hdp_1
    have hc0 : 0 ≤ c := by dsimp only [c, dpBase, allocR]; have := F.hp_212_fit.1; nlinarith [hroff_bound.1]
    have hcn_sb : c < (sz.H : ℤ) * (signedBits .w32 tq_raw + 128 * (sz.B : ℤ)) := by
      rw [← hp212_eq, htq_sb]
      dsimp only [c, dpBase, allocR]
      rw [← hp212_eq, htq_sb] at hc1_tq
      have hcz1 : (cid.z : ℤ) + 1 ≤ (sz.H : ℤ) := by omega
      have hrow_lt_a : 128 * (cid.y : ℤ) + cu_b + 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ) < paramInt L 212 .w32 + 128 * (sz.B : ℤ) := by omega
      nlinarith
    let p := paramInt L 624 .w64 + c * 4
    refine ⟨_, haddr_ev, Nat.zero_lt_one, rfl, ?_⟩
    by_cases hin : 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ)
    · left
      rw [forall_lt_one_iff]
      simp only [bumpLast, Nat.cast_zero, add_zero]
      refine ⟨(hinSh _ _ _).mpr ⟨⟨hcy0, by exact_mod_cast hcy⟩, ⟨hcz0, by exact_mod_cast hcz⟩, ⟨by omega, by simpa [Int.toNat_natCast] using hin⟩⟩, ?_⟩
      intro e he_idx
      have hev := heval_e e (cid.y : ℤ) (cid.z : ℤ) (64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)) cu_b he_idx hc0_b hcu_31 hint0
      rw [← hp212_eq, htq_sb] at hev
      have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float .fp32)) := by
        convert hev using 3; dsimp only [p, c, dpBase, allocR]; ring
      exact ⟨p, .float .fp32, .w32, hev', rfl, rfl, by simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, p], Or.inl (by simp)⟩
    · right
      refine ⟨hhasBuf, ?_⟩
      rw [forall_lt_one_iff]
      simp only [bumpLast, Nat.cast_zero, add_zero]
      have hnotIn : ¬ view.shape.InShape [(cid.y : ℤ), (cid.z : ℤ), 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ)] := by
        rw [hinSh]; rintro ⟨_, _, hi'⟩; simp only [Int.toNat_natCast] at hi'; exact hin hi'.2
      refine ⟨hnotIn, p, .w32, hbufCell c hc0 hcn_sb, rfl, by simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, p], Or.inl (by simp), ?_⟩
      intro k' o ho' e' q wo hcell'
      obtain ⟨view1, hv1, f1, hfl1, _, hdqa_z, hdqa_nz⟩ := eval_dqa_out_view F hlay
      dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
      rw [F.h_clear] at hlay; injection hlay with hlay_eq'; subst hlay_eq'
      injection hv0 with hv0_eq; subst hv0_eq
      injection hv1 with hv1_eq; subst hv1_eq
      rcases k' with _ | k'
      · injection ho' with ho_eq; subst ho_eq
        rcases hcell' with ⟨fo, hfo, target, hev', hwt'⟩
        rw [hfl] at hfo; injection hfo with hfo_eq; subst hfo_eq
        rcases e' with ⟨b', h', i', ⟨⟩⟩
        obtain ⟨cu_b', cu_b1', hint0', _, hint1', _, hc0_b', _, hc1_31', hc1_tq', hdiff', _⟩ := hall_b b'
        have hev0 := heval_e ⟨b', h', i', ⟨⟩⟩ b' h' i' cu_b' rfl hc0_b' (by omega) hint0'
        dsimp only [MemSpec.of, memSpec] at hev'
        have hptr := Option.some.inj (hev'.symm.trans hev0)
        injection hptr with hq_eq htg_eq; subst hq_eq htg_eq
        injection hwt' with hwo_eq; subst hwo_eq
        rw [← hp212_eq, htq_sb]
        dsimp only [Width.bytes, p]
        suffices hc_ne : c ≠ (h' : ℤ) * allocR + 128 * (b' : ℤ) + (i' : ℤ) + cu_b' by
          dsimp only [allocR] at hc_ne; exact ne_mul4_disj hc_ne
        intro hc_eq
        dsimp only [c, dpBase] at hc_eq
        rw [← hp212_eq, htq_sb] at hc1_tq hc1_tq'
        have halloc_pos : 0 < allocR := by dsimp only [allocR]; omega
        have hr1_in : 0 ≤ 128 * (cid.y : ℤ) + cu_b + 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ) ∧
            128 * (cid.y : ℤ) + cu_b + 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ) < allocR := by
          dsimp only [allocR]; omega
        have hr2_in : 0 ≤ 128 * (b' : ℤ) + (i' : ℤ) + cu_b' ∧ 128 * (b' : ℤ) + (i' : ℤ) + cu_b' < allocR := by
          have := i'.isLt; have := b'.isLt; dsimp only [allocR]; omega
        have hrem_a := congrArg (· % allocR) hc_eq
        rw [show (cid.z : ℤ) * allocR + 128 * (cid.y : ℤ) + cu_b + 64 * (cid.x : ℤ) + rowOff + ↑(t / 8) =
            (128 * (cid.y : ℤ) + cu_b + 64 * (cid.x : ℤ) + rowOff + ↑(t / 8)) + (cid.z : ℤ) * allocR by ring,
            show (h' : ℤ) * allocR + 128 * (b' : ℤ) + (i' : ℤ) + cu_b' =
            (128 * (b' : ℤ) + (i' : ℤ) + cu_b') + (h' : ℤ) * allocR by ring,
            Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt hr1_in.1 hr1_in.2, Int.emod_eq_of_lt hr2_in.1 hr2_in.2] at hrem_a
        rcases lt_trichotomy cid.y (b' : ℕ) with hlt_b | hb_eq | hgt_b
        · have hmono := cu_mono F hcu (cid.y + 1) (b' : ℕ) hlt_b (Nat.le_of_lt b'.isLt) cu_b1 cu_b' (by simpa [Nat.cast_add, Nat.cast_one] using hint1) hint0'
          omega
        · have hb_fin : (⟨cid.y, hcy⟩ : Fin sz.B) = b' := Fin.ext hb_eq
          rw [hb_eq] at hint0 hrem_a
          rw [hint0] at hint0'; injection hint0' with hceq; subst hceq
          have hi_eq : 64 * (cid.x : ℤ) + rowOff + (t / 8 : ℕ) = (i' : ℤ) := by omega
          rw [hb_fin] at hin
          exact hin (by rw [hi_eq]; exact_mod_cast i'.isLt)
        · have hmono := cu_mono F hcu ((b' : ℕ) + 1) cid.y hgt_b (Nat.le_of_lt hcy) cu_b1' cu_b (by simpa [Nat.cast_add, Nat.cast_one] using hint1') hint0
          have := i'.isLt; omega
      · rcases k' with _ | k'
        · injection ho' with ho_eq; subst ho_eq
          rcases hcell' with ⟨fo, hfo, target, hev', hwt'⟩
          rw [hfl1] at hfo; injection hfo with hfo_eq; subst hfo_eq
          rcases e' with ⟨b', i', h', d', ⟨⟩⟩
          obtain ⟨cu_b', cu_b1', hint0', _, _, _, hc0_b', _, hc1_31', hc1_tq', hdiff', _⟩ := hall_b b'
          have hev1 := (hdqa_nz tq_raw hcu h212).2.2 ⟨b', i', h', d', ⟨⟩⟩ b' i' h' d' cu_b' rfl hc0_b' (by omega) hint0'
          dsimp only [MemSpec.of, memSpec] at hev'
          have hptr := Option.some.inj (hev'.symm.trans hev1)
          injection hptr with hq_eq htg_eq; subst hq_eq htg_eq
          injection hwt' with hwo_eq; subst hwo_eq
          have hdisj := hSafe.2.2.2 F.h_clear
          simp only [allocDpsum, allocDqa, hcu, ↓reduceIte, htq_sb] at hdisj
          rw [← hp212_eq, htq_sb] at hc1_tq'
          have hd'_128 : (d' : ℕ) < 128 := by have := d'.isLt; have := F.hD_bounds; omega
          have hi'_mod : (i' : ℕ) % 64 < 64 := Nat.mod_lt _ (by decide)
          obtain ⟨hr'0, hr'64, hc'0, hc'128, _, _, _, _, _, _, _, _⟩ := dqaClear_inv ((i' : ℕ) % 64) d' hi'_mod hd'_128
          have hdecomp : (i' : ℤ) = 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + (((i' : ℕ) % 64 : ℕ) : ℤ) := by omega
          have hrowZ' : dqAccumRowZ (i' : ℤ) (d' : ℤ) = 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + dqAccumRowZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by
            conv_lhs => rw [hdecomp]; exact dqAccumRowZ_tile _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hi'_mod)
          have hcolZ' : dqAccumColZ (i' : ℤ) (d' : ℤ) = dqAccumColZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by
            conv_lhs => rw [hdecomp]; exact dqAccumColZ_tile _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hi'_mod)
          have hr_lt : cu_b' + 128 * (b' : ℤ) + dqAccumRowZ (i' : ℤ) (d' : ℤ) < allocR := by
            rw [hrowZ']; have := i'.isLt; have := b'.isLt
            have : dqAccumRowZ ↑((i' : ℕ) % 64) ↑(d' : ℕ) < 64 := by omega
            dsimp only [allocR]; omega
          have hc1_nn : 0 ≤ ((cu_b' + 128 * (b' : ℤ)) + dqAccumRowZ (i' : ℤ) (d' : ℤ)) * ((sz.H : ℤ) * 128) + (h' : ℤ) * 128 + dqAccumColZ (i' : ℤ) (d' : ℤ) := by
            rw [hrowZ', hcolZ']; positivity
          have hc1_lt : ((cu_b' + 128 * (b' : ℤ)) + dqAccumRowZ (i' : ℤ) (d' : ℤ)) * ((sz.H : ℤ) * 128) + (h' : ℤ) * 128 + dqAccumColZ (i' : ℤ) (d' : ℤ) <
              allocR * (sz.H : ℤ) * 128 := by
            have hh1 : (h' : ℤ) + 1 ≤ (sz.H : ℤ) := by exact_mod_cast h'.isLt
            have hclt : dqAccumColZ (i' : ℤ) (d' : ℤ) < 128 := by rw [hcolZ']; omega
            nlinarith
          dsimp only [allocR] at hc1_lt
          rw [← hp212_eq, htq_sb] at hcn_sb
          dsimp only [Width.bytes, p]; exact disj_4bytes hc0 hcn_sb hc1_nn hc1_lt hdisj
        · nomatch ho'
private theorem eval_dqa_row_0_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t72 = some (64 * (cid.x : ℤ) + dqaClearRow 0 0 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t62 t66) t69) t70) = some (dqaClearRow 0 0 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 0 0 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t63 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t71 = some (64 * (cid.x : ℤ)) := by
    unfold t71
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 0 0 t (by decide) (by decide) (by decide) ht
  unfold t72
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_0_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t106 = some (64 * (cid.x : ℤ) + dqaClearRow 0 1 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t105 t66) t69) t70) = some (dqaClearRow 0 1 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 0 1 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t63 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t71 = some (64 * (cid.x : ℤ)) := by
    unfold t71
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 0 1 t (by decide) (by decide) (by decide) ht
  unfold t106
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_0_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t120 = some (64 * (cid.x : ℤ) + dqaClearRow 0 2 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t119 t66) t69) t70) = some (dqaClearRow 0 2 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 0 2 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t63 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t71 = some (64 * (cid.x : ℤ)) := by
    unfold t71
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 0 2 t (by decide) (by decide) (by decide) ht
  unfold t120
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_0_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t134 = some (64 * (cid.x : ℤ) + dqaClearRow 0 3 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t133 t66) t69) t70) = some (dqaClearRow 0 3 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 0 3 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t63 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t71 = some (64 * (cid.x : ℤ)) := by
    unfold t71
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 0 3 t (by decide) (by decide) (by decide) ht
  unfold t134
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_1_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t156 = some (64 * (cid.x : ℤ) + dqaClearRow 1 0 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t62 t150) t153) t154) = some (dqaClearRow 1 0 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 1 0 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t147 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t155 = some (64 * (cid.x : ℤ)) := by
    unfold t155
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 1 0 t (by decide) (by decide) (by decide) ht
  unfold t156
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_1_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t164 = some (64 * (cid.x : ℤ) + dqaClearRow 1 1 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t105 t150) t153) t154) = some (dqaClearRow 1 1 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 1 1 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t147 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t155 = some (64 * (cid.x : ℤ)) := by
    unfold t155
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 1 1 t (by decide) (by decide) (by decide) ht
  unfold t164
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_1_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t167 = some (64 * (cid.x : ℤ) + dqaClearRow 1 2 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t119 t150) t153) t154) = some (dqaClearRow 1 2 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 1 2 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t147 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t155 = some (64 * (cid.x : ℤ)) := by
    unfold t155
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 1 2 t (by decide) (by decide) (by decide) ht
  unfold t167
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_1_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t170 = some (64 * (cid.x : ℤ) + dqaClearRow 1 3 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t133 t150) t153) t154) = some (dqaClearRow 1 3 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 1 3 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t147 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t155 = some (64 * (cid.x : ℤ)) := by
    unfold t155
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 1 3 t (by decide) (by decide) (by decide) ht
  unfold t170
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_2_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t184 = some (64 * (cid.x : ℤ) + dqaClearRow 2 0 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t62 t178) t181) t182) = some (dqaClearRow 2 0 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 2 0 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t175 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t183 = some (64 * (cid.x : ℤ)) := by
    unfold t183
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 2 0 t (by decide) (by decide) (by decide) ht
  unfold t184
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_2_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t192 = some (64 * (cid.x : ℤ) + dqaClearRow 2 1 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t105 t178) t181) t182) = some (dqaClearRow 2 1 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 2 1 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t175 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t183 = some (64 * (cid.x : ℤ)) := by
    unfold t183
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 2 1 t (by decide) (by decide) (by decide) ht
  unfold t192
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_2_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t195 = some (64 * (cid.x : ℤ) + dqaClearRow 2 2 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t119 t178) t181) t182) = some (dqaClearRow 2 2 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 2 2 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t175 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t183 = some (64 * (cid.x : ℤ)) := by
    unfold t183
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 2 2 t (by decide) (by decide) (by decide) ht
  unfold t195
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_2_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t198 = some (64 * (cid.x : ℤ) + dqaClearRow 2 3 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t133 t178) t181) t182) = some (dqaClearRow 2 3 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 2 3 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t175 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t183 = some (64 * (cid.x : ℤ)) := by
    unfold t183
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 2 3 t (by decide) (by decide) (by decide) ht
  unfold t198
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_3_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t211 = some (64 * (cid.x : ℤ) + dqaClearRow 3 0 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t62 t205) t208) t209) = some (dqaClearRow 3 0 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 3 0 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t202 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t210 = some (64 * (cid.x : ℤ)) := by
    unfold t210
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 3 0 t (by decide) (by decide) (by decide) ht
  unfold t211
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_3_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t219 = some (64 * (cid.x : ℤ) + dqaClearRow 3 1 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t105 t205) t208) t209) = some (dqaClearRow 3 1 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 3 1 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t202 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t210 = some (64 * (cid.x : ℤ)) := by
    unfold t210
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 3 1 t (by decide) (by decide) (by decide) ht
  unfold t219
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_3_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t222 = some (64 * (cid.x : ℤ) + dqaClearRow 3 2 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t119 t205) t208) t209) = some (dqaClearRow 3 2 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 3 2 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t202 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t210 = some (64 * (cid.x : ℤ)) := by
    unfold t210
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 3 2 t (by decide) (by decide) (by decide) ht
  unfold t222
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_row_3_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) :
    evalInt env M₀ t225 = some (64 * (cid.x : ℤ) + dqaClearRow 3 3 t) := by
  have hpfx : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) t133 t205) t208) t209) = some (dqaClearRow 3 3 t) :=
    evalInt_tid_of_check (f := fun tid => dqaClearRow 3 3 tid) he.htid ht rfl rfl
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) t202 (.const 64)) = some 0 :=
    evalInt_tid_of_check (f := fun _ => 0) he.htid ht rfl rfl
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcmul : evalInt env M₀ t210 = some (64 * (cid.x : ℤ)) := by
    unfold t210
    have ha := evalInt_add64 (bas := .u) hcx_v hdiv0
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ha
    rw [evalInt_mulLo64 (bas := .u) ha (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt hb5.1 (by omega)]
  obtain ⟨hr0, hr64, _, _, _, _⟩ := dqaClear_bijection 0 3 3 t (by decide) (by decide) (by decide) ht
  unfold t225
  rw [evalInt_add64 (bas := .u) hpfx hcmul, add_comm, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_col_0_0_0 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t76 t78) = some (dqaClearCol 0 0 0 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 0 0 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_0_1 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t108 t110) = some (dqaClearCol 0 0 1 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 0 1 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_0_2 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t122 t124) = some (dqaClearCol 0 0 2 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 0 2 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_0_3 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t136 t138) = some (dqaClearCol 0 0 3 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 0 3 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_1_0 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t159 t78) = some (dqaClearCol 0 1 0 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 1 0 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_1_1 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t165 t110) = some (dqaClearCol 0 1 1 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 1 1 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_1_2 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t168 t124) = some (dqaClearCol 0 1 2 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 1 2 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_1_3 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t171 t138) = some (dqaClearCol 0 1 3 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 1 3 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_2_0 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t187 t78) = some (dqaClearCol 0 2 0 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 2 0 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_2_1 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t193 t110) = some (dqaClearCol 0 2 1 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 2 1 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_2_2 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t196 t124) = some (dqaClearCol 0 2 2 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 2 2 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_2_3 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t199 t138) = some (dqaClearCol 0 2 3 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 2 3 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_3_0 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t214 t78) = some (dqaClearCol 0 3 0 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 3 0 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_3_1 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t220 t110) = some (dqaClearCol 0 3 1 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 3 1 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_3_2 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t223 t124) = some (dqaClearCol 0 3 2 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 3 2 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_0_3_3 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t226 t138) = some (dqaClearCol 0 3 3 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 0 3 3 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_0_0 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t76 t229) = some (dqaClearCol 1 0 0 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 0 0 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_0_1 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t108 t236) = some (dqaClearCol 1 0 1 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 0 1 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_0_2 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t122 t243) = some (dqaClearCol 1 0 2 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 0 2 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_0_3 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t136 t250) = some (dqaClearCol 1 0 3 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 0 3 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_1_0 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t159 t229) = some (dqaClearCol 1 1 0 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 1 0 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_1_1 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t165 t236) = some (dqaClearCol 1 1 1 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 1 1 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_1_2 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t168 t243) = some (dqaClearCol 1 1 2 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 1 2 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_1_3 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t171 t250) = some (dqaClearCol 1 1 3 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 1 3 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_2_0 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t187 t229) = some (dqaClearCol 1 2 0 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 2 0 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_2_1 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t193 t236) = some (dqaClearCol 1 2 1 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 2 1 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_2_2 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t196 t243) = some (dqaClearCol 1 2 2 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 2 2 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_2_3 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t199 t250) = some (dqaClearCol 1 2 3 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 2 3 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_3_0 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t214 t229) = some (dqaClearCol 1 3 0 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 3 0 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_3_1 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t220 t236) = some (dqaClearCol 1 3 1 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 3 1 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_3_2 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t223 t243) = some (dqaClearCol 1 3 2 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 3 2 tid) he.htid ht rfl rfl

private theorem eval_dqa_col_1_3_3 {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (M : Mem 𝕜)
    (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .add ⟨.u, .w64⟩) t226 t250) = some (dqaClearCol 1 3 3 t) :=
  evalInt_tid_of_check (f := fun tid => dqaClearCol 1 3 3 tid) he.htid ht rfl rfl

set_option maxHeartbeats 8000000 in
private theorem eval_dqa_base_addrs {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    let mkA (half s : Nat) : ℤ :=
      paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * s + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * half + 4 * (t % 16) : ℕ)) * 4
    evalInt env M₀ t59 = some (mkA 0 0 % 2 ^ 64) ∧
    evalInt env M₀ t146 = some (mkA 0 1 % 2 ^ 64) ∧
    evalInt env M₀ t174 = some (mkA 0 2 % 2 ^ 64) ∧
    evalInt env M₀ t201 = some (mkA 0 3 % 2 ^ 64) ∧
    evalInt env M₀ t228 = some (mkA 1 0 % 2 ^ 64) ∧
    evalInt env M₀ t257 = some (mkA 1 1 % 2 ^ 64) ∧
    evalInt env M₀ t262 = some (mkA 1 2 % 2 ^ 64) ∧
    evalInt env M₀ t267 = some (mkA 1 3 % 2 ^ 64) := by
  dsimp only
  have hb5 := ctaidX_mul64_lt31 F hcx
  have hB := F.hB_lt; have hH := F.hH_lt; have hlqr := F.hlqrnd
  have hcx0 : (0 : ℤ) ≤ cid.x := Nat.cast_nonneg _
  have hcy0 : (0 : ℤ) ≤ cid.y := Nat.cast_nonneg _
  have hcz0 : (0 : ℤ) ≤ cid.z := Nat.cast_nonneg _
  have hH0  : (0 : ℤ) ≤ sz.H := Nat.cast_nonneg _
  have hp504 := evalInt_env_param he M₀ F.hload_504
  have hp96  : evalInt env M₀ (.var (.param 96 .w32)) = some (sz.H : ℤ) := by
    rw [← F.h_h]; exact evalInt_env_param he M₀ F.hload_96
  have hp204 : evalInt env M₀ (.var (.param 204 .w32)) = some 128 := by
    rw [← F.h_drnd]; exact evalInt_env_param he M₀ F.hload_204
  have hp196 := evalInt_env_param he M₀ F.hload_196
  have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy]
  have hcz_v : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcz]
  obtain ⟨_, ht3⟩ := eval_t0_t3 F he
  have ht6 := eval_t6 F he hcx
  have ht11 : evalInt env M₀ t11 = some (sz.H : ℤ) := evalInt_cvt_s32_64_nonneg (sd := true) hp96 hH0 (by omega)
  have ht12 : evalInt env M₀ t12 = some (sz.H : ℤ) := by
    unfold t12; rw [evalInt_cvt_u64_u32 ht11, Int.emod_eq_of_lt hH0 (by omega)]
  have ht14 : evalInt env M₀ t14 = some (128 * (cid.y : ℤ)) := by
    unfold t14
    rw [evalInt_shl32_lit (bas := .b) 7 7 (by decide) (by decide) hcy_v,
        show (cid.y : ℤ) * 2 ^ 7 = 128 * (cid.y : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have ht51 : evalInt env M₀ t51 = some ((sz.H : ℤ) * 128) :=
    evalInt_mulWide_s32 hp96 hp204 hH0 (by omega) (by decide) (by decide)
  have ht53 : evalInt env M₀ t53 = some (cid.y : ℤ) := evalInt_cvt_u32_64 (sd := false) hcy_v hcy0 (by omega)
  have ht54 : evalInt env M₀ t54 = some 128 := evalInt_cvt_s32_64_nonneg (sd := true) hp204 (by decide) (by decide)
  have ht55 : evalInt env M₀ t55 = some 128 := by
    unfold t55; rw [evalInt_cvt_u64_u32 ht54]; decide
  have ht56 : evalInt env M₀ t56 = some (64 * (cid.x : ℤ)) := evalInt_cvt_u32_64 (sd := false) ht6 hb5.1 (by omega)
  have ht57 : evalInt env M₀ t57 = some ((t / 16 : ℕ) : ℤ) :=
    evalInt_tid_of_check (f := fun tid => ((tid / 16 : ℕ) : ℤ)) he.htid ht rfl rfl
  have ht58 : evalInt env M₀ t58 = some ((4 * (t % 16) : ℕ) : ℤ) :=
    evalInt_tid_of_check (f := fun tid => ((4 * (tid % 16) : ℕ) : ℤ)) he.htid ht rfl rfl
  have hcz128_32 := evalInt_mulLo32_exact (bas := .s) ht55 hcz_v (by omega) (by omega)
  have hcz128_64 : evalInt env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t55 (.var (.sreg .ctaidZ)))) =
      some (128 * (cid.z : ℤ)) :=
    evalInt_cvt_s32_64_nonneg (sd := true) hcz128_32 (by omega) (by omega)
  have h128H_32 := evalInt_mulLo32_exact (bas := .s) ht55 ht12 (by omega) (by omega)
  have ht16_b : ((t / 16 : ℕ) : ℤ) < 16 ∧ ((4 * (t % 16) : ℕ) : ℤ) < 64 := by omega
  have ht16_nn : (0 : ℤ) ≤ (t / 16 : ℕ) ∧ (0 : ℤ) ≤ (4 * (t % 16) : ℕ) := ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  have hH_z : (sz.H : ℤ) < 65536 := by omega
  have hmad32 := evalInt_madLo32_exact (bas := .s) h128H_32 ht57 ht58 (by positivity) (by nlinarith)
  have hmad64 : evalInt env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app3 (.madLo ⟨.s, .w32⟩) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t55 t12) t57 t58)) =
      some (128 * (sz.H : ℤ) * (t / 16 : ℕ) + (4 * (t % 16) : ℕ)) :=
    evalInt_cvt_s32_64_nonneg (sd := true) hmad32 (by positivity) (by nlinarith)
  obtain ⟨h4_z, h4_nz⟩ := eval_t4_flags F he hcy
  have hsel_base : evalInt env M₀ (.app3 .selp t50
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) t51 t52)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 196 .w32))) t53) t11) t54)) =
      some (((if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * paramInt L 196 .w32 else dqaRow - 128 * (cid.y : ℤ)) * ((sz.H : ℤ) * 128)) % 2 ^ 64) := by
    rcases hdr with ⟨hcu, rfl⟩ | ⟨cu_b, hcu, _, _, hint0, rfl⟩
    · simp only [hcu, ↓reduceIte]
      have ht50_0 : evalInt env M₀ t50 = some 0 := (h4_z hcu).2.1
      rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht50_0), ← evalInt]
      have hp196_64 := evalInt_cvt_s32_64_nonneg (sd := false) hp196 (le_of_lt hlqr.2.1) hlqr.2.2
      have hm1 := evalInt_mulLo64 (bas := .s) hp196_64 ht53
      have hm2 := evalInt_mulLo64 (bas := .s) hm1 ht11
      rw [evalInt_mulLo64 (bas := .s) hm2 ht54]
      congr 1; simp only [mul_emod_left]; congr 1; ring
    · simp only [hcu, ↓reduceIte]
      obtain ⟨cu_b', _, hint0', _, _, _, _, _, _, _, _, _, ht50_1, ht52_ev, _⟩ := h4_nz hcu
      rw [hint0] at hint0'; injection hint0' with hceq; subst hceq
      rw [evalInt, evalVal_selp_true (evalVal_of_evalInt ht50_1), ← evalInt,
          evalInt_mulLo64 (bas := .s) ht51 ht52_ev]
      congr 1; congr 1; ring
  have hsel_pad : evalInt env M₀ (.app3 .selp t3 (.const 0) (.app1 (.cvt false .w32 false .w64 .w64) t14)) =
      some (if paramInt L 224 .w64 = 0 then 0 else 128 * (cid.y : ℤ)) := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · simp only [hcu, ↓reduceIte] at ht3 ⊢
      rw [evalInt, evalVal_selp_true (evalVal_of_evalInt ht3)]; rfl
    · simp only [hcu, ↓reduceIte] at ht3 ⊢
      rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht3), ← evalInt,
          evalInt_cvt_u32_64 (sd := false) ht14 (by omega) (by omega)]
  have hdqa_sum : (if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * paramInt L 196 .w32 else dqaRow - 128 * (cid.y : ℤ)) +
      (if paramInt L 224 .w64 = 0 then 0 else 128 * (cid.y : ℤ)) = dqaRow := by
    rcases hdr with ⟨hcu, rfl⟩ | ⟨cu_b, hcu, _, _, _, rfl⟩ <;> simp [hcu]
  have ht59 : evalInt env M₀ t59 = some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 0 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) : ℕ)) * 4) % 2 ^ 64) := by
    unfold t59
    have hpad_add := evalInt_add64 (bas := .s) hsel_pad ht56
    have hpad_mul := evalInt_mulLo64 (bas := .s) hpad_add ht51
    have ha1 := evalInt_add64 (bas := .s) hsel_base hcz128_64
    have ha2 := evalInt_add64 (bas := .s) ha1 hpad_mul
    have ha3 := evalInt_add64 (bas := .s) ha2 hmad64
    have hsh := evalInt_shl64_lit (bas := .b) 2 2 (by decide) (by decide) ha3
    rw [evalInt_add64 (bas := .s) hp504 hsh]
    congr 1
    simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left]
    congr 1; push_cast
    linear_combination 4 * ((sz.H : ℤ) * 128) * hdqa_sum
  have ht145 : evalInt env M₀ t145 = some (128 * (sz.H : ℤ)) :=
    evalInt_mulLo32_exact (bas := .s) hp204 hp96 (by omega) (by omega)
  have ht146 : evalInt env M₀ t146 = some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 1 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) : ℕ)) * 4) % 2 ^ 64) := by
    unfold t146
    have hsh2 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t145 (.const 2)) = some (4 * 128 * (sz.H : ℤ)) := by
      rw [evalInt_shl32_lit (bas := .b) 2 2 (by decide) (by decide) ht145,
          show 128 * (sz.H : ℤ) * 2 ^ 2 = 4 * 128 * (sz.H : ℤ) by ring,
          Int.emod_eq_of_lt (by omega) (by omega)]
    have hmw := evalInt_mulWide_s32 hsh2 (evalInt_const env M₀ 16) (by omega) (by omega) (by decide) (by decide)
    rw [evalInt_add64 (bas := .s) ht59 hmw, Int.emod_add_emod]
    congr 1; congr 1; push_cast; ring
  have ht173 : evalInt env M₀ t173 = some (16 * 128 * (sz.H : ℤ) * 4) := by
    unfold t173
    have hmw := evalInt_mulWide_s32 ht145 (evalInt_const env M₀ 64) (by omega) (by omega) (by decide) (by decide)
    rw [hmw]; congr 1; ring
  have ht174 : evalInt env M₀ t174 = some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 2 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) : ℕ)) * 4) % 2 ^ 64) := by
    unfold t174
    rw [evalInt_add64 (bas := .s) ht146 ht173, Int.emod_add_emod]
    congr 1; congr 1; push_cast; ring
  have ht201 : evalInt env M₀ t201 = some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 3 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) : ℕ)) * 4) % 2 ^ 64) := by
    unfold t201
    rw [evalInt_add64 (bas := .s) ht174 ht173, Int.emod_add_emod]
    congr 1; congr 1; push_cast; ring
  have ht228 : evalInt env M₀ t228 = some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 0 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) : ℕ)) * 4) % 2 ^ 64) := by
    unfold t228
    rw [evalInt_add64 (bas := .b) ht59 (evalInt_const env M₀ 256), Int.emod_add_emod]
    congr 1; congr 1; push_cast; ring
  have ht257 : evalInt env M₀ t257 = some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 1 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) : ℕ)) * 4) % 2 ^ 64) := by
    unfold t257
    rw [evalInt_add64 (bas := .b) ht146 (evalInt_const env M₀ 256), Int.emod_add_emod]
    congr 1; congr 1; push_cast; ring
  have ht262 : evalInt env M₀ t262 = some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 2 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) : ℕ)) * 4) % 2 ^ 64) := by
    unfold t262
    have ha1 := evalInt_add64 (bas := .s) ht146 (evalInt_const env M₀ 256)
    rw [evalInt_add64 (bas := .s) ha1 ht173, Int.emod_add_emod, add_assoc, Int.emod_add_emod]
    congr 1; congr 1; push_cast; ring
  have ht267 : evalInt env M₀ t267 = some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 3 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) : ℕ)) * 4) % 2 ^ 64) := by
    unfold t267
    rw [evalInt_add64 (bas := .b) ht201 (evalInt_const env M₀ 256), Int.emod_add_emod]
    congr 1; congr 1; push_cast; ring
  exact ⟨ht59, ht146, ht174, ht201, ht228, ht257, ht262, ht267⟩

private theorem eval_dqa_write_addr_0_0_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (t59) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 0 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 0 : ℕ)) * 4) % 2 ^ 64) := by
  exact (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).1

private theorem eval_dqa_write_addr_0_0_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t59) (SymTerm.const 4)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 0 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 1 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 4), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_0_0_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t59) (SymTerm.const 8)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 0 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 2 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 8), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_0_0_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t59) (SymTerm.const 12)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 0 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 3 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 12), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_0_1_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (t146) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 1 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 0 : ℕ)) * 4) % 2 ^ 64) := by
  exact (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.1

private theorem eval_dqa_write_addr_0_1_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t146) (SymTerm.const 4)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 1 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 1 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 4), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_0_1_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t146) (SymTerm.const 8)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 1 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 2 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 8), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_0_1_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t146) (SymTerm.const 12)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 1 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 3 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 12), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_0_2_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (t174) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 2 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 0 : ℕ)) * 4) % 2 ^ 64) := by
  exact (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.1

private theorem eval_dqa_write_addr_0_2_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t174) (SymTerm.const 4)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 2 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 1 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 4), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_0_2_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t174) (SymTerm.const 8)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 2 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 2 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 8), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_0_2_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t174) (SymTerm.const 12)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 2 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 3 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 12), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_0_3_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (t201) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 3 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 0 : ℕ)) * 4) % 2 ^ 64) := by
  exact (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.1

private theorem eval_dqa_write_addr_0_3_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t201) (SymTerm.const 4)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 3 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 1 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 4), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_0_3_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t201) (SymTerm.const 8)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 3 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 2 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 8), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_0_3_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t201) (SymTerm.const 12)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 3 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 0 + 4 * (t % 16) + 3 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 12), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_0_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (t228) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 0 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 0 : ℕ)) * 4) % 2 ^ 64) := by
  exact (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.1

private theorem eval_dqa_write_addr_1_0_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t228) (SymTerm.const 4)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 0 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 1 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 4), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_0_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t228) (SymTerm.const 8)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 0 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 2 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 8), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_0_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t228) (SymTerm.const 12)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 0 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 3 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 12), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_1_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (t257) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 1 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 0 : ℕ)) * 4) % 2 ^ 64) := by
  exact (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.1

private theorem eval_dqa_write_addr_1_1_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t257) (SymTerm.const 4)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 1 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 1 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 4), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_1_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t257) (SymTerm.const 8)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 1 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 2 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 8), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_1_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t257) (SymTerm.const 12)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 1 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 3 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 12), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_2_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (t262) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 2 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 0 : ℕ)) * 4) % 2 ^ 64) := by
  exact (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.2.1

private theorem eval_dqa_write_addr_1_2_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t262) (SymTerm.const 4)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 2 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 1 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 4), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_2_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t262) (SymTerm.const 8)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 2 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 2 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 8), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_2_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t262) (SymTerm.const 12)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 2 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 3 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.2.1
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 12), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_3_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (t267) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 3 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 0 : ℕ)) * 4) % 2 ^ 64) := by
  exact (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.2.2

private theorem eval_dqa_write_addr_1_3_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t267) (SymTerm.const 4)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 3 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 1 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.2.2
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 4), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_3_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t267) (SymTerm.const 8)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 3 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 2 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.2.2
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 8), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

private theorem eval_dqa_write_addr_1_3_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} (F : PreFacts L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    {dqaRow : ℤ}
    (hdr : (paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
      (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
        dqaRow = cu_b + 128 * (cid.y : ℤ))) :
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t267) (SymTerm.const 12)) =
      some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * 3 + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
        (cid.z : ℤ) * 128 + (64 * 1 + 4 * (t % 16) + 3 : ℕ)) * 4) % 2 ^ 64) := by
  have hb := (eval_dqa_base_addrs F he hcx hcy hcz ht hdr).2.2.2.2.2.2.2
  rw [evalInt_add64 (bas := .b) hb (evalInt_const env M₀ 12), Int.emod_add_emod]
  congr 1; congr 1; push_cast; ring

set_option maxHeartbeats 8000000 in
private theorem write_dqa_lands_helper {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) (hSafe : SafeFromIssue3162 L M₀ sz) (cuts : CutVal)
    (w : WriteEventSummary) (half s_idx sub : Nat)
    (hh : half < 2) (hs : s_idx < 4) (hsub : sub < 4)
    { site : Nat } { addrTerm rowTerm colTerm wthTerm : SymTerm } { wcta : List (Var × SymTerm) } { wdom : List SymTerm }
    (hrow : ∀ cid t (hcx : cid.x < L.nctaid.x) (ht : t < 256),
      evalInt (cutIterEnv cuts L cid t none 0) M₀ rowTerm = some (64 * (cid.x : ℤ) + dqaClearRow s_idx sub t))
    (hcol : ∀ cid t (ht : t < 256),
      evalInt (cutIterEnv cuts L cid t none 0) M₀ colTerm = some (dqaClearCol half s_idx sub t))
    (haddr : ∀ cid t (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256) (dqaRow : ℤ),
      ((paramInt L 224 .w64 = 0 ∧ dqaRow = (cid.y : ℤ) * paramInt L 196 .w32) ∨
        (∃ cu_b : ℤ, paramInt L 224 .w64 ≠ 0 ∧ 0 ≤ cu_b ∧ cu_b < 2 ^ 31 ∧
          MemRead.intAt? M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some cu_b ∧
          dqaRow = cu_b + 128 * (cid.y : ℤ))) →
      evalInt (cutIterEnv cuts L cid t none 0) M₀ addrTerm =
        some ((paramInt L 504 .w64 + ((dqaRow + 64 * (cid.x : ℤ) + (16 * s_idx + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
          (cid.z : ℤ) * 128 + (64 * half + 4 * (t % 16) + sub : Nat)) * 4) % 2 ^ 64))
    (hw : w = { site := site, guard := t7, addr := addrTerm, bytes := 4, span := 1,
                elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), rowTerm, t22, colTerm] },
                loop := none, atomic := false, writerCta := wcta, writerThread := wthTerm,
                writerInst := [], writerDomain := wdom } := by rfl) :
    summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  subst hw
  intro cid t hgrid
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, hcy_raw, hcz_raw, ht⟩ := hgrid
  have hcy : cid.y < sz.B := F.hgy ▸ hcy_raw
  have hcz : cid.z < sz.H := F.hgz ▸ hcz_raw
  have hcx0 : (0 : ℤ) ≤ cid.x := Nat.cast_nonneg _
  have hcy0 : (0 : ℤ) ≤ cid.y := Nat.cast_nonneg _
  have hcz0 : (0 : ℤ) ≤ cid.z := Nat.cast_nonneg _
  refine ⟨trivial, ?_⟩
  intro iter hiter hgd layout hlay
  obtain rfl : iter = 0 := hiter
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have htile_lt : 64 * (cid.x : ℤ) < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) := by
    have ht7 := eval_t7 F he hcx hcy
    rw [holdsIn_iff_evalInt ht7] at hgd
    split_ifs at hgd <;> omega
  have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy]
  have hcz_v : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcz]
  have ht22 : evalInt env M₀ t22 = some (cid.z : ℤ) := evalInt_cvt_s32_64_nonneg (sd := false) hcz_v hcz0 (by have := F.hH_lt; omega)
  have hrow_ev := hrow cid t hcx ht
  have hcol_ev := hcol cid t ht
  have hidx_ev : (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), rowTerm, t22, colTerm]).indicesAt env M₀ =
      some [(cid.y : ℤ), 64 * (cid.x : ℤ) + dqaClearRow s_idx sub t, (cid.z : ℤ), dqaClearCol half s_idx sub t] :=
    indicesAt_4_eq hcy_v hrow_ev ht22 hcol_ev
  obtain ⟨hm0, hm64, hn0, hn128, hbij_r, hbij_c⟩ := dqaClear_bijection half s_idx sub t hh hs hsub ht
  have hsw : ((16 * s_idx + t / 16 : ℕ) : ℤ) < 64 := by omega
  have hcol_b1 : ((64 * half + 4 * (t % 16) + sub : Nat) : ℤ) < 128 := by omega
  have hcy1 : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast hcy
  have hcz1 : (cid.z : ℤ) + 1 ≤ (sz.H : ℤ) := by exact_mod_cast hcz
  have hH_ne : (sz.H : ℤ) ≠ 0 := by linarith
  have hm_nat : (dqaClearRow s_idx sub t).toNat < 64 ∧ ((dqaClearRow s_idx sub t).toNat : ℤ) = dqaClearRow s_idx sub t :=
    ⟨(Int.toNat_lt hm0).mpr (by exact_mod_cast hm64), Int.toNat_of_nonneg hm0⟩
  have hn_nat : (dqaClearCol half s_idx sub t).toNat < 128 ∧ ((dqaClearCol half s_idx sub t).toNat : ℤ) = dqaClearCol half s_idx sub t :=
    ⟨(Int.toNat_lt hn0).mpr (by exact_mod_cast hn128), Int.toNat_of_nonneg hn0⟩
  have hrowZ : dqAccumRowZ (64 * (cid.x : ℤ) + dqaClearRow s_idx sub t) (dqaClearCol half s_idx sub t) =
      64 * (cid.x : ℤ) + (16 * s_idx + t / 16 : ℕ) := by
    rw [dqAccumRowZ_tile _ _ _ hcx0 hm0 hm64, hbij_r]
  have hcolZ : dqAccumColZ (64 * (cid.x : ℤ) + dqaClearRow s_idx sub t) (dqaClearCol half s_idx sub t) =
      (64 * half + 4 * (t % 16) + sub : Nat) := by
    rw [dqAccumColZ_tile _ _ _ hcx0 hm0 hm64, hbij_c]
  obtain ⟨view, hv1, f_layout, hfl, hinSh, hdqa_z, hdqa_nz⟩ := eval_dqa_out_view F hlay
  obtain ⟨view0, hv0, f0, hfl0, hinSh0, hdp_z, hdp_nz⟩ := eval_dpsum_view F hlay
  refine ⟨view, hv1, f_layout, hfl, _, hidx_ev, ?_⟩
  by_cases hcu : paramInt L 224 .w64 = 0
  · obtain ⟨hhasBuf, hbufCell, heval_e⟩ := hdqa_z hcu
    obtain ⟨hseq_all, hdqa_mem⟩ := F.h_cu_zero hcu
    have htile_rnd := cta_tile_le_lqrnd F htile_lt
    let c : ℤ := ((cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + (16 * s_idx + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
      (cid.z : ℤ) * 128 + (64 * half + 4 * (t % 16) + sub : Nat)
    have hlqr_nn : 0 ≤ paramInt L 196 .w32 := le_of_lt F.hlqrnd.2.1
    have hrow_lt : (cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + (16 * s_idx + t / 16 : ℕ) <
        (sz.B : ℤ) * paramInt L 196 .w32 := by nlinarith
    have hc0 : 0 ≤ c := by dsimp only [c]; positivity
    have hcn : c < ((sz.B : ℤ) * paramInt L 196 .w32) * (sz.H : ℤ) * 128 := by
      dsimp only [c]; nlinarith
    let p := paramInt L 504 .w64 + c * 4
    have hp0 : 0 ≤ p := by dsimp only [p]; linarith [F.hp_dqa.1, hc0]
    have hp64 : p + 4 ≤ 2 ^ 64 := by dsimp only [p]; linarith
    refine ⟨_, haddr cid t hcx hcy hcz ht ((cid.y : ℤ) * paramInt L 196 .w32) (Or.inl ⟨hcu, rfl⟩), Nat.zero_lt_one, rfl, ?_⟩
    by_cases hin : 64 * (cid.x : ℤ) + dqaClearRow s_idx sub t < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ dqaClearCol half s_idx sub t < (sz.D : ℤ)
    · left
      rw [forall_lt_one_iff]
      simp only [bumpLast, Nat.cast_zero, add_zero]
      refine ⟨(hinSh _ _ _ _).mpr ⟨⟨hcy0, by exact_mod_cast hcy⟩, ⟨by linarith, by simpa [Int.toNat_natCast] using hin.1⟩, ⟨hcz0, by exact_mod_cast hcz⟩, ⟨hn0, hin.2⟩⟩, ?_⟩
      intro e he
      have hev := heval_e e (cid.y : ℤ) (64 * (cid.x : ℤ) + dqaClearRow s_idx sub t) (cid.z : ℤ) (dqaClearCol half s_idx sub t) he
      rw [hrowZ, hcolZ] at hev
      have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float .fp32)) := by
        convert hev using 3; dsimp only [p, c]; ring
      exact ⟨p, .float .fp32, .w32, hev', rfl, rfl, by simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, p, c], Or.inl (by simp)⟩
    · right
      refine ⟨hhasBuf, ?_⟩
      rw [forall_lt_one_iff]
      simp only [bumpLast, Nat.cast_zero, add_zero]
      have hnotIn : ¬ view.shape.InShape [(cid.y : ℤ), 64 * (cid.x : ℤ) + dqaClearRow s_idx sub t, (cid.z : ℤ), dqaClearCol half s_idx sub t] := by
        rw [hinSh]
        rintro ⟨hb', hi', hh', hd'⟩
        simp only [Int.toNat_natCast] at hi'
        exact hin ⟨hi'.2, hd'.2⟩
      refine ⟨hnotIn, p, .w32, hbufCell c hc0 hcn, rfl, by simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, p, c], Or.inl (by simp), ?_⟩
      intro k' o ho' e' q wo hcell'
      dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
      rw [F.h_clear] at hlay; injection hlay with hlay_eq'; subst hlay_eq'
      injection hv0 with hv0_eq; subst hv0_eq
      injection hv1 with hv1_eq; subst hv1_eq
      rcases k' with _ | _ | k'
      · injection ho' with ho_eq; subst ho_eq
        rcases hcell' with ⟨fo, hfo, target, hev', hwt'⟩
        rw [hfl0] at hfo; injection hfo with hfo_eq; subst hfo_eq
        rcases e' with ⟨b', h', i', ⟨⟩⟩
        have hev0 := (hdp_z hcu).2.2 ⟨b', h', i', ⟨⟩⟩ b' h' i' rfl
        dsimp only [MemSpec.of, memSpec] at hev'
        have hptr := Option.some.inj (hev'.symm.trans hev0)
        injection hptr with hq_eq htg_eq; subst hq_eq htg_eq
        injection hwt' with hwo_eq; subst hwo_eq
        have hdisj := (hSafe.2.2.2 F.h_clear)
        simp only [allocDpsum, allocDqa, hcu, ↓reduceIte] at hdisj
        have hi'_lqrnd_b : 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + 64 ≤ paramInt L 196 .w32 :=
          cta_tile_le_lqrnd F (b := b') (mul64_div_lt i'.isLt)
        have hi'_decomp : (i' : ℤ) = 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + (((i' : ℕ) % 64 : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod (i' : ℕ) 64).symm
        have hi'_mod64 : (((i' : ℕ) % 64 : ℕ) : ℤ) < 64 := by
          exact_mod_cast Nat.mod_lt (i' : ℕ) (by decide : 0 < 64)
        have hi'_lt : (i' : ℤ) < paramInt L 196 .w32 := by linarith
        have hidx0_nn : 0 ≤ ((b' : ℤ) * (sz.H : ℤ) + (h' : ℤ)) * paramInt L 196 .w32 + (i' : ℤ) := by positivity
        have hidx0_lt : ((b' : ℤ) * (sz.H : ℤ) + (h' : ℤ)) * paramInt L 196 .w32 + (i' : ℤ) <
            (sz.B : ℤ) * (sz.H : ℤ) * paramInt L 196 .w32 := by
          have hb1 : (b' : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast b'.isLt
          have hh1 : (h' : ℤ) + 1 ≤ (sz.H : ℤ) := by exact_mod_cast h'.isLt
          have hbh1 : (b' : ℤ) * (sz.H : ℤ) + (h' : ℤ) + 1 ≤ (sz.B : ℤ) * (sz.H : ℤ) := by nlinarith
          nlinarith
        dsimp only [Width.bytes, p]
        exact disj_4bytes hc0 hcn hidx0_nn hidx0_lt hdisj.symm
      · injection ho' with ho_eq; subst ho_eq
        rcases hcell' with ⟨fo, hfo, target, hev', hwt'⟩
        rw [hfl] at hfo; injection hfo with hfo_eq; subst hfo_eq
        rcases e' with ⟨b', i', h', d', ⟨⟩⟩
        have hev1 := heval_e ⟨b', i', h', d', ⟨⟩⟩ b' i' h' d' rfl
        dsimp only [MemSpec.of, memSpec] at hev'
        have hptr := Option.some.inj (hev'.symm.trans hev1)
        injection hptr with hq_eq htg_eq; subst hq_eq htg_eq
        injection hwt' with hwo_eq; subst hwo_eq
        dsimp only [Width.bytes, p]
        suffices hc_ne : c ≠ ((b' : ℤ) * paramInt L 196 .w32 + dqAccumRowZ i' d') * ((sz.H : ℤ) * 128) + (h' : ℤ) * 128 + dqAccumColZ i' d' from ne_mul4_disj hc_ne
        intro hc_eq
        have hd'_128 : (d' : ℕ) < 128 := Nat.lt_of_lt_of_le d'.isLt F.hD_bounds.2.1
        have hi'_mod : (i' : ℕ) % 64 < 64 := Nat.mod_lt _ (by decide)
        obtain ⟨hr'0, hr'64_n, hc'0, hc'128_n, _, _, _, _, _, _, _, _⟩ := dqaClear_inv ((i' : ℕ) % 64) d' hi'_mod hd'_128
        have hr'64 : dqAccumRowZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) < 64 := int_lt_of_toNat_lt hr'0 hr'64_n
        have hc'128 : dqAccumColZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) < 128 := int_lt_of_toNat_lt hc'0 hc'128_n
        have hdecomp : (i' : ℤ) = 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + (((i' : ℕ) % 64 : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod (i' : ℕ) 64).symm
        have hrowZ' : dqAccumRowZ (i' : ℤ) (d' : ℤ) = 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + dqAccumRowZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by
          conv_lhs => rw [hdecomp]
          exact dqAccumRowZ_tile _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hi'_mod)
        have hcolZ' : dqAccumColZ (i' : ℤ) (d' : ℤ) = dqAccumColZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by
          conv_lhs => rw [hdecomp]
          exact dqAccumColZ_tile _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hi'_mod)
        have hi'_lqrnd : 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + 64 ≤ paramInt L 196 .w32 :=
          cta_tile_le_lqrnd F (b := b') (mul64_div_lt i'.isLt)
        have hcol_b2 : dqAccumColZ (i' : ℤ) (d' : ℤ) < 128 := by rw [hcolZ']; exact hc'128
        have hcol_nn2 : 0 ≤ dqAccumColZ (i' : ℤ) (d' : ℤ) := by rw [hcolZ']; exact hc'0
        dsimp only [c] at hc_eq
        have hcol_eq : ((64 * half + 4 * (t % 16) + sub : Nat) : ℤ) = dqAccumColZ (i' : ℤ) (d' : ℤ) := by
          have hm128 := congrArg (· % 128) hc_eq
          rw [show ((cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + ↑(16 * s_idx + t / 16)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + ↑(64 * half + 4 * (t % 16) + sub) =
                ↑(64 * half + 4 * (t % 16) + sub) + (((cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + ↑(16 * s_idx + t / 16)) * (sz.H : ℤ) + (cid.z : ℤ)) * 128 by ring,
              show ((b' : ℤ) * paramInt L 196 .w32 + dqAccumRowZ ↑i' ↑d') * ((sz.H : ℤ) * 128) + (h' : ℤ) * 128 + dqAccumColZ ↑i' ↑d' =
                dqAccumColZ ↑i' ↑d' + (((b' : ℤ) * paramInt L 196 .w32 + dqAccumRowZ ↑i' ↑d') * (sz.H : ℤ) + (h' : ℤ)) * 128 by ring,
              Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
              Int.emod_eq_of_lt (Nat.cast_nonneg _) hcol_b1, Int.emod_eq_of_lt hcol_nn2 hcol_b2] at hm128
          exact hm128
        have hh_lt1 : (cid.z : ℤ) < (sz.H : ℤ) := by exact_mod_cast hcz
        have hh_lt2 : (h' : ℤ) < (sz.H : ℤ) := by exact_mod_cast h'.isLt
        have hhead_eq : (cid.z : ℤ) = (h' : ℤ) ∧
            (cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + (16 * s_idx + t / 16 : ℕ) =
              (b' : ℤ) * paramInt L 196 .w32 + dqAccumRowZ (i' : ℤ) (d' : ℤ) := by
          have hdiv128 : ((cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + (16 * s_idx + t / 16 : ℕ)) * (sz.H : ℤ) + (cid.z : ℤ) =
              ((b' : ℤ) * paramInt L 196 .w32 + dqAccumRowZ (i' : ℤ) (d' : ℤ)) * (sz.H : ℤ) + (h' : ℤ) := by linarith
          have hrem_h : (cid.z : ℤ) = (h' : ℤ) := by
            have := congrArg (· % (sz.H : ℤ)) hdiv128
            rw [add_comm _ (cid.z : ℤ), add_comm _ (h' : ℤ)] at this
            simp only [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hcz0 hh_lt1,
              Int.emod_eq_of_lt (Nat.cast_nonneg _) hh_lt2] at this
            exact this
          have hmul_eq : ((cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + (16 * s_idx + t / 16 : ℕ)) * (sz.H : ℤ) =
              ((b' : ℤ) * paramInt L 196 .w32 + dqAccumRowZ (i' : ℤ) (d' : ℤ)) * (sz.H : ℤ) := by linarith
          exact ⟨hrem_h, mul_right_cancel₀ hH_ne hmul_eq⟩
        have hr_in1 : 0 ≤ 64 * (cid.x : ℤ) + ((16 * s_idx + t / 16 : ℕ) : ℤ) ∧
            64 * (cid.x : ℤ) + ((16 * s_idx + t / 16 : ℕ) : ℤ) < paramInt L 196 .w32 := ⟨by positivity, by linarith⟩
        have hq_nn0 : (0 : ℤ) ≤ (((i' : ℕ) / 64 : ℕ) : ℤ) := Nat.cast_nonneg _
        have hr_in2 : 0 ≤ dqAccumRowZ (i' : ℤ) (d' : ℤ) ∧ dqAccumRowZ (i' : ℤ) (d' : ℤ) < paramInt L 196 .w32 := by
          rw [hrowZ']; exact ⟨by linarith, by linarith⟩
        have hrem_lqr := congrArg (· % paramInt L 196 .w32) hhead_eq.2
        rw [show (cid.y : ℤ) * paramInt L 196 .w32 + 64 * (cid.x : ℤ) + ↑(16 * s_idx + t / 16) =
            (64 * (cid.x : ℤ) + ↑(16 * s_idx + t / 16)) + (cid.y : ℤ) * paramInt L 196 .w32 by ring,
            show (b' : ℤ) * paramInt L 196 .w32 + dqAccumRowZ ↑i' ↑d' =
            dqAccumRowZ ↑i' ↑d' + (b' : ℤ) * paramInt L 196 .w32 by ring,
            Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt hr_in1.1 hr_in1.2, Int.emod_eq_of_lt hr_in2.1 hr_in2.2] at hrem_lqr
        have hb_eq : cid.y = (b' : ℕ) := by
          have hbmul : (cid.y : ℤ) * paramInt L 196 .w32 = (b' : ℤ) * paramInt L 196 .w32 := by linarith [hhead_eq.2, hrem_lqr]
          exact Int.ofNat.inj (mul_right_cancel₀ (ne_of_gt F.hlqrnd.2.1) hbmul)
        rw [hrowZ'] at hrem_lqr
        have hcx_eq : (cid.x : ℤ) = (((i' : ℕ) / 64 : ℕ) : ℤ) :=
          eq_of_mul64_band (Nat.cast_nonneg _) hsw hr'0 hr'64 hrem_lqr
        have hsub_r : dqAccumRowZ (dqaClearRow s_idx sub t) (dqaClearCol half s_idx sub t) =
            dqAccumRowZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by linarith [hbij_r, hrem_lqr, hcx_eq]
        have hsub_c : dqAccumColZ (dqaClearRow s_idx sub t) (dqaClearCol half s_idx sub t) =
            dqAccumColZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by linarith [hbij_c, hcol_eq, hcolZ']
        rw [← hm_nat.2, ← hn_nat.2] at hsub_r hsub_c
        obtain ⟨hm_eq, hn_eq⟩ := dqAccum_inj_tile _ _ _ _ hm_nat.1 hn_nat.1 hi'_mod hd'_128 hsub_r hsub_c
        have hii_eq : 64 * (cid.x : ℤ) + dqaClearRow s_idx sub t = (i' : ℤ) := by
          rw [← hm_nat.2, hm_eq, hcx_eq]; exact hdecomp.symm
        have hdi_eq : dqaClearCol half s_idx sub t = (d' : ℤ) := by rw [← hn_nat.2, hn_eq]
        have hb_fin : (⟨cid.y, hcy⟩ : Fin sz.B) = b' := Fin.ext hb_eq
        rw [hb_fin] at hin
        exact hin ⟨by rw [hii_eq]; exact_mod_cast i'.isLt, by rw [hdi_eq]; exact_mod_cast d'.isLt⟩
      · nomatch ho'
  · obtain ⟨_, _, tq_raw, h212, htq_eq, hdqa_mem, hall_b⟩ := F.h_cu_nz hcu
    obtain ⟨hhasBuf, hbufCell, heval_e⟩ := hdqa_nz tq_raw hcu h212
    obtain ⟨cu_b, cu_b1, hint0, _, hint1, _, hc0_b, hle_cu, hc1_31, hc1_tq, hdiff, _⟩ := hall_b ⟨cid.y, hcy⟩
    simp only [Fin.val_mk] at hint0 hint1
    have hcu_31 : cu_b < 2 ^ 31 := lt_of_le_of_lt hle_cu hc1_31
    have hBpos : 0 < sz.B := Nat.lt_of_le_of_lt (Nat.zero_le _) hcy
    have htq_val := htq_eq hBpos
    let allocR : ℤ := signedBits .w32 tq_raw + 128 * (sz.B : ℤ)
    let c : ℤ := ((cu_b + 128 * (cid.y : ℤ)) + 64 * (cid.x : ℤ) + (16 * s_idx + t / 16 : ℕ)) * ((sz.H : ℤ) * 128) +
      (cid.z : ℤ) * 128 + (64 * half + 4 * (t % 16) + sub : Nat)
    have hrow_lt : (cu_b + 128 * (cid.y : ℤ)) + 64 * (cid.x : ℤ) + (16 * s_idx + t / 16 : ℕ) < allocR := by
      dsimp only [allocR]; linarith
    have hc0 : 0 ≤ c := by dsimp only [c]; positivity
    have hcn : c < allocR * (sz.H : ℤ) * 128 := by
      dsimp only [c]; nlinarith
    let p := paramInt L 504 .w64 + c * 4
    have hp0 : 0 ≤ p := by dsimp only [p]; linarith [F.hp_dqa.1, hc0]
    have hp64 : p + 4 ≤ 2 ^ 64 := by dsimp only [p]; linarith
    refine ⟨_, haddr cid t hcx hcy hcz ht (cu_b + 128 * (cid.y : ℤ)) (Or.inr ⟨cu_b, hcu, hc0_b, hcu_31, hint0, rfl⟩), Nat.zero_lt_one, rfl, ?_⟩
    by_cases hin : 64 * (cid.x : ℤ) + dqaClearRow s_idx sub t < (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) ∧ dqaClearCol half s_idx sub t < (sz.D : ℤ)
    · left
      rw [forall_lt_one_iff]
      simp only [bumpLast, Nat.cast_zero, add_zero]
      refine ⟨(hinSh _ _ _ _).mpr ⟨⟨hcy0, by exact_mod_cast hcy⟩, ⟨by linarith, by simpa [Int.toNat_natCast] using hin.1⟩, ⟨hcz0, by exact_mod_cast hcz⟩, ⟨hn0, hin.2⟩⟩, ?_⟩
      intro e he
      have hev := heval_e e (cid.y : ℤ) (64 * (cid.x : ℤ) + dqaClearRow s_idx sub t) (cid.z : ℤ) (dqaClearCol half s_idx sub t) cu_b he hc0_b hcu_31 hint0
      rw [hrowZ, hcolZ] at hev
      have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float .fp32)) := by
        convert hev using 3; dsimp only [p, c]; ring
      exact ⟨p, .float .fp32, .w32, hev', rfl, rfl, by simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, p, c], Or.inl (by simp)⟩
    · right
      refine ⟨hhasBuf, ?_⟩
      rw [forall_lt_one_iff]
      simp only [bumpLast, Nat.cast_zero, add_zero]
      have hnotIn : ¬ view.shape.InShape [(cid.y : ℤ), 64 * (cid.x : ℤ) + dqaClearRow s_idx sub t, (cid.z : ℤ), dqaClearCol half s_idx sub t] := by
        rw [hinSh]
        rintro ⟨hb', hi', hh', hd'⟩
        simp only [Int.toNat_natCast] at hi'
        exact hin ⟨hi'.2, hd'.2⟩
      refine ⟨hnotIn, p, .w32, hbufCell c hc0 hcn, rfl, by simp only [Width.bytes, Nat.cast_zero, zero_mul, sub_zero, p, c], Or.inl (by simp), ?_⟩
      intro k' o ho' e' q wo hcell'
      dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
      rw [F.h_clear] at hlay; injection hlay with hlay_eq'; subst hlay_eq'
      injection hv0 with hv0_eq; subst hv0_eq
      injection hv1 with hv1_eq; subst hv1_eq
      rcases k' with _ | _ | k'
      · injection ho' with ho_eq; subst ho_eq
        rcases hcell' with ⟨fo, hfo, target, hev', hwt'⟩
        rw [hfl0] at hfo; injection hfo with hfo_eq; subst hfo_eq
        rcases e' with ⟨b', h', i', ⟨⟩⟩
        obtain ⟨cu_b', cu_b1', hint0', _, hint1', _, hc0_b', hle_cu', hc1_31', hc1_tq', hdiff', _⟩ := hall_b b'
        have hev0 := (hdp_nz tq_raw hcu h212).2.2 ⟨b', h', i', ⟨⟩⟩ b' h' i' cu_b' rfl hc0_b' (lt_of_le_of_lt hle_cu' hc1_31') hint0'
        dsimp only [MemSpec.of, memSpec] at hev'
        have hptr := Option.some.inj (hev'.symm.trans hev0)
        injection hptr with hq_eq htg_eq; subst hq_eq htg_eq
        injection hwt' with hwo_eq; subst hwo_eq
        have hp212_eq : paramInt L 212 .w32 = tq_raw := by simp [paramInt, Mem.intAt?, h212]
        have hdisj := (hSafe.2.2.2 F.h_clear)
        simp only [allocDpsum, allocDqa, hcu, ↓reduceIte, hp212_eq] at hdisj
        have hb1 : (b' : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast b'.isLt
        have hh1 : (h' : ℤ) + 1 ≤ (sz.H : ℤ) := by exact_mod_cast h'.isLt
        have hi'_lt_z : (i' : ℤ) < (sz.seqlen_q b' : ℤ) := by exact_mod_cast i'.isLt
        have hrow0 : 128 * (b' : ℤ) + (i' : ℤ) + cu_b' < allocR := by dsimp only [allocR]; linarith
        have hb'_nn : (0 : ℤ) ≤ (b' : ℤ) := Nat.cast_nonneg _
        have hi'_nn : (0 : ℤ) ≤ (i' : ℤ) := Nat.cast_nonneg _
        have hallocR_nn : 0 ≤ allocR := by linarith
        have hidx0_nn : 0 ≤ (h' : ℤ) * allocR + 128 * (b' : ℤ) + (i' : ℤ) + cu_b' := by positivity
        have hidx0_lt : (h' : ℤ) * allocR + 128 * (b' : ℤ) + (i' : ℤ) + cu_b' < (sz.H : ℤ) * allocR := by nlinarith
        dsimp only [allocR] at hcn hidx0_nn hidx0_lt
        dsimp only [Width.bytes, p]
        exact disj_4bytes hc0 hcn hidx0_nn hidx0_lt hdisj.symm
      · injection ho' with ho_eq; subst ho_eq
        rcases hcell' with ⟨fo, hfo, target, hev', hwt'⟩
        rw [hfl] at hfo; injection hfo with hfo_eq; subst hfo_eq
        rcases e' with ⟨b', i', h', d', ⟨⟩⟩
        obtain ⟨cu_b', cu_b1', hint0', _, hint1', _, hc0_b', hle_cu', hc1_31', hc1_tq', hdiff', _⟩ := hall_b b'
        have hev1 := heval_e ⟨b', i', h', d', ⟨⟩⟩ b' i' h' d' cu_b' rfl hc0_b' (lt_of_le_of_lt hle_cu' hc1_31') hint0'
        dsimp only [MemSpec.of, memSpec] at hev'
        have hptr := Option.some.inj (hev'.symm.trans hev1)
        injection hptr with hq_eq htg_eq; subst hq_eq htg_eq
        injection hwt' with hwo_eq; subst hwo_eq
        dsimp only [Width.bytes, p]
        suffices hc_ne : c ≠ ((cu_b' + 128 * (b' : ℤ)) + dqAccumRowZ i' d') * ((sz.H : ℤ) * 128) + (h' : ℤ) * 128 + dqAccumColZ i' d' from ne_mul4_disj hc_ne
        intro hc_eq
        have hd'_128 : (d' : ℕ) < 128 := Nat.lt_of_lt_of_le d'.isLt F.hD_bounds.2.1
        have hi'_mod : (i' : ℕ) % 64 < 64 := Nat.mod_lt _ (by decide)
        obtain ⟨hr'0, hr'64_n, hc'0, hc'128_n, _, _, _, _, _, _, _, _⟩ := dqaClear_inv ((i' : ℕ) % 64) d' hi'_mod hd'_128
        have hr'64 : dqAccumRowZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) < 64 := int_lt_of_toNat_lt hr'0 hr'64_n
        have hc'128 : dqAccumColZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) < 128 := int_lt_of_toNat_lt hc'0 hc'128_n
        have hdecomp : (i' : ℤ) = 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + (((i' : ℕ) % 64 : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod (i' : ℕ) 64).symm
        have hrowZ' : dqAccumRowZ (i' : ℤ) (d' : ℤ) = 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + dqAccumRowZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by
          conv_lhs => rw [hdecomp]
          exact dqAccumRowZ_tile _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hi'_mod)
        have hcolZ' : dqAccumColZ (i' : ℤ) (d' : ℤ) = dqAccumColZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by
          conv_lhs => rw [hdecomp]
          exact dqAccumColZ_tile _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hi'_mod)
        have hcol_b2 : dqAccumColZ (i' : ℤ) (d' : ℤ) < 128 := by rw [hcolZ']; exact hc'128
        have hcol_nn2 : 0 ≤ dqAccumColZ (i' : ℤ) (d' : ℤ) := by rw [hcolZ']; exact hc'0
        dsimp only [c] at hc_eq
        have hcol_eq : ((64 * half + 4 * (t % 16) + sub : Nat) : ℤ) = dqAccumColZ (i' : ℤ) (d' : ℤ) := by
          have hm128 := congrArg (· % 128) hc_eq
          rw [show ((cu_b + 128 * (cid.y : ℤ) + 64 * (cid.x : ℤ) + ↑(16 * s_idx + t / 16)) * ((sz.H : ℤ) * 128) + (cid.z : ℤ) * 128 + ↑(64 * half + 4 * (t % 16) + sub)) =
                ↑(64 * half + 4 * (t % 16) + sub) + ((cu_b + 128 * (cid.y : ℤ) + 64 * (cid.x : ℤ) + ↑(16 * s_idx + t / 16)) * (sz.H : ℤ) + (cid.z : ℤ)) * 128 by ring,
              show (((cu_b' + 128 * (b' : ℤ)) + dqAccumRowZ ↑i' ↑d') * ((sz.H : ℤ) * 128) + (h' : ℤ) * 128 + dqAccumColZ ↑i' ↑d') =
                dqAccumColZ ↑i' ↑d' + (((cu_b' + 128 * (b' : ℤ)) + dqAccumRowZ ↑i' ↑d') * (sz.H : ℤ) + (h' : ℤ)) * 128 by ring,
              Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
              Int.emod_eq_of_lt (Nat.cast_nonneg _) hcol_b1, Int.emod_eq_of_lt hcol_nn2 hcol_b2] at hm128
          exact hm128
        have hh_lt1 : (cid.z : ℤ) < (sz.H : ℤ) := by exact_mod_cast hcz
        have hh_lt2 : (h' : ℤ) < (sz.H : ℤ) := by exact_mod_cast h'.isLt
        have hdiv128 : ((cu_b + 128 * (cid.y : ℤ) + 64 * (cid.x : ℤ) + (16 * s_idx + t / 16 : ℕ)) * (sz.H : ℤ) + (cid.z : ℤ)) =
            ((cu_b' + 128 * (b' : ℤ) + dqAccumRowZ (i' : ℤ) (d' : ℤ)) * (sz.H : ℤ) + (h' : ℤ)) := by linarith
        have hrem_h : (cid.z : ℤ) = (h' : ℤ) := by
          have := congrArg (· % (sz.H : ℤ)) hdiv128
          rw [add_comm _ (cid.z : ℤ), add_comm _ (h' : ℤ)] at this
          simp only [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hcz0 hh_lt1,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) hh_lt2] at this
          exact this
        have hrow_tot : cu_b + 128 * (cid.y : ℤ) + 64 * (cid.x : ℤ) + (16 * s_idx + t / 16 : ℕ) =
            cu_b' + 128 * (b' : ℤ) + dqAccumRowZ (i' : ℤ) (d' : ℤ) :=
          mul_right_cancel₀ hH_ne (by linarith)
        rcases lt_trichotomy cid.y (b' : ℕ) with hlt_b | hb_eq | hgt_b
        · have hmono := cu_mono F hcu (cid.y + 1) (b' : ℕ) hlt_b (Nat.le_of_lt b'.isLt) cu_b1 cu_b' (by simpa [Nat.cast_add, Nat.cast_one] using hint1) hint0'
          have hq_nn : (0 : ℤ) ≤ (((i' : ℕ) / 64 : ℕ) : ℤ) := Nat.cast_nonneg _
          have hr2_nn : 0 ≤ dqAccumRowZ (i' : ℤ) (d' : ℤ) := by rw [hrowZ']; linarith
          have hy_lt : (cid.y : ℤ) + 1 ≤ (b' : ℤ) := by exact_mod_cast hlt_b
          exact varlen_row_lt_contra hdiff htile_lt hsw hr2_nn hy_lt hmono hrow_tot
        · have hb_fin : (⟨cid.y, hcy⟩ : Fin sz.B) = b' := Fin.ext hb_eq
          rw [hb_eq] at hint0 hrow_tot
          rw [hint0] at hint0'; injection hint0' with hcu_eq; subst hcu_eq
          rw [hrowZ'] at hrow_tot
          have h64_eq : 64 * (cid.x : ℤ) + ((16 * s_idx + t / 16 : ℕ) : ℤ) =
              64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + dqAccumRowZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by linarith
          have hcx_eq : (cid.x : ℤ) = (((i' : ℕ) / 64 : ℕ) : ℤ) :=
            eq_of_mul64_band (Nat.cast_nonneg _) hsw hr'0 hr'64 h64_eq
          have hsub_r : dqAccumRowZ (dqaClearRow s_idx sub t) (dqaClearCol half s_idx sub t) =
              dqAccumRowZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by linarith [hbij_r, h64_eq, hcx_eq]
          have hsub_c : dqAccumColZ (dqaClearRow s_idx sub t) (dqaClearCol half s_idx sub t) =
              dqAccumColZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) := by linarith [hbij_c, hcol_eq, hcolZ']
          rw [← hm_nat.2, ← hn_nat.2] at hsub_r hsub_c
          obtain ⟨hm_eq, hn_eq⟩ := dqAccum_inj_tile _ _ _ _ hm_nat.1 hn_nat.1 hi'_mod hd'_128 hsub_r hsub_c
          have hii_eq : 64 * (cid.x : ℤ) + dqaClearRow s_idx sub t = (i' : ℤ) := by
            rw [← hm_nat.2, hm_eq, hcx_eq]; exact hdecomp.symm
          have hdi_eq : dqaClearCol half s_idx sub t = (d' : ℤ) := by rw [← hn_nat.2, hn_eq]
          rw [hb_fin] at hin
          exact hin ⟨by rw [hii_eq]; exact_mod_cast i'.isLt, by rw [hdi_eq]; exact_mod_cast d'.isLt⟩
        · have hmono := cu_mono F hcu ((b' : ℕ) + 1) cid.y hgt_b (Nat.le_of_lt hcy) cu_b1' cu_b (by simpa [Nat.cast_add, Nat.cast_one] using hint1') hint0
          have hr1_nn : 0 ≤ 64 * (cid.x : ℤ) + ((16 * s_idx + t / 16 : ℕ) : ℤ) := by positivity
          have hy_gt : (b' : ℤ) + 1 ≤ (cid.y : ℤ) := by exact_mod_cast hgt_b
          have heq_gt : cu_b' + 128 * (b' : ℤ) + 64 * (((i' : ℕ) / 64 : ℕ) : ℤ) + dqAccumRowZ (((i' : ℕ) % 64 : ℕ) : ℤ) (d' : ℤ) =
              cu_b + 128 * (cid.y : ℤ) + (64 * (cid.x : ℤ) + ((16 * s_idx + t / 16 : ℕ) : ℤ)) := by
            rw [hrowZ'] at hrow_tot; linarith
          exact varlen_row_lt_contra hdiff' (mul64_div_lt i'.isLt) hr'64 hr1_nn hy_gt hmono heq_gt
      · nomatch ho'


set_option maxHeartbeats 8000000 in
theorem writes_land_under_safe3162 :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeFromIssue3162 L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes, summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  intro L M₀ sz s i cuts hSafe hL hM _ hpre _ w hw
  by_cases hnx : 0 < L.nctaid.x
  swap
  · intro cid t hgrid; exact absurd hgrid.1 (by omega)
  have F := launch_pre_facts hL hM hpre (lq_pos_of_nctaid_pos hL hpre hnx)
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact write_dpsum_lands_helper F hSafe cuts _ 0 _ _ _ _ _ _ _ (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · exact write_dpsum_lands_helper F hSafe cuts _ 1 _ _ _ _ _ _ _ (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 0 0 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_0_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_0_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_0_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 0 1 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_0_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_0_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_0_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 0 2 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_0_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_0_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_0_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 0 3 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_0_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_0_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_0_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 1 0 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_1_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_1_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_1_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 1 1 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_1_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_1_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_1_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 1 2 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_1_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_1_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_1_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 1 3 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_1_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_1_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_1_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 2 0 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_2_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_2_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_2_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 2 1 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_2_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_2_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_2_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 2 2 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_2_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_2_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_2_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 2 3 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_2_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_2_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_2_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 3 0 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_3_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_3_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_3_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 3 1 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_3_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_3_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_3_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 3 2 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_3_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_3_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_3_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 0 3 3 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_3_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_3_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_0_3_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 0 0 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_0_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_0_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_0_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 0 1 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_0_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_0_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_0_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 0 2 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_0_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_0_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_0_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 0 3 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_0_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_0_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_0_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 1 0 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_1_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_1_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_1_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 1 1 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_1_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_1_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_1_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 1 2 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_1_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_1_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_1_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 1 3 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_1_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_1_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_1_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 2 0 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_2_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_2_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_2_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 2 1 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_2_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_2_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_2_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 2 2 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_2_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_2_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_2_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 2 3 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_2_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_2_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_2_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 3 0 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_3_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_3_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_3_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 3 1 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_3_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_3_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_3_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 3 2 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_3_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_3_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_3_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)
  · refine write_dqa_lands_helper F hSafe cuts _ 1 3 3 (by decide) (by decide) (by decide)
      (fun cid t hcx ht => eval_dqa_row_3_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_3_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
      (fun cid t hcx hcy hcz ht dr hdr => eval_dqa_write_addr_1_3_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx hcy hcz ht hdr)

private theorem idx_ne_nil_of_cons {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : Nat}
    {a : SymTerm} {rest : List SymTerm} {idx : List ℤ}
    (h : (ViewElem.mk v (a :: rest)).indicesAt env M₀ = some idx) :
    idx ≠ [] ∧ (1 : ℤ) ∣ idx.getLastD 0 := by
  simp only [ViewElem.indicesAt, List.mapM_cons, Option.bind_eq_bind] at h
  rcases ha : evalInt env M₀ a with _ | va <;> simp [ha] at h
  rcases hr : rest.mapM (evalInt env M₀) with _ | vr <;> simp [hr] at h
  subst h; exact ⟨List.cons_ne_nil _ _, one_dvd _⟩

private theorem write_mem_props {w : WriteEventSummary} (hw : w ∈ summary.writes) :
    w.span = 1 ∧ w.bytes = 4 ∧ (w.elem.view = 0 ∨ w.elem.view = 1) ∧ ∃ v a rest, w.elem = ViewElem.mk v (a :: rest) := by
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, Or.inl rfl, _, _, _, rfl⟩
  · exact ⟨rfl, rfl, Or.inl rfl, _, _, _, rfl⟩
  all_goals exact ⟨rfl, rfl, Or.inr rfl, _, _, _, rfl⟩

private theorem dpsum_bufferCell_range {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {o} (ho : layout.outputs[0]? = some o := by rfl)
    {p : ℤ} {wt : Width} (hbc : o.BufferCell params binding L p wt) :
    ∃ c : ℤ, 0 ≤ c ∧ c < allocDpsum L sz ∧ p = paramInt L 624 .w64 + c * 4 ∧ wt = .w32 := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
  rw [F.h_clear] at hlay; injection hlay with hlay_eq; subst hlay_eq
  injection ho with ho_eq; subst ho_eq
  rcases hbc with ⟨name, hbuf, _⟩ | ⟨base, target, n, halloc, hwt, c, hc0, hcn, hp_eq⟩
  · cases hbuf
  · have hs176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
      rw [F.h_b]; exact signedBits_w32_of_lt (by have := F.hB_lt; omega)
    have hs196 : signedBits .w32 (paramInt L 196 .w32) = paramInt L 196 .w32 := signedBits_w32_of_lt F.hlqrnd.2.2
    have hs96 : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
      rw [F.h_h]; exact signedBits_w32_of_lt (by have := F.hH_lt; omega)
    dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of] at halloc
    by_cases hcu : paramInt L 224 .w64 = 0
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_624, F.hint_224, F.hint_176, F.hint_96, F.hint_196, hcu, hs176, hs96, hs196] at halloc
      rcases halloc with ⟨rfl, rfl, rfl⟩
      injection hwt with hwt_eq; subst hwt_eq
      exact ⟨c, hc0, by simpa [allocDpsum, hcu] using hcn, hp_eq, rfl⟩
    · obtain ⟨_, _, tq_raw, h212, _, _, _⟩ := F.h_cu_nz hcu
      have hp212 : paramInt L 212 .w32 = tq_raw := by simp [paramInt, Mem.intAt?, h212]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_624, F.hint_224, F.hint_176, F.hint_96, h212, hcu, hs176, hs96] at halloc
      rcases halloc with ⟨rfl, rfl, rfl⟩
      injection hwt with hwt_eq; subst hwt_eq
      exact ⟨c, hc0, by simpa [allocDpsum, hcu, hp212] using hcn, hp_eq, rfl⟩

private theorem dpsum_cellsRead_range {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (hcu : paramInt L 224 .w64 ≠ 0)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.outputs[0]? = some view)
    (idx_v : view.shape.Index) {c : ℤ × Width}
    (hc : c ∈ cellsRead binding params L M₀ (view.expr idx_v)) :
    paramInt L 224 .w64 ≤ c.1 ∧ c.1 + c.2.bytes ≤ paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
  rw [F.h_clear] at hlay; injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  rcases idx_v with ⟨b_f, h_f, i_f, ⟨⟩⟩
  have hunp : paramInt L 464 .w8 = 1 := by rw [F.h_unpad]; simp [hcu]
  dsimp only [Spec.TensorLayout.expr, Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of] at hc
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cellsRead,
    Option.toList_some, Option.toList_none, List.nil_append, List.append_nil,
    List.mem_singleton, List.not_mem_nil, F.hint_464, F.hint_224, hunp, hcu] at hc
  subst hc
  have := b_f.isLt
  dsimp only [Width.bytes]
  omega

private theorem dqa_bufferCell_range {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {o} (ho : layout.outputs[1]? = some o := by rfl)
    {p : ℤ} {wt : Width} (hbc : o.BufferCell params binding L p wt) :
    ∃ c : ℤ, 0 ≤ c ∧ c < allocDqa L sz ∧ p = paramInt L 504 .w64 + c * 4 ∧ wt = .w32 := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
  rw [F.h_clear] at hlay; injection hlay with hlay_eq; subst hlay_eq
  injection ho with ho_eq; subst ho_eq
  rcases hbc with ⟨name, hbuf, _⟩ | ⟨base, target, n, halloc, hwt, c, hc0, hcn, hp_eq⟩
  · cases hbuf
  · have hs176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
      rw [F.h_b]; exact signedBits_w32_of_lt (by have := F.hB_lt; omega)
    have hs196 : signedBits .w32 (paramInt L 196 .w32) = paramInt L 196 .w32 := signedBits_w32_of_lt F.hlqrnd.2.2
    have hs96 : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
      rw [F.h_h]; exact signedBits_w32_of_lt (by have := F.hH_lt; omega)
    have hs204 : signedBits .w32 (paramInt L 204 .w32) = 128 := by
      rw [F.h_drnd]; decide
    dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of] at halloc
    by_cases hcu : paramInt L 224 .w64 = 0
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_224, F.hint_176, F.hint_196, F.hint_96, F.hint_204,
        hcu, hs176, hs196, hs96, hs204] at halloc
      rcases halloc with ⟨rfl, rfl, rfl⟩
      injection hwt with hwt_eq; subst hwt_eq
      exact ⟨c, hc0, by simpa [allocDqa, hcu] using hcn, hp_eq, rfl⟩
    · obtain ⟨_, _, tq_raw, h212, _, _, _⟩ := F.h_cu_nz hcu
      have hp212 : paramInt L 212 .w32 = tq_raw := by simp [paramInt, Mem.intAt?, h212]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_504, F.hint_224, F.hint_176, F.hint_96, F.hint_204,
        h212, hcu, hs176, hs96, hs204] at halloc
      rcases halloc with ⟨rfl, rfl, rfl⟩
      injection hwt with hwt_eq; subst hwt_eq
      exact ⟨c, hc0, by simpa [allocDqa, hcu, hp212] using hcn, hp_eq, rfl⟩

private theorem dqa_cellsRead_range {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (hcu : paramInt L 224 .w64 ≠ 0)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {view} (hv : layout.outputs[1]? = some view)
    (idx_v : view.shape.Index) {c : ℤ × Width}
    (hc : c ∈ cellsRead binding params L M₀ (view.expr idx_v)) :
    paramInt L 224 .w64 ≤ c.1 ∧ c.1 + c.2.bytes ≤ paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) := by
  dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
  rw [F.h_clear] at hlay; injection hlay with hlay_eq; subst hlay_eq
  injection hv with hv_eq; subst hv_eq
  rcases idx_v with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
  dsimp only [Spec.TensorLayout.expr, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of, dqAccumRow, dqAccumCol] at hc
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cellsRead,
    Option.toList_some, Option.toList_none, List.nil_append, List.append_nil,
    List.mem_singleton, List.not_mem_nil, F.hint_224, hcu] at hc
  subst hc
  have := b_f.isLt
  dsimp only [Width.bytes]
  omega


set_option maxHeartbeats 8000000 in
theorem one_writer_under_safe3162 :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeFromIssue3162 L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      summary.WritesPlaced (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts →
      ∀ w₁ ∈ summary.writes, summary.OneWriterWith (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w₁ := by
  intro L M₀ sz s i cuts hSafe hL hM _ hpre _ hplaced w₁ hw₁ w₂ hw₂ cid cid' t t' iter₁ iter₂ a₁ a₂ hg hg' hit₁ hit₂ hg₁ hg₂ ha₁ ha₂ hmeet
  have F := launch_pre_facts hL hM hpre (lq_pos_of_nctaid_pos hL hpre (lt_of_le_of_lt (Nat.zero_le _) hg.1))
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  obtain ⟨layout, hl, _, _⟩ := view_forms (𝕜 := 𝕜) sz
  have hp₁ := write_mem_props hw₁
  have hp₂ := write_mem_props hw₂
  obtain ⟨-, hland₁⟩ := hwl w₁ hw₁ cid t hg
  obtain ⟨-, hland₂⟩ := hwl w₂ hw₂ cid' t' hg'
  obtain ⟨o₁, ho₁, f₁, hf₁, idx₁, hi₁, s₁, hs₁, hsp₁, -, hrun₁⟩ := hland₁ iter₁ hit₁ hg₁ layout hl
  obtain ⟨o₂, ho₂, f₂, hf₂, idx₂, hi₂, s₂, hs₂, hsp₂, -, hrun₂⟩ := hland₂ iter₂ hit₂ hg₂ layout hl
  rw [ha₁, Option.some.injEq] at hs₁; subst hs₁
  rw [ha₂, Option.some.injEq] at hs₂; subst hs₂
  rcases hrun₁ with hrun₁ | ⟨-, hpad₁⟩ <;> rcases hrun₂ with hrun₂ | ⟨-, hpad₂⟩
  · obtain ⟨e₁, he₁⟩ := (hrun₁ 0 hsp₁).1.exists_toInts
    obtain ⟨p₁, tg₁, wt₁, hev₁, hwt₁, hsb₁, ha₁_eq, -⟩ := (hrun₁ 0 hsp₁).2 e₁ he₁
    obtain ⟨hp1_0, hp1_64⟩ := (hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁) f₁ hf₁ e₁ p₁ tg₁ wt₁ hev₁ hwt₁
    obtain ⟨e₂, he₂⟩ := (hrun₂ 0 hsp₂).1.exists_toInts
    obtain ⟨p₂, tg₂, wt₂, hev₂, hwt₂, hsb₂, ha₂_eq, -⟩ := (hrun₂ 0 hsp₂).2 e₂ he₂
    obtain ⟨hp2_0, hp2_64⟩ := (hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂) f₂ hf₂ e₂ p₂ tg₂ wt₂ hev₂ hwt₂
    have hwt1_b : wt₁.bytes = 4 := by rw [hp₁.1, hp₁.2.1, one_mul] at hsb₁; exact hsb₁
    have hwt2_b : wt₂.bytes = 4 := by rw [hp₂.1, hp₂.2.1, one_mul] at hsb₂; exact hsb₂
    have hp1_lt : p₁ < 2 ^ 64 := by omega
    have hp2_lt : p₂ < 2 ^ 64 := by omega
    simp only [Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hp1_0 hp1_lt] at ha₁_eq
    simp only [Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hp2_0 hp2_lt] at ha₂_eq
    rw [ha₁_eq, ha₂_eq] at hmeet ⊢
    have hone : w₁.elem.view = w₂.elem.view ∧ HEq e₁ e₂ := by
      by_contra hne
      have hd := (hapart layout hl w₁.elem.view o₁ ho₁ e₁ p₁ wt₁ ⟨f₁, hf₁, tg₁, hev₁, hwt₁⟩).2.1
        w₂.elem.view o₂ ho₂ e₂ p₂ wt₂ ⟨f₂, hf₂, tg₂, hev₂, hwt₂⟩ (fun hk hh => hne ⟨hk, hh⟩)
      rw [hp₁.2.1, hp₂.2.1] at hmeet; rw [hwt1_b, hwt2_b] at hd; omega
    obtain ⟨hv_eq, hheq⟩ := hone
    rw [← hv_eq, ho₁, Option.some.injEq] at ho₂; subst ho₂
    rw [hf₁, Option.some.injEq] at hf₂; subst hf₂
    obtain rfl : e₂ = e₁ := eq_of_heq hheq.symm
    rw [hev₁, Option.some.injEq] at hev₂; injection hev₂ with hp_eq _; subst hp_eq
    rw [bumpLast_zero] at he₁ he₂
    have hidx_eq : idx₂ = idx₁ := he₂.symm.trans he₁
    exact ⟨rfl, hp₂.2.1.trans hp₁.2.1.symm, Or.inl ⟨hp₂.1.trans hp₁.1.symm, hv_eq.symm, by rw [hi₁, hi₂, hidx_eq]⟩⟩
  · exfalso
    obtain ⟨e₁, he₁⟩ := (hrun₁ 0 hsp₁).1.exists_toInts
    obtain ⟨p₁, tg₁, wt₁, hev₁, hwt₁, hsb₁, ha₁_eq, -⟩ := (hrun₁ 0 hsp₁).2 e₁ he₁
    obtain ⟨hp1_0, hp1_64⟩ := (hmem layout hl).2 o₁ (List.mem_of_getElem? ho₁) f₁ hf₁ e₁ p₁ tg₁ wt₁ hev₁ hwt₁
    obtain ⟨-, p₂, wt₂, hbc₂, hsb₂, ha₂_eq, -, hfar₂⟩ := hpad₂ 0 hsp₂
    obtain ⟨hp2_0, hp2_64⟩ := ((hobuf layout hl w₂.elem.view o₂ ho₂).1 p₂ wt₂ hbc₂).1
    have hwt1_b : wt₁.bytes = 4 := by rw [hp₁.1, hp₁.2.1, one_mul] at hsb₁; exact hsb₁
    have hwt2_b : wt₂.bytes = 4 := by rw [hp₂.1, hp₂.2.1, one_mul] at hsb₂; exact hsb₂
    have hp1_lt : p₁ < 2 ^ 64 := by omega
    have hp2_lt : p₂ < 2 ^ 64 := by omega
    simp only [Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hp1_0 hp1_lt] at ha₁_eq
    simp only [Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hp2_0 hp2_lt] at ha₂_eq
    rw [ha₁_eq, ha₂_eq] at hmeet
    have hd := hfar₂ w₁.elem.view o₁ ho₁ e₁ p₁ wt₁ ⟨f₁, hf₁, tg₁, hev₁, hwt₁⟩
    rw [hp₁.2.1, hp₂.2.1] at hmeet; rw [hwt1_b, hwt2_b] at hd; omega
  · exfalso
    obtain ⟨-, p₁, wt₁, hbc₁, hsb₁, ha₁_eq, -, hfar₁⟩ := hpad₁ 0 hsp₁
    obtain ⟨hp1_0, hp1_64⟩ := ((hobuf layout hl w₁.elem.view o₁ ho₁).1 p₁ wt₁ hbc₁).1
    obtain ⟨e₂, he₂⟩ := (hrun₂ 0 hsp₂).1.exists_toInts
    obtain ⟨p₂, tg₂, wt₂, hev₂, hwt₂, hsb₂, ha₂_eq, -⟩ := (hrun₂ 0 hsp₂).2 e₂ he₂
    obtain ⟨hp2_0, hp2_64⟩ := (hmem layout hl).2 o₂ (List.mem_of_getElem? ho₂) f₂ hf₂ e₂ p₂ tg₂ wt₂ hev₂ hwt₂
    have hwt1_b : wt₁.bytes = 4 := by rw [hp₁.1, hp₁.2.1, one_mul] at hsb₁; exact hsb₁
    have hwt2_b : wt₂.bytes = 4 := by rw [hp₂.1, hp₂.2.1, one_mul] at hsb₂; exact hsb₂
    have hp1_lt : p₁ < 2 ^ 64 := by omega
    have hp2_lt : p₂ < 2 ^ 64 := by omega
    simp only [Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hp1_0 hp1_lt] at ha₁_eq
    simp only [Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hp2_0 hp2_lt] at ha₂_eq
    rw [ha₁_eq, ha₂_eq] at hmeet
    have hd := hfar₁ w₂.elem.view o₂ ho₂ e₂ p₂ wt₂ ⟨f₂, hf₂, tg₂, hev₂, hwt₂⟩
    rw [hp₁.2.1, hp₂.2.1] at hmeet; rw [hwt1_b, hwt2_b] at hd; omega
  · obtain ⟨hni₁, p₁, wt₁, hbc₁, hsb₁, ha₁_eq, -, -⟩ := hpad₁ 0 hsp₁
    obtain ⟨hp1_0, hp1_64⟩ := ((hobuf layout hl w₁.elem.view o₁ ho₁).1 p₁ wt₁ hbc₁).1
    obtain ⟨hni₂, p₂, wt₂, hbc₂, hsb₂, ha₂_eq, -, -⟩ := hpad₂ 0 hsp₂
    obtain ⟨hp2_0, hp2_64⟩ := ((hobuf layout hl w₂.elem.view o₂ ho₂).1 p₂ wt₂ hbc₂).1
    have hwt1_b : wt₁.bytes = 4 := by rw [hp₁.1, hp₁.2.1, one_mul] at hsb₁; exact hsb₁
    have hwt2_b : wt₂.bytes = 4 := by rw [hp₂.1, hp₂.2.1, one_mul] at hsb₂; exact hsb₂
    have hp1_lt : p₁ < 2 ^ 64 := by omega
    have hp2_lt : p₂ < 2 ^ 64 := by omega
    simp only [Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hp1_0 hp1_lt] at ha₁_eq
    simp only [Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hp2_0 hp2_lt] at ha₂_eq
    rw [ha₁_eq, ha₂_eq] at hmeet ⊢
    rw [hp₁.2.1, hp₂.2.1] at hmeet ⊢
    have hrp₁ : StructuralSummary.RunsOverPadding (memSpec (𝕜 := 𝕜)) L M₀ sz cuts w₁ cid t iter₁ := by
      intro l' hl' o' ho' i' hi' k hk
      rw [hl, Option.some.injEq] at hl'; subst hl'
      rw [ho₁, Option.some.injEq] at ho'; subst ho'
      rw [hi₁, Option.some.injEq] at hi'; subst hi'
      obtain rfl : k = 0 := by rw [hp₁.1] at hk; omega
      exact hni₁
    have hrp₂ : StructuralSummary.RunsOverPadding (memSpec (𝕜 := 𝕜)) L M₀ sz cuts w₂ cid' t' iter₂ := by
      intro l' hl' o' ho' i' hi' k hk
      rw [hl, Option.some.injEq] at hl'; subst hl'
      rw [ho₂, Option.some.injEq] at ho'; subst ho'
      rw [hi₂, Option.some.injEq] at hi'; subst hi'
      obtain rfl : k = 0 := by rw [hp₂.1] at hk; omega
      exact hni₂
    refine ⟨?_, rfl, Or.inr ⟨hrp₁, hrp₂⟩⟩
    have hv₁_01 : w₁.elem.view = 0 ∨ w₁.elem.view = 1 := hp₁.2.2.1
    have hv₂_01 : w₂.elem.view = 0 ∨ w₂.elem.view = 1 := hp₂.2.2.1
    rcases hv₁_01 with hv1 | hv1 <;> rcases hv₂_01 with hv2 | hv2
    · rw [hv1] at ho₁; rw [hv2] at ho₂
      obtain ⟨c1, _, _, rfl, rfl⟩ := dpsum_bufferCell_range F hl ho₁ hbc₁
      obtain ⟨c2, _, _, rfl, rfl⟩ := dpsum_bufferCell_range F hl ho₂ hbc₂
      omega
    · rw [hv1] at ho₁; rw [hv2] at ho₂
      obtain ⟨c1, hc1_0, hc1_n, rfl, rfl⟩ := dpsum_bufferCell_range F hl ho₁ hbc₁
      obtain ⟨c2, hc2_0, hc2_n, rfl, rfl⟩ := dqa_bufferCell_range F hl ho₂ hbc₂
      exact False.elim (toNat_disj_contra hp1_0 hp2_0 hc1_0 hc1_n hc2_0 hc2_n (hSafe.2.2.2 F.h_clear) hmeet)
    · rw [hv1] at ho₁; rw [hv2] at ho₂
      obtain ⟨c1, hc1_0, hc1_n, rfl, rfl⟩ := dqa_bufferCell_range F hl ho₁ hbc₁
      obtain ⟨c2, hc2_0, hc2_n, rfl, rfl⟩ := dpsum_bufferCell_range F hl ho₂ hbc₂
      exact False.elim (toNat_disj_contra hp1_0 hp2_0 hc1_0 hc1_n hc2_0 hc2_n (hSafe.2.2.2 F.h_clear).symm hmeet)
    · rw [hv1] at ho₁; rw [hv2] at ho₂
      obtain ⟨c1, _, _, rfl, rfl⟩ := dqa_bufferCell_range F hl ho₁ hbc₁
      obtain ⟨c2, _, _, rfl, rfl⟩ := dqa_bufferCell_range F hl ho₂ hbc₂
      exact toNat_same_base_eq hp1_0 hp2_0 hmeet

set_option maxHeartbeats 8000000 in
theorem output_places_under_safe3162 :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (M₁ : CellFnMem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeFromIssue3162 L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      summary.WritesPlaced (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts →
      CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ →
      summary.PreservesUnwritten L M₀ M₁ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
        ∀ idx : view.shape.Index,
          eval binding params L M₁ (view.var[idx] + f_layout[idx]) =
            eval binding params L M₀ (view.var[idx] + f_layout[idx]) := by
  intro L M₀ M₁ sz s i cuts hSafe hL hM _ hpre _ hplaced hcells hpres layout hlay view hview f_layout hf_layout idx
  obtain ⟨hmem, hapart, hobuf, hwl⟩ := hplaced
  obtain ⟨k', hk'_lt, hvk⟩ := List.getElem_of_mem hview
  have hk' : layout.outputs[k']? = some view := hvk ▸ List.getElem?_eq_some_iff.mpr ⟨hk'_lt, rfl⟩
  apply eval_eq_of_cellsRead binding params L M₁ M₀
  intro c hc hc0
  have hc_expr : c ∈ cellsRead binding params L M₀ (view.expr idx) := by
    simpa [Spec.TensorLayout.expr, hf_layout] using hc
  have hc_pos := Width.bytes_pos c.2
  obtain ⟨_, hc64⟩ := (hcells layout hlay).2 view hview idx c hc_expr
  apply hpres c.1.toNat c.2
  intro w hw cid t iter ⟨hg, hit, hgd, start, hstart, hlt1, hlt2⟩
  have F := launch_pre_facts hL hM hpre (lq_pos_of_nctaid_pos hL hpre (lt_of_le_of_lt (Nat.zero_le _) hg.1))
  have hw_p := write_mem_props hw
  obtain ⟨-, hland⟩ := hwl w hw cid t hg
  obtain ⟨o, ho, fo, hfo, widx, hwidx, s', hs', hspan, -, hrun⟩ := hland iter hit hgd layout hlay
  rw [hstart, Option.some.injEq] at hs'; subst hs'
  rcases hrun with hrun | ⟨-, hpad⟩
  · obtain ⟨e, he⟩ := (hrun 0 hspan).1.exists_toInts
    obtain ⟨p, target, wt, hev, hwt, hsb, hs_p, -⟩ := (hrun 0 hspan).2 e he
    obtain ⟨hp0, hp64⟩ := (hmem layout hlay).2 o (List.mem_of_getElem? ho) fo hfo e p target wt hev hwt
    have hwt_b : wt.bytes = 4 := by rw [hw_p.1, hw_p.2.1, one_mul] at hsb; exact hsb
    have hp_lt : p < 2 ^ 64 := by omega
    simp only [Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hp0 hp_lt] at hs_p
    rw [hs_p] at hlt1 hlt2
    have hdisj := (hapart layout hlay w.elem.view o ho e p wt ⟨fo, hfo, target, hev, hwt⟩).2.2.2 k' view hk' idx c hc_expr
    rw [hw_p.2.1] at hlt2; rw [hwt_b] at hdisj; omega
  · obtain ⟨-, p, wt, hbcell, hsb, hs_p, -, -⟩ := hpad 0 hspan
    obtain ⟨hp0, hp64⟩ := ((hobuf layout hlay w.elem.view o ho).1 p wt hbcell).1
    have hwt_b : wt.bytes = 4 := by rw [hw_p.1, hw_p.2.1, one_mul] at hsb; exact hsb
    have hp_lt : p < 2 ^ 64 := by omega
    simp only [Nat.cast_zero, zero_mul, sub_zero, Int.emod_eq_of_lt hp0 hp_lt] at hs_p
    rw [hs_p] at hlt1 hlt2
    rw [hw_p.2.1] at hlt2
    by_cases hcu : paramInt L 224 .w64 = 0
    · have hlay0 := hlay
      dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay0
      rw [F.h_clear] at hlay0; injection hlay0 with hl'; subst hl'
      have hunp : paramInt L 464 .w8 = 0 := by rw [F.h_unpad]; simp [hcu]
      rcases k' with _ | _ | k'
      · injection hk' with hv_eq; subst hv_eq
        rcases idx with ⟨b_f, h_f, i_f, ⟨⟩⟩
        dsimp only [Spec.TensorLayout.expr, Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of] at hc_expr
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cellsRead,
          Option.toList_some, Option.toList_none, List.nil_append, List.append_nil,
          List.mem_singleton, List.not_mem_nil, F.hint_464, hunp] at hc_expr
      · injection hk' with hv_eq; subst hv_eq
        rcases idx with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
        dsimp only [Spec.TensorLayout.expr, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of, dqAccumRow, dqAccumCol] at hc_expr
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cellsRead,
          Option.toList_some, Option.toList_none, List.nil_append, List.append_nil,
          List.mem_singleton, List.not_mem_nil, F.hint_224, hcu] at hc_expr
      · nomatch hk'
    · have hc_in : paramInt L 224 .w64 ≤ c.1 ∧ c.1 + c.2.bytes ≤ paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) := by
        rcases k' with _ | _ | k'
        · exact dpsum_cellsRead_range F hcu hlay hk' idx hc_expr
        · exact dqa_cellsRead_range F hcu hlay hk' idx hc_expr
        · have hlay0 := hlay
          dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay0
          rw [F.h_clear] at hlay0; injection hlay0 with hl'; subst hl'
          nomatch hk'
      rcases hw_p.2.2.1 with hv_eq | hv_eq
      · rw [hv_eq] at ho
        obtain ⟨c0, hc0_b, hcn_b, rfl, rfl⟩ := dpsum_bufferCell_range F hlay ho hbcell
        exact nat_overlap_contra hc0 hc_pos hc_in hp0 hc0_b hcn_b (hSafe.2.2.1 hcu).1 hlt1 hlt2
      · rw [hv_eq] at ho
        obtain ⟨c0, hc0_b, hcn_b, rfl, rfl⟩ := dqa_bufferCell_range F hlay ho hbcell
        exact nat_overlap_contra hc0 hc_pos hc_in hp0 hc0_b hcn_b ((hSafe.2.2.1 hcu).2 F.h_clear) hlt1 hlt2

/-! ## 9. `elements_written` (Unconditional on `dq_accum` & Full Bundle) -/

private theorem writerAt_zxy {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {idx : List ℤ}
    {site bytes span : Nat} {g a wt : SymTerm} {el : ViewElem} {cz cx cy : SymTerm} {dom : List SymTerm}
    {hz hx hy ht : Nat}
    (hcz : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ cz = some (hz : ℤ))
    (hcx : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ cx = some (hx : ℤ))
    (hcy : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ cy = some (hy : ℤ))
    (hwt : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wt = some (ht : ℤ)) :
    WriteEventSummary.writerAt
      { site := site, guard := g, addr := a, bytes := bytes, span := span, elem := el,
        loop := none, atomic := false,
        writerCta := [(Var.sreg .ctaidZ, cz), (Var.sreg .ctaidX, cx), (Var.sreg .ctaidY, cy)],
        writerThread := wt, writerInst := [], writerDomain := dom }
      L M₀ cuts idx = some (⟨hx, hy, hz⟩, ht, 0) := by
  have hxz : (Var.sreg .ctaidX == Var.sreg .ctaidZ) = false := by decide
  have hyz : (Var.sreg .ctaidY == Var.sreg .ctaidZ) = false := by decide
  have hyx : (Var.sreg .ctaidY == Var.sreg .ctaidX) = false := by decide
  have hzz : (Var.sreg .ctaidZ == Var.sreg .ctaidZ) = true := by decide
  have hxx : (Var.sreg .ctaidX == Var.sreg .ctaidX) = true := by decide
  have hyy : (Var.sreg .ctaidY == Var.sreg .ctaidY) = true := by decide
  simp [WriteEventSummary.writerAt, List.lookup, hxz, hyz, hyx, hzz, hxx, hyy, hcz, hcx, hcy, hwt]

private theorem writerAt_xyz {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {idx : List ℤ}
    {site bytes span : Nat} {g a wt : SymTerm} {el : ViewElem} {cx cy cz : SymTerm} {dom : List SymTerm}
    {hx hy hz ht : Nat}
    (hcx : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ cx = some (hx : ℤ))
    (hcy : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ cy = some (hy : ℤ))
    (hcz : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ cz = some (hz : ℤ))
    (hwt : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wt = some (ht : ℤ)) :
    WriteEventSummary.writerAt
      { site := site, guard := g, addr := a, bytes := bytes, span := span, elem := el,
        loop := none, atomic := false,
        writerCta := [(Var.sreg .ctaidX, cx), (Var.sreg .ctaidY, cy), (Var.sreg .ctaidZ, cz)],
        writerThread := wt, writerInst := [], writerDomain := dom }
      L M₀ cuts idx = some (⟨hx, hy, hz⟩, ht, 0) := by
  have hyx : (Var.sreg .ctaidY == Var.sreg .ctaidX) = false := by decide
  have hzx : (Var.sreg .ctaidZ == Var.sreg .ctaidX) = false := by decide
  have hzy : (Var.sreg .ctaidZ == Var.sreg .ctaidY) = false := by decide
  have hxx : (Var.sreg .ctaidX == Var.sreg .ctaidX) = true := by decide
  have hyy : (Var.sreg .ctaidY == Var.sreg .ctaidY) = true := by decide
  have hzz : (Var.sreg .ctaidZ == Var.sreg .ctaidZ) = true := by decide
  simp [WriteEventSummary.writerAt, List.lookup, hyx, hzx, hzy, hxx, hyy, hzz, hcx, hcy, hcz, hwt]

private theorem nat_and_15_eq_mod (x : Nat) (hx : x < 64) : x &&& 15 = x % 16 := by
  have hc : ((List.range 64).all fun u => (u &&& 15) == u % 16) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx))

private theorem nat_and_15_of_lt16 (x : Nat) (hx : x < 16) : x &&& 15 = x := by
  have hc : ((List.range 16).all fun u => (u &&& 15) == u) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx))

set_option maxHeartbeats 8000000 in
private theorem eval_dqa_writer_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (cuts : CutVal)
    {b i h d : Nat} (hb : b < sz.B) (hi : (i : ℤ) < paramInt L 180 .w32) (hh : h < sz.H) (hd : d < 128) :
    let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (i : ℤ), (h : ℤ), (d : ℤ)])
    let r := (dqAccumRowZ (i % 64) d).toNat
    let c := (dqAccumColZ (i % 64) d).toNat
    evalInt env M₀ t3 = some (if paramInt L 224 .w64 = 0 then 1 else 0) ∧
    evalInt env M₀ t89 = some (h : ℤ) ∧
    evalInt env M₀ t88 = some ((i / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t31 = some (b : ℤ) ∧
    evalInt env M₀ t90 = some ((4 * c : ℕ) : ℤ) ∧
    evalInt env M₀ t92 = some ((4 * r : ℕ) : ℤ) ∧
    evalInt env M₀ t93 = some (((r % 16) * 16 : ℕ) : ℤ) ∧
    evalInt env M₀ t95 = some ((4 * r : ℕ) : ℤ) := by
  dsimp only
  let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (i : ℤ), (h : ℤ), (d : ℤ)])
  let r := (dqAccumRowZ (i % 64) d).toNat
  let c := (dqAccumColZ (i % 64) d).toNat
  have hB := F.hB_lt; have hH := F.hH_lt; have hlq := F.hlq
  have him64 : i % 64 < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨hr0, hr64, hc0, hc128, _, _, _, _, hr4_eq, hc4_eq, _, _⟩ := dqaClear_inv (i % 64) d him64 hd
  change 0 ≤ dqAccumRowZ ↑(i % 64) ↑d at hr0
  change r < 64 at hr64
  change 0 ≤ dqAccumColZ ↑(i % 64) ↑d at hc0
  change c < 128 at hc128
  change _ = 4 * r at hr4_eq
  change _ = 4 * c at hc4_eq
  have ho0 : evalInt env M₀ (.var (.outIndex 0)) = some (b : ℤ) := rfl
  have ho1 : evalInt env M₀ (.var (.outIndex 1)) = some (i : ℤ) := rfl
  have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (h : ℤ) := rfl
  have ho3 : evalInt env M₀ (.var (.outIndex 3)) = some (d : ℤ) := rfl
  have hp224 : evalInt env M₀ (.var (.param 224 .w64)) = some (paramInt L 224 .w64) := by
    simp [env, withCutVal, atIndices, launchEnv, threadEnv, evalInt, SymTerm.evalVal, F.hload_224]
  have ht3 : evalInt env M₀ t3 = some (if paramInt L 224 .w64 = 0 then 1 else 0) := by
    unfold t3
    rw [evalInt_setp_s64 hp224 (evalInt_const env M₀ 0)]
    simp only [Cmp.eval, decide_eq_true_eq, show toSigned .w64 0 = 0 by decide,
      toSigned_w64_eq_zero_iff F.hp_cu_fit.1 F.hp_cu_fit.2]
  have ht27 : evalInt env M₀ t27 = some (4 * (h : ℤ)) := by
    unfold t27
    rw [evalInt_mulLo64 (bas := .s) ho2 (evalInt_const env M₀ 4), show (h : ℤ) * 4 = 4 * (h : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have ht89 : evalInt env M₀ t89 = some (h : ℤ) := by
    unfold t89
    rw [evalInt_div_u64 4 ht27 (by omega) (by omega) (by decide)]; congr 1; omega
  have ht30 : evalInt env M₀ t30 = some (512 * (b : ℤ)) := by
    unfold t30
    rw [evalInt_mulLo64 (bas := .s) ho0 (evalInt_const env M₀ 512), show (b : ℤ) * 512 = 512 * (b : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have ht31 : evalInt env M₀ t31 = some (b : ℤ) := by
    unfold t31
    have hm := evalInt_mulLo64 (bas := .s) ho0 (evalInt_const env M₀ 4)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
    rw [evalInt_div_u64 4 hm (by omega) (by omega) (by decide)]; congr 1; omega
  have ht32 : evalInt env M₀ t32 = some (512 * (b : ℤ)) := by
    unfold t32
    rw [evalInt_mulLo64 (bas := .u) ht31 (evalInt_const env M₀ 512), show (b : ℤ) * 512 = 512 * (b : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have ht80 : evalInt env M₀ t80 = some ((i % 64 : ℕ) : ℤ) := by
    unfold t80
    rw [evalInt_rem_u64 64 ho1 (Nat.cast_nonneg _) (by decide) (by decide)]; congr 1
  have ht79 : evalInt env M₀ t79 = some ((8 * ((d / 8) % 4) : ℕ) : ℤ) := by
    unfold t79
    have hd8 := evalInt_div_u64 8 ho3 (Nat.cast_nonneg _) (by omega) (by decide)
    have hr4 := evalInt_rem_u64 4 hd8 (by omega) (by decide) (by decide)
    rw [evalInt_mulLo64 (bas := .s) hr4 (evalInt_const env M₀ 8), Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1; omega
  have ht81 : evalInt env M₀ t81 = some ((128 * ((i % 64) / 32) : ℕ) : ℤ) := by
    unfold t81
    have hd32 := evalInt_div_u64 32 ht80 (Nat.cast_nonneg _) (by omega) (by decide)
    rw [evalInt_mulLo64 (bas := .s) hd32 (evalInt_const env M₀ 128), Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1; omega
  have ht82 : evalInt env M₀ t82 = some ((64 * (((i % 64) / 8) % 2) : ℕ) : ℤ) := by
    unfold t82
    have hd8 := evalInt_div_u64 8 ht80 (Nat.cast_nonneg _) (by omega) (by decide)
    have hr2 := evalInt_rem_u64 2 hd8 (by omega) (by decide) (by decide)
    rw [evalInt_mulLo64 (bas := .s) hr2 (evalInt_const env M₀ 64), Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1; omega
  have ht83 : evalInt env M₀ t83 = some ((32 * (d % 2) : ℕ) : ℤ) := by
    unfold t83
    have hr2 := evalInt_rem_u64 2 ho3 (Nat.cast_nonneg _) (by decide) (by decide)
    rw [evalInt_mulLo64 (bas := .s) hr2 (evalInt_const env M₀ 32), Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1; omega
  have ht84 : evalInt env M₀ t84 = some ((4 * (((i % 64) / 16) % 2) : ℕ) : ℤ) := by
    unfold t84
    have hd16 := evalInt_div_u64 16 ht80 (Nat.cast_nonneg _) (by omega) (by decide)
    have hr2 := evalInt_rem_u64 2 hd16 (by omega) (by decide) (by decide)
    rw [evalInt_mulLo64 (bas := .s) hr2 (evalInt_const env M₀ 4), Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1; omega
  have ht85 : evalInt env M₀ t85 = some ((256 * (i / 64) : ℕ) : ℤ) := by
    unfold t85
    have hd64 := evalInt_div_u64 64 ho1 (Nat.cast_nonneg _) (by omega) (by decide)
    rw [evalInt_mulLo64 (bas := .s) hd64 (evalInt_const env M₀ 256), Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1; omega
  have ht86 : evalInt env M₀ t86 = some ((256 * (i / 64) + 4 * r : ℕ) : ℤ) := by
    unfold t86
    have ha1 := evalInt_add64 (bas := .s) ht79 ht81
    have ha2 := evalInt_add64 (bas := .s) ha1 ht82
    have ha3 := evalInt_add64 (bas := .s) ha2 ht83
    have ha4 := evalInt_add64 (bas := .s) ha3 ht84
    rw [evalInt_add64 (bas := .s) ha4 ht85]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    have hsum : ((8 * (d / 8 % 4) : ℕ) : ℤ) + ↑(128 * (i % 64 / 32)) + ↑(64 * (i % 64 / 8 % 2)) +
        ↑(32 * (d % 2)) + ↑(4 * (i % 64 / 16 % 2)) + ↑(256 * (i / 64)) = ((256 * (i / 64) + 4 * r : ℕ) : ℤ) := by
      omega
    rw [hsum, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have ht87 : evalInt env M₀ t87 = some ((256 * (i / 64) + 4 * r : ℕ) : ℤ) := by
    unfold t87
    have ha0 := evalInt_add64 (bas := .s) ht30 ht79
    have ha1 := evalInt_add64 (bas := .s) ha0 ht81
    have ha2 := evalInt_add64 (bas := .s) ha1 ht82
    have ha3 := evalInt_add64 (bas := .s) ha2 ht83
    have ha4 := evalInt_add64 (bas := .s) ha3 ht84
    have ha5 := evalInt_add64 (bas := .s) ha4 ht85
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt ha5, evalVal_of_evalInt ht32, Option.bind_some,
      fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some, Option.some.injEq]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    have hsum2 : (512 * (b : ℤ) + ↑(8 * (d / 8 % 4)) + ↑(128 * (i % 64 / 32)) + ↑(64 * (i % 64 / 8 % 2)) +
        ↑(32 * (d % 2)) + ↑(4 * (i % 64 / 16 % 2)) + ↑(256 * (i / 64))) % 2 ^ 64 =
        512 * (b : ℤ) + ((256 * (i / 64) + 4 * r : ℕ) : ℤ) := by
      have hs : 512 * (b : ℤ) + ↑(8 * (d / 8 % 4)) + ↑(128 * (i % 64 / 32)) + ↑(64 * (i % 64 / 8 % 2)) +
          ↑(32 * (d % 2)) + ↑(4 * (i % 64 / 16 % 2)) + ↑(256 * (i / 64)) =
          512 * (b : ℤ) + ((256 * (i / 64) + 4 * r : ℕ) : ℤ) := by omega
      rw [hs, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hsum2, show 512 * (b : ℤ) + ↑(256 * (i / 64) + 4 * r) - 512 * (b : ℤ) = ↑(256 * (i / 64) + 4 * r) by ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have ht88 : evalInt env M₀ t88 = some ((i / 64 : ℕ) : ℤ) := by
    unfold t88
    by_cases hcu : paramInt L 224 .w64 = 0
    · simp only [hcu, ↓reduceIte] at ht3
      rw [evalInt, evalVal_selp_true (evalVal_of_evalInt ht3), ← evalInt,
          evalInt_div_u64 256 ht86 (Nat.cast_nonneg _) (by omega) (by decide)]
      congr 1; omega
    · simp only [hcu, ↓reduceIte] at ht3
      rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht3), ← evalInt,
          evalInt_div_u64 256 ht87 (Nat.cast_nonneg _) (by omega) (by decide)]
      congr 1; omega
  have ht92 : evalInt env M₀ t92 = some ((4 * r : ℕ) : ℤ) := by
    unfold t92
    rw [evalInt_rem_u64 256 ht86 (Nat.cast_nonneg _) (by decide) (by decide)]
    congr 1; omega
  have ht95 : evalInt env M₀ t95 = some ((4 * r : ℕ) : ℤ) := by
    unfold t95
    rw [evalInt_rem_u64 256 ht87 (Nat.cast_nonneg _) (by decide) (by decide)]
    congr 1; omega
  have ht93 : evalInt env M₀ t93 = some (((r % 16) * 16 : ℕ) : ℤ) := by
    unfold t93
    have hshr := evalInt_shr_u64 2 2 (by decide) (by decide) ht92 (Nat.cast_nonneg _) (by omega)
    rw [show ((4 * r : ℕ) : ℤ) / 2 ^ 2 = (r : ℤ) by omega] at hshr
    have hand := evalInt_and_u64 15 hshr (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (15 : ℤ).toNat = 15 by decide, nat_and_15_eq_mod r hr64] at hand
    rw [evalInt_shl64_lit (bas := .u) 4 4 (by decide) (by decide) hand,
        show ((r % 16 : ℕ) : ℤ) * 2 ^ 4 = (((r % 16) * 16 : ℕ) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have ht90 : evalInt env M₀ t90 = some ((4 * c : ℕ) : ℤ) := by
    unfold t90
    have hc_p1 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.u, .w64⟩) t80 (.const 8)) (.const 16)) =
        some ((16 * ((i % 64) % 8) : ℕ) : ℤ) := by
      have hr8 := evalInt_rem_u64 8 ht80 (Nat.cast_nonneg _) (by decide) (by decide)
      rw [evalInt_mulLo64 (bas := .s) hr8 (evalInt_const env M₀ 16), Int.emod_eq_of_lt (by omega) (by omega)]
      congr 1; omega
    have hc_p2 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.outIndex 3)) (.const 2)) (.const 4)) (.const 4)) =
        some ((4 * ((d / 2) % 4) : ℕ) : ℤ) := by
      have hd2 := evalInt_div_u64 2 ho3 (Nat.cast_nonneg _) (by omega) (by decide)
      have hr4 := evalInt_rem_u64 4 hd2 (by omega) (by decide) (by decide)
      rw [evalInt_mulLo64 (bas := .s) hr4 (evalInt_const env M₀ 4), Int.emod_eq_of_lt (by omega) (by omega)]
      congr 1; omega
    have hc_p3 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.outIndex 3)) (.const 32)) (.const 128)) =
        some ((128 * (d / 32) : ℕ) : ℤ) := by
      have hd32 := evalInt_div_u64 32 ho3 (Nat.cast_nonneg _) (by omega) (by decide)
      rw [evalInt_mulLo64 (bas := .s) hd32 (evalInt_const env M₀ 128), Int.emod_eq_of_lt (by omega) (by omega)]
      congr 1; omega
    have ha1 := evalInt_add64 (bas := .s) hc_p1 hc_p2
    rw [evalInt_add64 (bas := .s) ha1 hc_p3]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    have hcsum : ((16 * (i % 64 % 8) : ℕ) : ℤ) + ↑(4 * (d / 2 % 4)) + ↑(128 * (d / 32)) = ((4 * c : ℕ) : ℤ) := by omega
    rw [hcsum, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  exact ⟨ht3, ht89, ht88, ht31, ht90, ht92, ht93, ht95⟩

private theorem eval_dqa_wt_pair {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (cuts : CutVal)
    {b i h d : Nat} (hb : b < sz.B) (hi : (i : ℤ) < paramInt L 180 .w32) (hh : h < sz.H) (hd : d < 128)
    (half s_idx sub coff roff : Nat)
    (csub cor rshl wt0 wt1 : SymTerm)
    (hs_eq : (dqAccumRowZ (i % 64) d).toNat / 16 = s_idx)
    (hhalf_eq : (dqAccumColZ (i % 64) d).toNat / 64 = half)
    (hsub_eq : (dqAccumColZ (i % 64) d).toNat % 4 = sub)
    (hcsub_def : (coff = 0 ∧ csub = t90) ∨ csub = .app2 (.ibin .sub ⟨.u, .w64⟩) t90 (.const (coff : ℤ)))
    (hcor_def : cor = .app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
      (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) csub (.const 4)) (.const 15)) (.const 0)))
    (hrshl_def : rshl = t96 ∨ ∃ rsub, rsub = .app2 (.ibin .sub ⟨.u, .w64⟩) t95 (.const (roff : ℤ)) ∧
      rshl = .app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) rsub (.const 2)) (.const 15)) (.const 4))
    (hwt0_def : wt0 = .app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) cor t93) (.const 0))
    (hwt1_def : wt1 = .app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) cor rshl) (.const 0))
    (hcoff_val : coff = 256 * half + 4 * sub := by omega)
    (hroff_val : roff = 64 * s_idx := by omega) :
    let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (i : ℤ), (h : ℤ), (d : ℤ)])
    let r := (dqAccumRowZ (i % 64) d).toNat
    let c := (dqAccumColZ (i % 64) d).toNat
    evalInt env M₀ t89 = some (h : ℤ) ∧
    evalInt env M₀ t88 = some ((i / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t31 = some (b : ℤ) ∧
    evalInt env M₀ (.app3 .selp t3 wt0 wt1) = some (((r % 16) * 16 + (c % 64) / 4 : ℕ) : ℤ) := by
  dsimp only
  let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (i : ℤ), (h : ℤ), (d : ℤ)])
  let r := (dqAccumRowZ (i % 64) d).toNat
  let c := (dqAccumColZ (i % 64) d).toNat
  obtain ⟨ht3, ht89, ht88, ht31, ht90, _, ht93, ht95⟩ := eval_dqa_writer_common F cuts hb hi hh hd
  have him64 : i % 64 < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨_, hr64, _, hc128, _, _, _, _, _, _, _, _⟩ := dqaClear_inv (i % 64) d him64 hd
  change r < 64 at hr64
  change c < 128 at hc128
  change r / 16 = s_idx at hs_eq
  change c / 64 = half at hhalf_eq
  change c % 4 = sub at hsub_eq
  let u := (c % 64) / 4
  have hu16 : u < 16 := by dsimp only [u]; omega
  have hcsub : evalInt env M₀ csub = some ((16 * u : ℕ) : ℤ) := by
    rcases hcsub_def with ⟨hcoff0, rfl⟩ | rfl
    · rw [ht90]; congr 1; dsimp only [u]; omega
    · rw [evalInt_sub64_mod (bas := .u) ht90 (evalInt_const env M₀ (coff : ℤ))]
      have h1 : ((4 * c : ℕ) : ℤ) - (coff : ℤ) = ((16 * u : ℕ) : ℤ) := by dsimp only [u]; omega
      rw [h1, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have hcor : evalInt env M₀ cor = some (u : ℤ) := by
    rw [hcor_def]
    have hshr := evalInt_shr_u64 4 4 (by decide) (by decide) hcsub (Nat.cast_nonneg _) (by omega)
    rw [show ((16 * u : ℕ) : ℤ) / 2 ^ 4 = (u : ℤ) by omega] at hshr
    have hand := evalInt_and_u64 15 hshr (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (15 : ℤ).toNat = 15 by decide, nat_and_15_of_lt16 u hu16] at hand
    have hshl := evalInt_shl64_lit (bas := .u) 0 0 (by decide) (by decide) hand
    simp only [pow_zero, mul_one, Int.emod_eq_of_lt (Nat.cast_nonneg u) (by omega : (u : ℤ) < 2 ^ 64)] at hshl
    have hor := evalInt_or_u64 (evalInt_const env M₀ 0) hshl (by decide) (by decide) (Nat.cast_nonneg _) (by omega)
    simpa only [show (0 : ℤ).toNat = 0 by decide, Int.toNat_natCast, Nat.zero_or] using hor
  have hrshl : evalInt env M₀ rshl = some (((r % 16) * 16 : ℕ) : ℤ) := by
    rcases hrshl_def with rfl | ⟨rsub, rfl, rfl⟩
    · unfold t96
      have hshr := evalInt_shr_u64 2 2 (by decide) (by decide) ht95 (Nat.cast_nonneg _) (by omega)
      rw [show ((4 * r : ℕ) : ℤ) / 2 ^ 2 = (r : ℤ) by omega] at hshr
      have hand := evalInt_and_u64 15 hshr (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
      simp only [Int.toNat_natCast, show (15 : ℤ).toNat = 15 by decide, nat_and_15_eq_mod r hr64] at hand
      rw [evalInt_shl64_lit (bas := .u) 4 4 (by decide) (by decide) hand,
          show ((r % 16 : ℕ) : ℤ) * 2 ^ 4 = (((r % 16) * 16 : ℕ) : ℤ) by push_cast; ring,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
    · have hrsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.u, .w64⟩) t95 (.const (roff : ℤ))) = some ((4 * (r % 16) : ℕ) : ℤ) := by
        rw [evalInt_sub64_mod (bas := .u) ht95 (evalInt_const env M₀ (roff : ℤ))]
        have h1 : ((4 * r : ℕ) : ℤ) - (roff : ℤ) = ((4 * (r % 16) : ℕ) : ℤ) := by omega
        rw [h1, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
      have hshr := evalInt_shr_u64 2 2 (by decide) (by decide) hrsub (Nat.cast_nonneg _) (by omega)
      rw [show ((4 * (r % 16) : ℕ) : ℤ) / 2 ^ 2 = ((r % 16 : ℕ) : ℤ) by omega] at hshr
      have hand := evalInt_and_u64 15 hshr (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
      simp only [Int.toNat_natCast, show (15 : ℤ).toNat = 15 by decide,
        nat_and_15_of_lt16 (r % 16) (Nat.mod_lt _ (by decide))] at hand
      rw [evalInt_shl64_lit (bas := .u) 4 4 (by decide) (by decide) hand,
          show ((r % 16 : ℕ) : ℤ) * 2 ^ 4 = (((r % 16) * 16 : ℕ) : ℤ) by push_cast; ring,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have hor_comb : ∀ (rx : SymTerm), evalInt env M₀ rx = some (((r % 16) * 16 : ℕ) : ℤ) →
      evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) cor rx) (.const 0)) =
        some (((r % 16) * 16 + u : ℕ) : ℤ) := by
    intro rx hrx
    have hor1 := evalInt_or_u64 hcor hrx (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
    simp only [Int.toNat_natCast] at hor1
    rw [Nat.or_comm, or_eq_add_of_dvd 4 ⟨r % 16, by ring⟩ hu16] at hor1
    have hor2 := evalInt_or_u64 hor1 (evalInt_const env M₀ 0) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simpa only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 by decide, Nat.or_zero] using hor2
  have hwt0 := hwt0_def ▸ hor_comb t93 ht93
  have hwt1 := hwt1_def ▸ hor_comb rshl hrshl
  refine ⟨ht89, ht88, ht31, ?_⟩
  by_cases hcu : paramInt L 224 .w64 = 0
  · simp only [hcu, ↓reduceIte] at ht3
    rw [evalInt, evalVal_selp_true (evalVal_of_evalInt ht3), ← evalInt]; exact hwt0
  · simp only [hcu, ↓reduceIte] at ht3
    rw [evalInt, evalVal_selp_false (evalVal_of_evalInt ht3), ← evalInt]; exact hwt1

set_option maxHeartbeats 8000000 in
private theorem dqa_writer_branch {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (cuts : CutVal)
    (b_f : Fin sz.B) (i_f : Fin (sz.seqlen_q b_f)) (h_f : Fin sz.H) (d_f : Fin sz.D)
    (w : WriteEventSummary) (half s_idx sub : Nat)
    (hh : half < 2) (hs : s_idx < 4) (hsub : sub < 4)
    { site : Nat } { addrTerm rowTerm colTerm wthTerm : SymTerm } { wdom : List SymTerm }
    (hs_eq : (dqAccumRowZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat / 16 = s_idx)
    (hhalf_eq : (dqAccumColZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat / 64 = half)
    (hsub_eq : (dqAccumColZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat % 4 = sub)
    (hw_mem : w ∈ summary.writes)
    (hw_wt :
      let env := withCutVal cuts (atIndices (launchEnv L) [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)])
      let r := (dqAccumRowZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat
      let c := (dqAccumColZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat
      evalInt env M₀ t89 = some (h_f : ℤ) ∧
      evalInt env M₀ t88 = some (((i_f : ℕ) / 64 : ℕ) : ℤ) ∧
      evalInt env M₀ t31 = some (b_f : ℤ) ∧
      evalInt env M₀ wthTerm = some (((r % 16) * 16 + (c % 64) / 4 : ℕ) : ℤ))
    (hrow : ∀ cid t (hcx : cid.x < L.nctaid.x) (ht : t < 256),
      evalInt (cutIterEnv cuts L cid t none 0) M₀ rowTerm = some (64 * (cid.x : ℤ) + dqaClearRow s_idx sub t))
    (hcol : ∀ cid t (ht : t < 256),
      evalInt (cutIterEnv cuts L cid t none 0) M₀ colTerm = some (dqaClearCol half s_idx sub t))
    (hw_eq : w = { site := site, guard := t7, addr := addrTerm, bytes := 4, span := 1,
                   elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), rowTerm, t22, colTerm] },
                   loop := none, atomic := false,
                   writerCta := [(Var.sreg .ctaidX, t88), (Var.sreg .ctaidY, t31), (Var.sreg .ctaidZ, t89)],
                   writerThread := wthTerm, writerInst := [], writerDomain := wdom } := by rfl) :
    ∃ w' ∈ summary.writes, w'.elem.view = 1 ∧ ∃ cid t iter,
      w'.writerAt L M₀ cuts [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] = some (cid, t, iter) ∧
      InGrid L summary.ntid cid t ∧
      LoopSummary.InIteration w'.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
      HoldsIn (cutIterEnv cuts L cid t w'.loop iter) M₀ w'.guard ∧
      runPos [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] w'.span < w'.span ∧
      (w'.elem.indicesAt (cutIterEnv cuts L cid t w'.loop iter) M₀).map
        (bumpLast · (runPos [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] w'.span)) =
          some [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] := by
  subst hw_eq
  have hd128 : (d_f : ℕ) < 128 := by have := d_f.isLt; have := F.hD_bounds; omega
  have him64 : (i_f : ℕ) % 64 < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨_, _, _, _, _, _, _, htid_lt, _, _, hinv_r, hinv_c⟩ := dqaClear_inv ((i_f : ℕ) % 64) d_f him64 hd128
  rw [hs_eq, hsub_eq] at hinv_r
  rw [hhalf_eq, hs_eq, hsub_eq] at hinv_c
  let r := (dqAccumRowZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat
  let c := (dqAccumColZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat
  let tid : Nat := (r % 16) * 16 + (c % 64) / 4
  let cid : Dim3 := ⟨(i_f : ℕ) / 64, b_f, h_f⟩
  have hseq_le : (sz.seqlen_q b_f : ℤ) ≤ paramInt L 180 .w32 := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · rw [(F.h_cu_zero hcu).1 b_f]
    · obtain ⟨_, _, _, _, _, _, hall_b⟩ := F.h_cu_nz hcu
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsle⟩ := hall_b b_f
      exact hsle
  have hcx : cid.x < L.nctaid.x := by
    have := F.hgx; have := i_f.isLt; dsimp only [cid]; omega
  have hgrid : InGrid L summary.ntid cid tid := by
    rw [summary_ntid]
    exact ⟨hcx, F.hgy.symm ▸ b_f.isLt, F.hgz.symm ▸ h_f.isLt, htid_lt⟩
  obtain ⟨ht89, ht88, ht31, hwth⟩ := hw_wt
  have hwat : WriteEventSummary.writerAt
      { site := site, guard := t7, addr := addrTerm, bytes := 4, span := 1,
        elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), rowTerm, t22, colTerm] },
        loop := none, atomic := false,
        writerCta := [(Var.sreg .ctaidX, t88), (Var.sreg .ctaidY, t31), (Var.sreg .ctaidZ, t89)],
        writerThread := wthTerm, writerInst := [], writerDomain := wdom }
      L M₀ cuts [(b_f : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] = some (cid, tid, 0) :=
    writerAt_xyz ht88 ht31 ht89 hwth
  let env := cutIterEnv cuts L cid tid none 0
  have he : EnvAgrees L cid tid env := envAgrees_cutIterEnv cuts L cid tid none 0
  have hgd : HoldsIn env M₀ t7 := by
    have ht7 := eval_t7 F he hcx (by dsimp only [cid]; exact b_f.isLt)
    dsimp only [cid] at ht7; simp only [Fin.eta] at ht7
    rw [holdsIn_iff_evalInt ht7]
    have hlt_i : 64 * (((i_f : ℕ) / 64 : ℕ) : ℤ) < (sz.seqlen_q b_f : ℤ) := by have := i_f.isLt; omega
    simp only [hlt_i, ↓reduceIte]; try decide
  have hcy_v : evalInt env M₀ (.var (.sreg .ctaidY)) = some (b_f : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcy, cid]
  have hcz_v : evalInt env M₀ (.var (.sreg .ctaidZ)) = some (h_f : ℤ) := by simp [evalInt, SymTerm.evalVal, he.hcz, cid]
  have ht22 : evalInt env M₀ t22 = some (h_f : ℤ) := evalInt_cvt_s32_64_nonneg (sd := false) hcz_v (Nat.cast_nonneg _) (by have := h_f.isLt; have := F.hH_lt; omega)
  have hrow_ev := hrow cid tid hcx htid_lt
  have hcol_ev := hcol cid tid htid_lt
  change evalInt env M₀ rowTerm = some (64 * (cid.x : ℤ) + dqaClearRow s_idx sub tid) at hrow_ev
  change evalInt env M₀ colTerm = some (dqaClearCol half s_idx sub tid) at hcol_ev
  rw [hinv_r, show 64 * (cid.x : ℤ) + (((i_f : ℕ) % 64 : ℕ) : ℤ) = (i_f : ℤ) by dsimp only [cid]; omega] at hrow_ev
  rw [hinv_c] at hcol_ev
  have hidx_ev := indicesAt_4_eq (v := 1) hcy_v hrow_ev ht22 hcol_ev
  refine ⟨_, hw_mem, rfl, cid, tid, 0, hwat, hgrid, rfl, hgd, by simp [runPos], ?_⟩
  change (ViewElem.indicesAt _ env M₀).map _ = _
  rw [hidx_ev]; simp [runPos, bumpLast]

set_option maxHeartbeats 8000000 in
/-- Unconditional `elements_written` on `dq_accum` (`k = 1`): all 32 `dq_accum` zero-writes cover
every state element `[b, i, h, d]` unconditionally (independent of Issue #3162). -/
theorem dq_accum_elements_written : summary.ElementsWrittenOn (memSpec (𝕜 := 𝕜)) 1 := by
  intro L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  dsimp only [MemSpec.of, memSpec] at sz s i
  dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
  rw [clear_eq_of_pre hpre] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hview with hv_eq; subst hv_eq
  rcases idx with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
  have F := launch_pre_facts hL hM hpre (lq_pos_of_elem hL hpre b_f (lt_of_le_of_lt (Nat.zero_le _) i_f.isLt))
  simp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar]
  have hd128 : (d_f : ℕ) < 128 := by have := d_f.isLt; have := F.hD_bounds; omega
  have him64 : (i_f : ℕ) % 64 < 64 := Nat.mod_lt _ (by decide)
  have hseq_le : (sz.seqlen_q b_f : ℤ) ≤ paramInt L 180 .w32 := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · rw [(F.h_cu_zero hcu).1 b_f]
    · obtain ⟨_, _, _, _, _, _, hall_b⟩ := F.h_cu_nz hcu
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsle⟩ := hall_b b_f
      exact hsle
  have hi_lq : (i_f : ℤ) < paramInt L 180 .w32 := by have := i_f.isLt; omega
  obtain ⟨_, _, _, _, hs4, hhalf2, hsub4, _, _, _, _, _⟩ := dqaClear_inv ((i_f : ℕ) % 64) d_f him64 hd128
  rcases (by omega : (dqAccumColZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat / 64 = 0 ∨
      (dqAccumColZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat / 64 = 1) with hhalf_eq | hhalf_eq <;>
    rcases (by omega : (dqAccumRowZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat / 16 = 0 ∨
        (dqAccumRowZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat / 16 = 1 ∨
        (dqAccumRowZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat / 16 = 2 ∨
        (dqAccumRowZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat / 16 = 3) with hs_eq | hs_eq | hs_eq | hs_eq <;>
    rcases (by omega : (dqAccumColZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat % 4 = 0 ∨
        (dqAccumColZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat % 4 = 1 ∨
        (dqAccumColZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat % 4 = 2 ∨
        (dqAccumColZ (((i_f : ℕ) % 64 : ℕ) : ℤ) d_f).toNat % 4 = 3) with hsub_eq | hsub_eq | hsub_eq | hsub_eq
  · -- half=0, s=0, sub=0
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 0 0
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 2) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 0 0
        0 0 t90 t91 t96 t94 t97
        hs_eq hhalf_eq hsub_eq (Or.inl ⟨rfl, rfl⟩) (by unfold t91; rfl)
        (Or.inl rfl)
        (by unfold t94; rfl) (by unfold t97; rfl))
      (fun cid t hcx ht => eval_dqa_row_0_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_0_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=0, sub=1
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 0 1
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 3) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 0 1
        4 0 t111 t112 t96 t113 t114
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t111; rfl)) (by unfold t112; rfl)
        (Or.inl rfl)
        (by unfold t113; rfl) (by unfold t114; rfl))
      (fun cid t hcx ht => eval_dqa_row_0_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_0_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=0, sub=2
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 0 2
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 4) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 0 2
        8 0 t125 t126 t96 t127 t128
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t125; rfl)) (by unfold t126; rfl)
        (Or.inl rfl)
        (by unfold t127; rfl) (by unfold t128; rfl))
      (fun cid t hcx ht => eval_dqa_row_0_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_0_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=0, sub=3
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 0 3
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 5) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 0 3
        12 0 t139 t140 t96 t141 t142
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t139; rfl)) (by unfold t140; rfl)
        (Or.inl rfl)
        (by unfold t141; rfl) (by unfold t142; rfl))
      (fun cid t hcx ht => eval_dqa_row_0_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_0_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=1, sub=0
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 1 0
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 6) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 1 0
        0 64 t90 t91 t161 t94 t162
        hs_eq hhalf_eq hsub_eq (Or.inl ⟨rfl, rfl⟩) (by unfold t91; rfl)
        (Or.inr ⟨t160, by unfold t160; rfl, by unfold t161; rfl⟩)
        (by unfold t94; rfl) (by unfold t162; rfl))
      (fun cid t hcx ht => eval_dqa_row_1_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_1_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=1, sub=1
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 1 1
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 7) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 1 1
        4 64 t111 t112 t161 t113 t166
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t111; rfl)) (by unfold t112; rfl)
        (Or.inr ⟨t160, by unfold t160; rfl, by unfold t161; rfl⟩)
        (by unfold t113; rfl) (by unfold t166; rfl))
      (fun cid t hcx ht => eval_dqa_row_1_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_1_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=1, sub=2
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 1 2
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 8) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 1 2
        8 64 t125 t126 t161 t127 t169
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t125; rfl)) (by unfold t126; rfl)
        (Or.inr ⟨t160, by unfold t160; rfl, by unfold t161; rfl⟩)
        (by unfold t127; rfl) (by unfold t169; rfl))
      (fun cid t hcx ht => eval_dqa_row_1_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_1_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=1, sub=3
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 1 3
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 9) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 1 3
        12 64 t139 t140 t161 t141 t172
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t139; rfl)) (by unfold t140; rfl)
        (Or.inr ⟨t160, by unfold t160; rfl, by unfold t161; rfl⟩)
        (by unfold t141; rfl) (by unfold t172; rfl))
      (fun cid t hcx ht => eval_dqa_row_1_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_1_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=2, sub=0
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 2 0
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 10) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 2 0
        0 128 t90 t91 t189 t94 t190
        hs_eq hhalf_eq hsub_eq (Or.inl ⟨rfl, rfl⟩) (by unfold t91; rfl)
        (Or.inr ⟨t188, by unfold t188; rfl, by unfold t189; rfl⟩)
        (by unfold t94; rfl) (by unfold t190; rfl))
      (fun cid t hcx ht => eval_dqa_row_2_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_2_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=2, sub=1
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 2 1
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 11) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 2 1
        4 128 t111 t112 t189 t113 t194
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t111; rfl)) (by unfold t112; rfl)
        (Or.inr ⟨t188, by unfold t188; rfl, by unfold t189; rfl⟩)
        (by unfold t113; rfl) (by unfold t194; rfl))
      (fun cid t hcx ht => eval_dqa_row_2_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_2_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=2, sub=2
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 2 2
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 12) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 2 2
        8 128 t125 t126 t189 t127 t197
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t125; rfl)) (by unfold t126; rfl)
        (Or.inr ⟨t188, by unfold t188; rfl, by unfold t189; rfl⟩)
        (by unfold t127; rfl) (by unfold t197; rfl))
      (fun cid t hcx ht => eval_dqa_row_2_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_2_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=2, sub=3
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 2 3
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 13) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 2 3
        12 128 t139 t140 t189 t141 t200
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t139; rfl)) (by unfold t140; rfl)
        (Or.inr ⟨t188, by unfold t188; rfl, by unfold t189; rfl⟩)
        (by unfold t141; rfl) (by unfold t200; rfl))
      (fun cid t hcx ht => eval_dqa_row_2_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_2_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=3, sub=0
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 3 0
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 14) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 3 0
        0 192 t90 t91 t216 t94 t217
        hs_eq hhalf_eq hsub_eq (Or.inl ⟨rfl, rfl⟩) (by unfold t91; rfl)
        (Or.inr ⟨t215, by unfold t215; rfl, by unfold t216; rfl⟩)
        (by unfold t94; rfl) (by unfold t217; rfl))
      (fun cid t hcx ht => eval_dqa_row_3_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_3_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=3, sub=1
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 3 1
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 15) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 3 1
        4 192 t111 t112 t216 t113 t221
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t111; rfl)) (by unfold t112; rfl)
        (Or.inr ⟨t215, by unfold t215; rfl, by unfold t216; rfl⟩)
        (by unfold t113; rfl) (by unfold t221; rfl))
      (fun cid t hcx ht => eval_dqa_row_3_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_3_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=3, sub=2
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 3 2
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 16) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 3 2
        8 192 t125 t126 t216 t127 t224
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t125; rfl)) (by unfold t126; rfl)
        (Or.inr ⟨t215, by unfold t215; rfl, by unfold t216; rfl⟩)
        (by unfold t127; rfl) (by unfold t224; rfl))
      (fun cid t hcx ht => eval_dqa_row_3_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_3_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=0, s=3, sub=3
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 0 3 3
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 17) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 0 3 3
        12 192 t139 t140 t216 t141 t227
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t139; rfl)) (by unfold t140; rfl)
        (Or.inr ⟨t215, by unfold t215; rfl, by unfold t216; rfl⟩)
        (by unfold t141; rfl) (by unfold t227; rfl))
      (fun cid t hcx ht => eval_dqa_row_3_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_0_3_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=0, sub=0
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 0 0
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 18) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 0 0
        256 0 t230 t231 t96 t232 t233
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t230; rfl)) (by unfold t231; rfl)
        (Or.inl rfl)
        (by unfold t232; rfl) (by unfold t233; rfl))
      (fun cid t hcx ht => eval_dqa_row_0_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_0_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=0, sub=1
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 0 1
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 19) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 0 1
        260 0 t237 t238 t96 t239 t240
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t237; rfl)) (by unfold t238; rfl)
        (Or.inl rfl)
        (by unfold t239; rfl) (by unfold t240; rfl))
      (fun cid t hcx ht => eval_dqa_row_0_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_0_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=0, sub=2
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 0 2
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 20) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 0 2
        264 0 t244 t245 t96 t246 t247
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t244; rfl)) (by unfold t245; rfl)
        (Or.inl rfl)
        (by unfold t246; rfl) (by unfold t247; rfl))
      (fun cid t hcx ht => eval_dqa_row_0_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_0_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=0, sub=3
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 0 3
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 21) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 0 3
        268 0 t251 t252 t96 t253 t254
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t251; rfl)) (by unfold t252; rfl)
        (Or.inl rfl)
        (by unfold t253; rfl) (by unfold t254; rfl))
      (fun cid t hcx ht => eval_dqa_row_0_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_0_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=1, sub=0
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 1 0
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 22) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 1 0
        256 64 t230 t231 t161 t232 t258
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t230; rfl)) (by unfold t231; rfl)
        (Or.inr ⟨t160, by unfold t160; rfl, by unfold t161; rfl⟩)
        (by unfold t232; rfl) (by unfold t258; rfl))
      (fun cid t hcx ht => eval_dqa_row_1_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_1_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=1, sub=1
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 1 1
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 23) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 1 1
        260 64 t237 t238 t161 t239 t259
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t237; rfl)) (by unfold t238; rfl)
        (Or.inr ⟨t160, by unfold t160; rfl, by unfold t161; rfl⟩)
        (by unfold t239; rfl) (by unfold t259; rfl))
      (fun cid t hcx ht => eval_dqa_row_1_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_1_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=1, sub=2
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 1 2
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 24) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 1 2
        264 64 t244 t245 t161 t246 t260
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t244; rfl)) (by unfold t245; rfl)
        (Or.inr ⟨t160, by unfold t160; rfl, by unfold t161; rfl⟩)
        (by unfold t246; rfl) (by unfold t260; rfl))
      (fun cid t hcx ht => eval_dqa_row_1_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_1_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=1, sub=3
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 1 3
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 25) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 1 3
        268 64 t251 t252 t161 t253 t261
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t251; rfl)) (by unfold t252; rfl)
        (Or.inr ⟨t160, by unfold t160; rfl, by unfold t161; rfl⟩)
        (by unfold t253; rfl) (by unfold t261; rfl))
      (fun cid t hcx ht => eval_dqa_row_1_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_1_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=2, sub=0
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 2 0
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 26) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 2 0
        256 128 t230 t231 t189 t232 t263
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t230; rfl)) (by unfold t231; rfl)
        (Or.inr ⟨t188, by unfold t188; rfl, by unfold t189; rfl⟩)
        (by unfold t232; rfl) (by unfold t263; rfl))
      (fun cid t hcx ht => eval_dqa_row_2_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_2_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=2, sub=1
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 2 1
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 27) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 2 1
        260 128 t237 t238 t189 t239 t264
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t237; rfl)) (by unfold t238; rfl)
        (Or.inr ⟨t188, by unfold t188; rfl, by unfold t189; rfl⟩)
        (by unfold t239; rfl) (by unfold t264; rfl))
      (fun cid t hcx ht => eval_dqa_row_2_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_2_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=2, sub=2
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 2 2
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 28) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 2 2
        264 128 t244 t245 t189 t246 t265
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t244; rfl)) (by unfold t245; rfl)
        (Or.inr ⟨t188, by unfold t188; rfl, by unfold t189; rfl⟩)
        (by unfold t246; rfl) (by unfold t265; rfl))
      (fun cid t hcx ht => eval_dqa_row_2_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_2_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=2, sub=3
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 2 3
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 29) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 2 3
        268 128 t251 t252 t189 t253 t266
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t251; rfl)) (by unfold t252; rfl)
        (Or.inr ⟨t188, by unfold t188; rfl, by unfold t189; rfl⟩)
        (by unfold t253; rfl) (by unfold t266; rfl))
      (fun cid t hcx ht => eval_dqa_row_2_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_2_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=3, sub=0
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 3 0
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 30) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 3 0
        256 192 t230 t231 t216 t232 t268
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t230; rfl)) (by unfold t231; rfl)
        (Or.inr ⟨t215, by unfold t215; rfl, by unfold t216; rfl⟩)
        (by unfold t232; rfl) (by unfold t268; rfl))
      (fun cid t hcx ht => eval_dqa_row_3_0 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_3_0 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=3, sub=1
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 3 1
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 31) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 3 1
        260 192 t237 t238 t216 t239 t269
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t237; rfl)) (by unfold t238; rfl)
        (Or.inr ⟨t215, by unfold t215; rfl, by unfold t216; rfl⟩)
        (by unfold t239; rfl) (by unfold t269; rfl))
      (fun cid t hcx ht => eval_dqa_row_3_1 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_3_1 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=3, sub=2
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 3 2
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 32) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 3 2
        264 192 t244 t245 t216 t246 t270
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t244; rfl)) (by unfold t245; rfl)
        (Or.inr ⟨t215, by unfold t215; rfl, by unfold t216; rfl⟩)
        (by unfold t246; rfl) (by unfold t270; rfl))
      (fun cid t hcx ht => eval_dqa_row_3_2 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_3_2 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)
  · -- half=1, s=3, sub=3
    refine dqa_writer_branch F cuts b_f i_f h_f d_f _ 1 3 3
      (by decide) (by decide) (by decide) hs_eq hhalf_eq hsub_eq
      (List.mem_of_getElem? (i := 33) (by rw [summary_eq]; rfl))
      (eval_dqa_wt_pair F cuts b_f.isLt hi_lq h_f.isLt hd128 1 3 3
        268 192 t251 t252 t216 t253 t271
        hs_eq hhalf_eq hsub_eq (Or.inr (by unfold t251; rfl)) (by unfold t252; rfl)
        (Or.inr ⟨t215, by unfold t215; rfl, by unfold t216; rfl⟩)
        (by unfold t253; rfl) (by unfold t271; rfl))
      (fun cid t hcx ht => eval_dqa_row_3_3 F (envAgrees_cutIterEnv cuts L cid t none 0) hcx ht)
      (fun cid t ht => eval_dqa_col_1_3_3 M₀ (envAgrees_cutIterEnv cuts L cid t none 0) ht)

set_option maxHeartbeats 8000000 in
private theorem eval_dpsum_writer {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (cuts : CutVal)
    {b h i : Nat} (hb : b < sz.B) (hh : h < sz.H) (hi : (i : ℤ) < paramInt L 180 .w32) :
    let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i : ℤ)])
    evalInt env M₀ t25 = some (h : ℤ) ∧
    evalInt env M₀ t37 = some ((i / 64 : ℕ) : ℤ) ∧
    evalInt env M₀ t31 = some (b : ℤ) ∧
    (i % 64 < 32 →
      evalInt env M₀ (.app3 .selp t26 t39 (.app3 .selp t29 t41 (.app3 .selp t36 t39 t41))) =
        some (((i % 64) * 8 : ℕ) : ℤ)) ∧
    (32 ≤ i % 64 →
      evalInt env M₀ (.app3 .selp t26 t39 (.app3 .selp t29 t49 (.app3 .selp t36 t39 t49))) =
        some ((((i % 64) - 32) * 8 : ℕ) : ℤ)) := by
  dsimp only
  let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h : ℤ), (i : ℤ)])
  have hB := F.hB_lt; have hH := F.hH_lt; have hlq := F.hlq
  have ho0 : evalInt env M₀ (.var (.outIndex 0)) = some (b : ℤ) := rfl
  have ho1 : evalInt env M₀ (.var (.outIndex 1)) = some (h : ℤ) := rfl
  have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (i : ℤ) := rfl
  have hp224 : evalInt env M₀ (.var (.param 224 .w64)) = some (paramInt L 224 .w64) := by
    simp [env, withCutVal, atIndices, launchEnv, threadEnv, evalInt, SymTerm.evalVal, F.hload_224]
  have hp464 : evalInt env M₀ (.var (.param 464 .w8)) = some (paramInt L 464 .w8) := by
    simp [env, withCutVal, atIndices, launchEnv, threadEnv, evalInt, SymTerm.evalVal, F.hload_464]
  have ht3 : evalInt env M₀ t3 = some (if paramInt L 224 .w64 = 0 then 1 else 0) := by
    unfold t3
    rw [evalInt_setp_s64 hp224 (evalInt_const env M₀ 0)]
    simp only [Cmp.eval, decide_eq_true_eq, show toSigned .w64 0 = 0 by decide,
      toSigned_w64_eq_zero_iff F.hp_cu_fit.1 F.hp_cu_fit.2]
  have hunp0 : evalInt env M₀ t16 = some (if paramInt L 224 .w64 = 0 then 1 else 0) := by
    unfold t16; rw [evalInt_setp_s64 hp464 (evalInt_const env M₀ 0), F.h_unpad]
    by_cases hcu : paramInt L 224 .w64 = 0 <;> simp only [hcu, ↓reduceIte] <;> decide
  have hunp1 : evalInt env M₀ t18 = some (if paramInt L 224 .w64 = 0 then 0 else 1) := by
    unfold t18; rw [evalInt_pnot hunp0]; split_ifs <;> rfl
  have hpnot3 : evalInt env M₀ t35 = some (if paramInt L 224 .w64 = 0 then 0 else 1) := by
    unfold t35; rw [evalInt_pnot ht3]; split_ifs <;> rfl
  have hc1 := evalInt_pbin_and hunp0 ht3
  have hc2 := evalInt_pbin_and hunp1 ht3
  have hc3 := evalInt_pbin_and hunp0 hpnot3
  have hcz : evalInt env M₀ t25 = some (h : ℤ) := by
    unfold t25
    have hm := evalInt_mulLo64 (bas := .s) ho1 (evalInt_const env M₀ 4)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
    rw [evalInt_div_u64 4 hm (by omega) (by omega) (by decide)]; congr 1; omega
  have hoi0 : evalInt env M₀ t31 = some (b : ℤ) := by
    unfold t31
    have hm := evalInt_mulLo64 (bas := .s) ho0 (evalInt_const env M₀ 4)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
    rw [evalInt_div_u64 4 hm (by omega) (by omega) (by decide)]; congr 1; omega
  have hoi2_4 : evalInt env M₀ t27 = some (4 * (i : ℤ)) := by
    unfold t27
    rw [evalInt_mulLo64 (bas := .s) ho2 (evalInt_const env M₀ 4), show (i : ℤ) * 4 = 4 * (i : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have hcx0 : evalInt env M₀ t28 = some ((i / 64 : ℕ) : ℤ) := by
    unfold t28
    rw [evalInt_div_u64 256 hoi2_4 (by omega) (by omega) (by decide)]; congr 1; omega
  have hrem_full : evalInt env M₀ t33 = some (4 * (i : ℤ)) := by
    unfold t33 t30 t32
    have hb512_s := evalInt_mulLo64 (bas := .s) ho0 (evalInt_const env M₀ 512)
    have hb512_u := evalInt_mulLo64 (bas := .u) hoi0 (evalInt_const env M₀ 512)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hb512_s hb512_u
    have hadd := evalInt_add64 (bas := .s) hb512_s hoi2_4
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hadd
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt hadd, evalVal_of_evalInt hb512_u,
      Option.bind_some, fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some, Option.some.injEq]
    rw [show (b : ℤ) * 512 + 4 * (i : ℤ) - (b : ℤ) * 512 = 4 * (i : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have hcx1 : evalInt env M₀ t34 = some ((i / 64 : ℕ) : ℤ) := by
    unfold t34
    rw [evalInt_div_u64 256 hrem_full (by omega) (by omega) (by decide)]; congr 1; omega
  have sel4 : ∀ (x y : SymTerm) (v : ℤ), evalInt env M₀ x = some v → evalInt env M₀ y = some v →
      evalInt env M₀ (.app3 .selp t26 x (.app3 .selp t29 y (.app3 .selp t36 x y))) = some v := by
    intro x y v hx hy
    by_cases hcu : paramInt L 224 .w64 = 0
    · have hc1' : evalInt env M₀ t26 = some 1 := by unfold t26; rw [hc1]; simp [hcu]
      rw [evalInt, evalVal_selp_true (evalVal_of_evalInt hc1'), ← evalInt, hx]
    · have hc1' : evalInt env M₀ t26 = some 0 := by unfold t26; rw [hc1]; simp [hcu]
      have hc2' : evalInt env M₀ t29 = some 0 := by unfold t29; rw [hc2]; simp [hcu]
      have hc3' : evalInt env M₀ t36 = some 0 := by unfold t36; rw [hc3]; simp [hcu]
      rw [evalInt, evalVal_selp_false (evalVal_of_evalInt hc1'),
          evalVal_selp_false (evalVal_of_evalInt hc2'),
          evalVal_selp_false (evalVal_of_evalInt hc3'), ← evalInt, hy]
  have hcx : evalInt env M₀ t37 = some ((i / 64 : ℕ) : ℤ) := by
    unfold t37; exact sel4 _ _ _ hcx0 hcx1
  have hr0 : evalInt env M₀ t38 = some ((4 * (i % 64) : ℕ) : ℤ) := by
    unfold t38
    rw [evalInt_rem_u64 256 hoi2_4 (by omega) (by decide) (by decide)]; congr 1; omega
  have hr1 : evalInt env M₀ t40 = some ((4 * (i % 64) : ℕ) : ℤ) := by
    unfold t40
    rw [evalInt_rem_u64 256 hrem_full (by omega) (by decide) (by decide)]; congr 1; omega
  have mk_wt : ∀ (rx : SymTerm) (u : Nat), u < 64 → evalInt env M₀ rx = some ((4 * u : ℕ) : ℤ) →
      evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) rx (.const 2)) (.const 31)) (.const 3))) (.const 0)) =
        some (((u % 32) * 8 : ℕ) : ℤ) := by
    intro rx u hu hrx
    have hshr := evalInt_shr_u64 2 2 (by decide) (by decide) hrx (Nat.cast_nonneg _) (by omega)
    rw [show ((4 * u : ℕ) : ℤ) / 2 ^ 2 = (u : ℤ) by omega] at hshr
    have hand := evalInt_and_u64 31 hshr (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (31 : ℤ).toNat = 31 by decide, nat_and_31_eq_mod u hu] at hand
    have hshl := evalInt_shl64_lit (bas := .u) 3 3 (by decide) (by decide) hand
    rw [show ((u % 32 : ℕ) : ℤ) * 2 ^ 3 = (((u % 32) * 8 : ℕ) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at hshl
    have hor1 := evalInt_or_u64 (evalInt_const env M₀ 0) hshl (by decide) (by decide) (Nat.cast_nonneg _) (by omega)
    simp only [show (0 : ℤ).toNat = 0 by decide, Int.toNat_natCast, Nat.zero_or] at hor1
    have hor2 := evalInt_or_u64 hor1 (evalInt_const env M₀ 0) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simpa only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 by decide, Nat.or_zero] using hor2
  have him64 : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hwt0 : evalInt env M₀ t39 = some ((((i % 64) % 32) * 8 : ℕ) : ℤ) := by
    unfold t39; exact mk_wt _ (i % 64) him64 hr0
  have hwt1 : evalInt env M₀ t41 = some ((((i % 64) % 32) * 8 : ℕ) : ℤ) := by
    unfold t41; exact mk_wt _ (i % 64) him64 hr1
  refine ⟨hcz, hcx, hoi0, ?_, ?_⟩
  · intro hlt32
    have hmod32 : (i % 64) % 32 = i % 64 := Nat.mod_eq_of_lt hlt32
    rw [hmod32] at hwt0 hwt1
    exact sel4 _ _ _ hwt0 hwt1
  · intro hge32
    have hmod32 : (i % 64) % 32 = (i % 64) - 32 := by omega
    rw [hmod32] at hwt0
    have hr1_sub : evalInt env M₀ t48 = some ((4 * ((i % 64) - 32) : ℕ) : ℤ) := by
      unfold t48
      rw [evalInt, SymTerm.evalVal]
      simp only [Option.bind_eq_bind, evalVal_of_evalInt hr1, SymTerm.evalVal, Option.bind_some,
        fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some, Option.some.injEq]
      have h1 : ((4 * (i % 64) : ℕ) : ℤ) - 128 = ((4 * ((i % 64) - 32) : ℕ) : ℤ) := by omega
      rw [h1, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
    have hwt2 : evalInt env M₀ t49 = some ((((i % 64) - 32) * 8 : ℕ) : ℤ) := by
      unfold t49
      have h := mk_wt _ ((i % 64) - 32) (by omega) hr1_sub
      rwa [Nat.mod_eq_of_lt (by omega : (i % 64) - 32 < 32)] at h
    exact sel4 _ _ _ hwt0 hwt2

set_option maxHeartbeats 8000000 in
/-- Unconditional `elements_written` (`ElementsWritten`) across all output views of `summary`. -/
theorem elements_written : summary.ElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k _ L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
  dsimp only [MemSpec.of, memSpec] at sz s i
  have hcl := clear_eq_of_pre hpre
  rcases k with _ | _ | k
  · -- k = 0: dsoftmax_sum
    have hlay0 := hlay
    dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay0
    rw [hcl] at hlay0; injection hlay0 with hlay_eq; subst hlay_eq
    injection hview with hv_eq; subst hv_eq
    rcases idx with ⟨b_f, h_f, i_f, ⟨⟩⟩
    have F := launch_pre_facts hL hM hpre (lq_pos_of_elem hL hpre b_f (lt_of_le_of_lt (Nat.zero_le _) i_f.isLt))
    simp only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar]
    have hseq_le : (sz.seqlen_q b_f : ℤ) ≤ paramInt L 180 .w32 := by
      by_cases hcu : paramInt L 224 .w64 = 0
      · rw [(F.h_cu_zero hcu).1 b_f]
      · obtain ⟨_, _, _, _, _, _, hall_b⟩ := F.h_cu_nz hcu
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsle⟩ := hall_b b_f
        exact hsle
    have hi_lq : (i_f : ℤ) < paramInt L 180 .w32 := by have := i_f.isLt; omega
    obtain ⟨hw_cz, hw_cx, hw_cy, hw_t0, hw_t1⟩ := eval_dpsum_writer F cuts b_f.isLt h_f.isLt hi_lq
    let cid : Dim3 := ⟨(i_f : ℕ) / 64, b_f, h_f⟩
    have hcx : cid.x < L.nctaid.x := by have := F.hgx; have := i_f.isLt; dsimp only [cid]; omega
    by_cases hlt32 : (i_f : ℕ) % 64 < 32
    · let tid : Nat := ((i_f : ℕ) % 64) * 8
      have htid_lt : tid < 256 := by dsimp only [tid]; omega
      have hgrid : InGrid L summary.ntid cid tid := by
        rw [summary_ntid]; exact ⟨hcx, F.hgy.symm ▸ b_f.isLt, F.hgz.symm ▸ h_f.isLt, htid_lt⟩
      obtain ⟨w0, hw0_mem, hw0_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 0) (by rw [summary_eq]; rfl), rfl⟩
      subst hw0_eq
      let env := cutIterEnv cuts L cid tid none 0
      have he : EnvAgrees L cid tid env := envAgrees_cutIterEnv cuts L cid tid none 0
      have hgd : HoldsIn env M₀ t8 :=
        (holdsIn_t8 F he hcx (by dsimp only [cid]; exact b_f.isLt) htid_lt).mpr
          ⟨by dsimp only [cid]; simp only [Fin.eta]; have := i_f.isLt; omega, by dsimp only [tid]; omega⟩
      obtain ⟨hb0_ev, _, hcz_ev, hi0_ev, _⟩ := eval_dpsum_elem_indices F he hcx b_f.isLt h_f.isLt htid_lt
      have hi0_eq : 64 * (cid.x : ℤ) + (tid / 8 : ℕ) = (i_f : ℤ) := by dsimp only [cid, tid]; omega
      rw [hi0_eq] at hi0_ev
      have hidx := indicesAt_3_eq (v := 0) hb0_ev hcz_ev hi0_ev
      refine ⟨_, hw0_mem, rfl, cid, tid, 0, writerAt_zxy hw_cz hw_cx hw_cy (hw_t0 hlt32), hgrid, rfl, hgd, by simp [runPos], ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx]; simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, cid]; rfl
    · have hge32 : 32 ≤ (i_f : ℕ) % 64 := by omega
      let tid : Nat := (((i_f : ℕ) % 64) - 32) * 8
      have htid_lt : tid < 256 := by have : (i_f : ℕ) % 64 < 64 := Nat.mod_lt _ (by decide); dsimp only [tid]; omega
      have hgrid : InGrid L summary.ntid cid tid := by
        rw [summary_ntid]; exact ⟨hcx, F.hgy.symm ▸ b_f.isLt, F.hgz.symm ▸ h_f.isLt, htid_lt⟩
      obtain ⟨w1, hw1_mem, hw1_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 1) (by rw [summary_eq]; rfl), rfl⟩
      subst hw1_eq
      let env := cutIterEnv cuts L cid tid none 0
      have he : EnvAgrees L cid tid env := envAgrees_cutIterEnv cuts L cid tid none 0
      have hgd : HoldsIn env M₀ t8 :=
        (holdsIn_t8 F he hcx (by dsimp only [cid]; exact b_f.isLt) htid_lt).mpr
          ⟨by dsimp only [cid]; simp only [Fin.eta]; have := i_f.isLt; omega, by dsimp only [tid]; omega⟩
      obtain ⟨_, hb1_ev, hcz_ev, _, hi1_ev⟩ := eval_dpsum_elem_indices F he hcx b_f.isLt h_f.isLt htid_lt
      have hi1_eq : 64 * (cid.x : ℤ) + 32 + (tid / 8 : ℕ) = (i_f : ℤ) := by
        have : (i_f : ℕ) % 64 < 64 := Nat.mod_lt _ (by decide); dsimp only [cid, tid]; omega
      rw [hi1_eq] at hi1_ev
      have hidx := indicesAt_3_eq (v := 0) hb1_ev hcz_ev hi1_ev
      refine ⟨_, hw1_mem, rfl, cid, tid, 0, writerAt_zxy hw_cz hw_cx hw_cy (hw_t1 hge32), hgrid, rfl, hgd, by simp [runPos], ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx]; simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, cid]; rfl
  · exact dq_accum_elements_written L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
  · dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec] at hlay
    rw [hcl] at hlay; injection hlay with hl'; subst hl'; nomatch hview

theorem elements_written_under_safe3162 :
    ∀ k : Nat, summary.isAtomicAccumView k = false →
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
        SafeFromIssue3162 L M₀ sz →
        summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
        (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        summary.CutValSatisfies L M₀ cuts →
        ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view, layout.outputs[k]? = some view →
          ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = k ∧ ∃ cid t iter,
            w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
            LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
            HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
            runPos idx.toInts w.span < w.span ∧
            (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
              (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts :=
  fun k hk L M₀ sz s i cuts _ => elements_written k hk L M₀ sz s i cuts

/-- Full Structural Correctness Bundle under `SafeFromIssue3162`. -/
theorem all_structural_under_safe3162 :
    summary.AllStructuralUnder (memSpec (𝕜 := 𝕜)) SafeFromIssue3162 where
  view_forms := view_forms
  output_places := output_places_under_safe3162
  cuts_hold := fun L M₀ sz s i cuts _ => cuts_hold L M₀ sz s i cuts
  writes_land := writes_land_under_safe3162
  read_events_land := fun L M₀ sz s i cuts _ => read_events_land L M₀ sz s i cuts
  one_writer := one_writer_under_safe3162
  elements_written := elements_written_under_safe3162

end StructuralProofs

/-! ## 10. Concrete Upstream Bug #3162 Disproof (`not_writes_land_issue3162`) -/

section Issue3162Counterexample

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
    · rw [Mem.rd_wr_ne _ _ (by intro heq; have : n = k := Nat.eq_of_mul_eq_mul_right hstep (Nat.add_left_cancel heq); exact hkn this.symm)]
      exact rd_writeRange_hit m base step c hstep n k (by omega)

private theorem rd_writeRange_outside (m : Mem ℝ) (base step : Nat) (c : Cell ℝ) (hstep : 0 < step) :
    ∀ (n a : Nat), (a < base ∨ base + n * step ≤ a) → (writeRange m base step c n).rd a = m.rd a
  | 0, _, _ => rfl
  | n + 1, a, hout => by
    dsimp only [writeRange]
    have hlt_s : n * step < (n + 1) * step := by
      rw [Nat.add_one_mul]; omega
    have hne : base + n * step ≠ a := by
      rcases hout with h | h <;> omega
    rw [Mem.rd_wr_ne _ _ hne]
    apply rd_writeRange_outside m base step c hstep
    rcases hout with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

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
  rw [Mem.memRead_rd, h]
  simp

private theorem intAt?_of_rd_int {m : Mem ℝ} {a : Addr} {w : Width} {z : ℤ}
    (h : m.rd a = some ⟨w, .int z⟩) :
    MemRead.load m a w = some (.int z) ∧ MemRead.intAt? m a w = some z := by
  have hl := load_of_rd_some h
  exact ⟨hl, by simp [MemRead.intAt?, hl]⟩

private def paramMem3162 : Mem ℝ :=
  (((((((((((((((((((Mem.empty
    |>.wr 96  (some ⟨.w32, .int 2⟩))
    |>.wr 112 (some ⟨.w64, .int 8192⟩))
    |>.wr 128 (some ⟨.w64, .int 256⟩))
    |>.wr 136 (some ⟨.w64, .int 256⟩))
    |>.wr 144 (some ⟨.w64, .int 128⟩))
    |>.wr 176 (some ⟨.w32, .int 1⟩))
    |>.wr 180 (some ⟨.w32, .int 1⟩))
    |>.wr 192 (some ⟨.w32, .int 128⟩))
    |>.wr 196 (some ⟨.w32, .int 128⟩))
    |>.wr 204 (some ⟨.w32, .int 128⟩))
    |>.wr 212 (some ⟨.w32, .int 2147483520⟩))
    |>.wr 224 (some ⟨.w64, .int 4096⟩))
    |>.wr 372 (some ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩))
    |>.wr 464 (some ⟨.w8,  .int 1⟩))
    |>.wr 472 (some ⟨.w64, .int 16384⟩))
    |>.wr 504 (some ⟨.w64, .int 65536⟩))
    |>.wr 528 (some ⟨.w64, .int 256⟩))
    |>.wr 536 (some ⟨.w64, .int 256⟩))
    |>.wr 544 (some ⟨.w64, .int 128⟩))
    |>.wr 624 (some ⟨.w64, .int 17592186044416⟩)

private def L3162 : Launch ℝ := {
  param := paramMem3162
  nctaid := ⟨1, 1, 2⟩
  ntid := some ⟨256, 1, 1⟩
}

private def M3162 : Mem ℝ :=
  let m0 := (Mem.empty.wr 4096 (some ⟨.w32, .int 0⟩)).wr 4100 (some ⟨.w32, .int 1⟩)
  let m1 := writeRange m0 8192 2 ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ 256
  let m2 := writeRange m1 16384 2 ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ 256
  writeRange m2 65536 4 ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ 16384

private def sz3162 : Sizes := {
  B := 1, H := 2, D := 128, seqlen_q := fun _ => 1, clear := true
}

private def s3162 : (memSpec (𝕜 := ℝ)).State sz3162 := fun _ _ _ _ => 0

private def i3162 : (memSpec (𝕜 := ℝ)).In sz3162 := {
  o := fun _ _ _ _ => 0
  dout := fun _ _ _ _ => 0
  Clear_dQaccum := true
}

private theorem param3162_rd :
    paramMem3162.rd 96  = some ⟨.w32, .int 2⟩ ∧
    paramMem3162.rd 112 = some ⟨.w64, .int 8192⟩ ∧
    paramMem3162.rd 128 = some ⟨.w64, .int 256⟩ ∧
    paramMem3162.rd 136 = some ⟨.w64, .int 256⟩ ∧
    paramMem3162.rd 144 = some ⟨.w64, .int 128⟩ ∧
    paramMem3162.rd 176 = some ⟨.w32, .int 1⟩ ∧
    paramMem3162.rd 180 = some ⟨.w32, .int 1⟩ ∧
    paramMem3162.rd 192 = some ⟨.w32, .int 128⟩ ∧
    paramMem3162.rd 196 = some ⟨.w32, .int 128⟩ ∧
    paramMem3162.rd 204 = some ⟨.w32, .int 128⟩ ∧
    paramMem3162.rd 212 = some ⟨.w32, .int 2147483520⟩ ∧
    paramMem3162.rd 224 = some ⟨.w64, .int 4096⟩ ∧
    paramMem3162.rd 372 = some ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩ ∧
    paramMem3162.rd 464 = some ⟨.w8,  .int 1⟩ ∧
    paramMem3162.rd 472 = some ⟨.w64, .int 16384⟩ ∧
    paramMem3162.rd 504 = some ⟨.w64, .int 65536⟩ ∧
    paramMem3162.rd 528 = some ⟨.w64, .int 256⟩ ∧
    paramMem3162.rd 536 = some ⟨.w64, .int 256⟩ ∧
    paramMem3162.rd 544 = some ⟨.w64, .int 128⟩ ∧
    paramMem3162.rd 624 = some ⟨.w64, .int 17592186044416⟩ := by
  simp only [paramMem3162, Mem.rd_wr_ne, Mem.rd_wr_eq, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self]

private theorem memIntFits_M3162 : MemIntFits M3162 := by
  intro a w z hload
  have hrd_form : ∀ (b : Addr) (c : Cell ℝ), M3162.rd b = some c →
      c = ⟨.w32, .int 0⟩ ∨ c = ⟨.w32, .int 1⟩ ∨ ∃ fmt v, c.v = .num fmt v := by
    intro b c hc
    unfold M3162 at hc
    rcases rd_writeRange_cases _ 65536 4 _ 16384 b with h3 | h3
    · rw [h3] at hc; injection hc with hc; subst hc; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
    · rw [h3] at hc
      rcases rd_writeRange_cases _ 16384 2 _ 256 b with h2 | h2
      · rw [h2] at hc; injection hc with hc; subst hc; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
      · rw [h2] at hc
        rcases rd_writeRange_cases _ 8192 2 _ 256 b with h1 | h1
        · rw [h1] at hc; injection hc with hc; subst hc; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
        · rw [h1] at hc
          by_cases ha1 : 4100 = b
          · subst ha1; rw [Mem.rd_wr_eq] at hc; injection hc with hc; exact Or.inr (Or.inl hc.symm)
          · rw [Mem.rd_wr_ne _ _ ha1] at hc
            by_cases ha0 : 4096 = b
            · subst ha0; rw [Mem.rd_wr_eq] at hc; injection hc with hc; exact Or.inl hc.symm
            · rw [Mem.rd_wr_ne _ _ ha0, Mem.rd_empty] at hc; nomatch hc
  unfold MemRead.load at hload
  have hor_split : ∀ {o1 o2 : Option (Val ℝ)}, (o1 <|> o2) = some (.int z) → o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases hrd : M3162.rd a with
    | none => simp [hrd] at h1
    | some c =>
      simp only [hrd] at h1; split_ifs at h1 with hcw
      rcases hrd_form a c hrd with rfl | rfl | ⟨fmt, v, hnum⟩
      · simp only [Option.some.injEq, Val.int.injEq] at h1; subst hcw h1; decide
      · simp only [Option.some.injEq, Val.int.injEq] at h1; subst hcw h1; decide
      · rw [hnum] at h1; nomatch h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2 with hz0
      simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2
      cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? M3162 a hw' with
          | none => simp [hlo] at h3
          | some vlo =>
            simp only [hlo, Option.bind_some] at h3
            cases hhi : MemRead.cellAt? M3162 (a + hw'.bytes) hw' with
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
          cases hrd : M3162.rd (a - a % cw.bytes) with
          | none => simp [hrd] at hfn
          | some c =>
            by_cases hcw : c.w = cw
            · simp only [hrd, hcw, ↓reduceIte] at hfn
              rcases hrd_form (a - a % cw.bytes) c hrd with rfl | rfl | ⟨fmt, v, hnum⟩
              · simp only [Option.bind_some, Val.partAt, Val.intSliceAt, Option.none_or, Option.orElse_eq_orElse, Option.orElse_eq_or] at hfn
                split_ifs at hfn; simp only [Option.some.injEq, Val.int.injEq] at hfn; subst hfn
                exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
              · simp only [Option.bind_some, Val.partAt, Val.intSliceAt, Option.none_or, Option.orElse_eq_orElse, Option.orElse_eq_or] at hfn
                split_ifs at hfn; simp only [Option.some.injEq, Val.int.injEq] at hfn; subst hfn
                exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
              · rw [hnum] at hfn; simp [Val.partAt, Val.intSliceAt] at hfn
            · simp [hrd, hcw] at hfn
        · have h5_unfold : MemRead.loadParts M3162 4 a w =
              (do let hw' ← w.half?
                  let v1 ← MemRead.cellAt? M3162 a hw' <|> MemRead.loadParts M3162 3 a hw'
                  let v2 ← MemRead.cellAt? M3162 (a + hw'.bytes) hw' <|> MemRead.loadParts M3162 3 (a + hw'.bytes) hw'
                  pure (v1.pair v2)) := rfl
          rw [h5_unfold] at h5
          cases hw : w.half? with
          | none => simp [hw] at h5
          | some hw' =>
            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h5
            cases hp1 : (MemRead.cellAt? M3162 a hw' <|> MemRead.loadParts M3162 3 a hw') with
            | none => simp [hp1] at h5
            | some v1 =>
              simp only [hp1, Option.bind_some] at h5
              cases hp2 : (MemRead.cellAt? M3162 (a + hw'.bytes) hw' <|> MemRead.loadParts M3162 3 (a + hw'.bytes) hw') with
              | none => simp [hp2] at h5
              | some v2 => simp [hp2] at h5

private theorem M3162_loads :
    MemRead.load M3162 4096 .w32 = some (.int 0) ∧
    MemRead.intAt? M3162 4096 .w32 = some 0 ∧
    MemRead.load M3162 4100 .w32 = some (.int 1) ∧
    MemRead.intAt? M3162 4100 .w32 = some 1 ∧
    (∀ (k : Nat), k < 256 → MemRead.load M3162 (8192 + k * 2) .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ))) ∧
    (∀ (k : Nat), k < 256 → MemRead.load M3162 (16384 + k * 2) .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ))) ∧
    (∀ (k : Nat), k < 16384 → MemRead.load M3162 (65536 + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ))) := by
  have h4096 : M3162.rd 4096 = some ⟨.w32, .int 0⟩ := by
    unfold M3162
    rw [rd_writeRange_outside _ _ _ _ (by decide) _ _ (Or.inl (by decide)),
        rd_writeRange_outside _ _ _ _ (by decide) _ _ (Or.inl (by decide)),
        rd_writeRange_outside _ _ _ _ (by decide) _ _ (Or.inl (by decide)),
        Mem.rd_wr_ne _ _ (by decide), Mem.rd_wr_eq]
  have h4100 : M3162.rd 4100 = some ⟨.w32, .int 1⟩ := by
    unfold M3162
    rw [rd_writeRange_outside _ _ _ _ (by decide) _ _ (Or.inl (by decide)),
        rd_writeRange_outside _ _ _ _ (by decide) _ _ (Or.inl (by decide)),
        rd_writeRange_outside _ _ _ _ (by decide) _ _ (Or.inl (by decide)),
        Mem.rd_wr_eq]
  refine ⟨(intAt?_of_rd_int h4096).1, (intAt?_of_rd_int h4096).2,
    (intAt?_of_rd_int h4100).1, (intAt?_of_rd_int h4100).2, ?_, ?_, ?_⟩
  · intro k hk
    apply load_of_rd_some
    unfold M3162
    rw [rd_writeRange_outside _ 65536 4 _ (by decide) 16384 _ (Or.inl (by omega)),
        rd_writeRange_outside _ 16384 2 _ (by decide) 256 _ (Or.inl (by omega))]
    exact rd_writeRange_hit _ 8192 2 _ (by decide) 256 k hk
  · intro k hk
    apply load_of_rd_some
    unfold M3162
    rw [rd_writeRange_outside _ 65536 4 _ (by decide) 16384 _ (Or.inl (by omega))]
    exact rd_writeRange_hit _ 16384 2 _ (by decide) 256 k hk
  · intro k hk
    apply load_of_rd_some
    unfold M3162
    exact rd_writeRange_hit _ 65536 4 _ (by decide) 16384 k hk

set_option maxHeartbeats 8000000 in
/-- Concrete counterexample proving `¬ summary.WritesLand (memSpec (𝕜 := ℝ))` due to upstream
32-bit signed `int` overflow in `dsoftmax_sum` indexing (`flash_bwd_preprocess_kernel.h:87`, Issue #3162):
`L3162`, `M3162`, `sz3162`, `s3162`, `i3162` satisfy `LaunchFits`, `MemIntFits`, `Specialized`,
`HostBuffersApart`, and `LoweredSpec.pre`, violating ONLY `NoDpsumInt32Overflow` (`H * (total_q + 128 * B) = 2^32`),
causing CTA `(0, 0, 1)` thread `0` to write 8 GiB below `params.dsoftmax_sum`. -/
theorem not_writes_land_issue3162 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3162 ∧
    MemIntFits M3162 ∧
    (memSpec (𝕜 := ℝ)).Specialized L3162 ∧
    HostBuffersApart L3162 sz3162 ∧
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3162) params binding L3162).pre s3162 i3162 M3162 ∧
    ¬ summary.WritesLand (memSpec (𝕜 := ℝ)) := by
  obtain ⟨r96, r112, r128, r136, r144, r176, r180, r192, r196, r204,
    r212, r224, r372, r464, r472, r504, r528, r536, r544, r624⟩ := param3162_rd
  have i96  := intAt?_of_rd_int r96;  have i112 := intAt?_of_rd_int r112
  have i128 := intAt?_of_rd_int r128; have i136 := intAt?_of_rd_int r136
  have i144 := intAt?_of_rd_int r144; have i176 := intAt?_of_rd_int r176
  have i180 := intAt?_of_rd_int r180; have i192 := intAt?_of_rd_int r192
  have i196 := intAt?_of_rd_int r196; have i204 := intAt?_of_rd_int r204
  have i212 := intAt?_of_rd_int r212; have i224 := intAt?_of_rd_int r224
  have i464 := intAt?_of_rd_int r464; have i472 := intAt?_of_rd_int r472
  have i504 := intAt?_of_rd_int r504; have i528 := intAt?_of_rd_int r528
  have i536 := intAt?_of_rd_int r536; have i544 := intAt?_of_rd_int r544
  have i624 := intAt?_of_rd_int r624
  have l372 := load_of_rd_some r372
  have mk_pfit : ∀ {off : Nat} {w : Width} {z : ℤ},
      MemRead.intAt? paramMem3162 off w = some z → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L3162 off w ∧ 0 ≤ paramInt L3162 off w ∧ paramInt L3162 off w < 2 ^ w.bits := by
    intro off w z hz h0 hlt
    exact ⟨by simp [ParamFits, L3162, hz], by simp [paramInt, L3162, Mem.intAt?, hz, h0], by simp [paramInt, L3162, Mem.intAt?, hz, hlt]⟩
  have hL_fits : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3162 := by
    refine ⟨rfl, by rw [summary_ntid]; rfl, by decide, by decide, by decide, ?_⟩
    intro p hp
    rw [summary_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (mk_pfit i224.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i180.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i192.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i472.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i536.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i528.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i544.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i112.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i136.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i128.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i144.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i624.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i464.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i96.2  (by decide) (by decide))
    · exact Or.inl (mk_pfit i196.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i176.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i212.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i504.2 (by decide) (by decide))
    · exact Or.inl (mk_pfit i204.2 (by decide) (by decide))
  have hSpec : (memSpec (𝕜 := ℝ)).Specialized L3162 := fun _ hd => nomatch hd
  have hHostApart : HostBuffersApart L3162 sz3162 := by
    simp only [HostBuffersApart, allocDpsum, allocDqa, paramInt, L3162, Mem.intAt?, sz3162,
      i224.2, i624.2, i504.2, i212.2, Option.getD_some, signedBits, Width.bits]
    decide
  obtain ⟨ml4096, mi4096, ml4100, mi4100, ml_o, ml_do, ml_dqa⟩ := M3162_loads
  have hPre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3162) params binding L3162).pre s3162 i3162 M3162 := by
    dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec, sz3162, s3162, i3162,
      Spec.TensorLayout.withAllocation, Spec.Lowering.lower]
    refine ⟨⟨fun _ _ _ _ => by norm_num [Spec.Numerics.sigmaRange],
            fun _ _ _ _ => by norm_num [Spec.Numerics.sigmaRange]⟩, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb_lt⟩, ⟨i_v, hi_lt⟩, h, d, ⟨⟩⟩
      obtain rfl : b_v = 0 := by omega
      obtain rfl : i_v = 0 := by omega
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hk : ((h : ℕ) * 128 + (d : ℕ)) < 256 := by have := h.isLt; have := d.isLt; omega
      have hpos_a : ¬ (8192 + ((h : ℤ) * 128 + (d : ℤ)) * 2 < 0) := by omega
      have haddr_eq : (8192 + ((h : ℤ) * 128 + (d : ℤ)) * 2).toNat = 8192 + ((h : ℕ) * 128 + (d : ℕ)) * 2 := by omega
      have deref_bf16 : ∀ {e : Layout.Expr} {p : ℤ},
          eval binding params L3162 M3162 e = some (.pointer p (.float .bf16)) →
          p = 8192 + ((h : ℤ) * 128 + (d : ℤ)) * 2 →
          SrcValue.Same (M3162[eval binding params L3162 M3162 e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
        intro e p hev hp; subst hp
        change SrcValue.Same (deref M3162 (eval binding params L3162 M3162 e)) _
        rw [hev]
        simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
          Numerics.FloatFormat.bf16, SrcType.decode, hpos_a, haddr_eq, ml_o _ hk, SrcValue.Same]
      refine deref_bf16 (by
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162,
          signedBits, zero_mul, mul_zero, i112.2, i224.2, i136.2, i144.2, mi4096]) (by ring)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb_lt⟩, ⟨i_v, hi_lt⟩, h, d, ⟨⟩⟩
      obtain rfl : b_v = 0 := by omega
      obtain rfl : i_v = 0 := by omega
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hk : ((h : ℕ) * 128 + (d : ℕ)) < 256 := by have := h.isLt; have := d.isLt; omega
      have hpos_a : ¬ (16384 + ((h : ℤ) * 128 + (d : ℤ)) * 2 < 0) := by omega
      have haddr_eq : (16384 + ((h : ℤ) * 128 + (d : ℤ)) * 2).toNat = 16384 + ((h : ℕ) * 128 + (d : ℕ)) * 2 := by omega
      have deref_bf16 : ∀ {e : Layout.Expr} {p : ℤ},
          eval binding params L3162 M3162 e = some (.pointer p (.float .bf16)) →
          p = 16384 + ((h : ℤ) * 128 + (d : ℤ)) * 2 →
          SrcValue.Same (M3162[eval binding params L3162 M3162 e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
        intro e p hev hp; subst hp
        change SrcValue.Same (deref M3162 (eval binding params L3162 M3162 e)) _
        rw [hev]
        simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
          Numerics.FloatFormat.bf16, SrcType.decode, hpos_a, haddr_eq, ml_do _ hk, SrcValue.Same]
      refine deref_bf16 (by
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162,
          signedBits, zero_mul, mul_zero, i472.2, i224.2, i536.2, i544.2, mi4096]) (by ring)
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb_lt⟩, ⟨⟩⟩
      obtain rfl : b_v = 0 := by omega
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i224.2, mi4096, mi4100] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i176.2] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i96.2] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i192.2] <;> decide
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb_lt⟩, ⟨⟩⟩
      obtain rfl : b_v = 0 := by omega
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i224.2, i212.2, i180.2, mi4096, mi4100] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i204.2, i192.2] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i196.2, i180.2] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i464.2, i224.2] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i224.2, i176.2, i212.2, mi4100] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i224.2, i176.2] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i112.2, i472.2, i504.2] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.Layout.ElemType.srcType, Spec.Layout.ElemType.f32, L3162, signedBits, i504.2, i224.2, i212.2, i176.2, i96.2, i204.2] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits,
        i128.2, i136.2, i144.2, i528.2, i536.2, i544.2] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits,
        i128.2, i136.2, i144.2, i528.2, i536.2, i544.2] <;> decide
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      intro _
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, l372]
      exact Or.inl rfl
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i180.2, i176.2, i96.2] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, i192.2] <;> decide
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162] <;> decide
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb_lt⟩, ⟨i_v, hi_lt⟩, h, d, ⟨⟩⟩
      obtain rfl : b_v = 0 := by omega
      obtain rfl : i_v = 0 := by omega
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
      have hdr_b : 0 ≤ dqAccumRowZ 0 (d : ℤ) ∧ dqAccumRowZ 0 (d : ℤ) < 64 := by
        have hc : ((List.range 128).all fun u => (0 ≤ dqAccumRowZ 0 u) && (dqAccumRowZ 0 u < 64)) = true := rfl
        have hm := List.all_eq_true.mp hc (d : ℕ) (List.mem_range.mpr d.isLt)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm
      have hdc_b : 0 ≤ dqAccumColZ 0 (d : ℤ) ∧ dqAccumColZ 0 (d : ℤ) < 128 := by
        have hc : ((List.range 128).all fun u => (0 ≤ dqAccumColZ 0 u) && (dqAccumColZ 0 u < 128)) = true := rfl
        have hm := List.all_eq_true.mp hc (d : ℕ) (List.mem_range.mpr d.isLt)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm
      let kZ := dqAccumRowZ 0 (d : ℤ) * (2 * 128) + (h : ℤ) * 128 + dqAccumColZ 0 (d : ℤ)
      have hk0 : 0 ≤ kZ := by have := h.isLt; dsimp only [kZ]; omega
      have hk_lt : kZ.toNat < 16384 := by have := h.isLt; dsimp only [kZ]; omega
      have hpos_a : ¬ (65536 + kZ * 4 < 0) := by omega
      have haddr_eq : (65536 + kZ * 4).toNat = 65536 + kZ.toNat * 4 := by omega
      have deref_fp32 : ∀ {e : Layout.Expr} {p : ℤ},
          eval binding params L3162 M3162 e = some (.pointer p (.float .fp32)) →
          p = 65536 + kZ * 4 →
          SrcValue.Same (M3162[eval binding params L3162 M3162 e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
        intro e p hev hp; subst hp
        change SrcValue.Same (deref M3162 (eval binding params L3162 M3162 e)) _
        rw [hev]
        simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
          Numerics.FloatFormat.fp32, SrcType.decode, hpos_a, haddr_eq, ml_dqa _ hk_lt, SrcValue.Same]
      refine deref_fp32 (by
        dsimp only [dqAccumRow, dqAccumCol]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162,
          signedBits, zero_mul, mul_zero, i504.2, i224.2, i96.2, i204.2, mi4096,
          show ¬ (Int.tdiv 8 2 = 0) by decide, show ¬ ((8 : ℤ) * Int.tdiv 8 2 = 0) by decide])
        (by dsimp only [kZ, dqAccumRowZ, dqAccumColZ]; ring)
  refine ⟨hL_fits, memIntFits_M3162, hSpec, hHostApart, hPre, ?_⟩
  intro hWL
  have F := launch_pre_facts hL_fits memIntFits_M3162 hPre (lq_pos_of_nctaid_pos hL_fits hPre (by decide))
  obtain ⟨w0, hw0_mem, hw0_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
    ⟨_, List.mem_of_getElem? (i := 0) (by rw [summary_eq]; rfl), rfl⟩
  subst hw0_eq
  have hcuts : summary.CutValSatisfies L3162 M3162 zeroCutVal :=
    summary.cutValSatisfies_of_nil (by rw [summary_eq])
  let cid : Dim3 := ⟨0, 0, 1⟩
  have hgrid : InGrid L3162 summary.ntid cid 0 := by
    rw [summary_ntid]; exact ⟨by decide, by decide, by decide, by decide⟩
  let env := cutIterEnv zeroCutVal L3162 cid 0 none 0
  have he : EnvAgrees L3162 cid 0 env := envAgrees_cutIterEnv zeroCutVal L3162 cid 0 none 0
  have hgd : HoldsIn env M3162 t8 :=
    (holdsIn_t8 F he (by decide) (by decide) (by decide)).mpr ⟨by decide, by decide⟩
  obtain ⟨_, hland⟩ := hWL L3162 M3162 sz3162 s3162 i3162 zeroCutVal hL_fits memIntFits_M3162 hSpec hPre hcuts _ hw0_mem cid 0 hgrid
  obtain ⟨layout, hlay⟩ : ∃ l, ((memSpec (𝕜 := ℝ)).spec sz3162).Layout = some l := ⟨_, rfl⟩
  obtain ⟨view, hv0, f_layout, hfl, idx, hidx, start, hstart, _, _, hrun⟩ := hland 0 rfl hgd layout hlay
  obtain ⟨hb0_ev, _, hcz_ev, hi0_ev, _⟩ := eval_dpsum_elem_indices F he (by decide) (by decide) (by decide) (by decide)
  have hidx_val := indicesAt_3_eq (v := 0) hb0_ev hcz_ev hi0_ev
  simp only [cid] at hidx_val
  rw [hidx_val] at hidx; injection hidx with hidx_eq; subst hidx_eq
  have hdp_overflow : evalInt env M3162 t15 = some 17583596109824 := by
    unfold t15
    have hp624 := evalInt_env_param he M3162 F.hload_624
    have hp464 := evalInt_env_param he M3162 F.hload_464
    have hp176 := evalInt_env_param he M3162 F.hload_176
    have hp212 := evalInt_env_param he M3162 F.hload_212
    have hcy_v : evalInt env M3162 (.var (.sreg .ctaidY)) = some 0 := rfl
    have hcz_v : evalInt env M3162 (.var (.sreg .ctaidZ)) = some 1 := rfl
    have ht10 : evalInt env M3162 t10 = some 0 := eval_t10 M3162 he (by decide)
    have ht6 : evalInt env M3162 t6 = some 0 := eval_t6 F he (by decide)
    have hp624_v : paramInt L3162 624 .w64 = 17592186044416 := by simp [paramInt, L3162, Mem.intAt?, i624.2]
    have hp464_v : paramInt L3162 464 .w8 = 1 := by simp [paramInt, L3162, Mem.intAt?, i464.2]
    have hp176_v : paramInt L3162 176 .w32 = 1 := by simp [paramInt, L3162, Mem.intAt?, i176.2]
    have hp212_v : paramInt L3162 212 .w32 = 2147483520 := by simp [paramInt, L3162, Mem.intAt?, i212.2]
    have hp224_nz : paramInt L3162 224 .w64 ≠ 0 := by simp [paramInt, L3162, Mem.intAt?, i224.2]
    rw [hp624_v] at hp624; rw [hp464_v] at hp464; rw [hp176_v] at hp176; rw [hp212_v] at hp212
    have hc464 := evalInt_cvt_u8_u16 hp464 (by decide) (by decide)
    have hsp464 : evalInt env M3162 (.app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) (.const 0)) = some 0 := by
      rw [evalInt_setp_s16 hc464 (evalInt_const env M3162 0)]; decide
    obtain ⟨cu_b, _, hint0, _, _, _, _, _, _, _, _, heq_ff, _, _, ht4⟩ := (eval_t4_flags F he (by decide : cid.y < sz3162.B)).2 hp224_nz
    have h4096_eq : (paramInt L3162 224 .w64 + (cid.y : ℤ) * 4).toNat = 4096 := by
      simp [paramInt, L3162, Mem.intAt?, i224.2, cid]
    rw [h4096_eq, mi4096] at hint0; injection hint0 with hcb0; subst hcb0
    have hb_shl := evalInt_shl32_lit (bas := .b) 7 7 (by decide) (by decide) hp176
    simp only [Int.reducePow, Nat.reducePow] at hb_shl
    have hcy_shl : evalInt env M3162 t14 = some 0 := by
      unfold t14; rw [evalInt_shl32_lit (bas := .b) 7 7 (by decide) (by decide) hcy_v]; decide
    have hstride32 := evalInt_add32_exact (bas := .s) hb_shl hp212 (by decide) (by decide)
    have hsel_cu : evalInt env M3162 (.app3 .selp t13 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 196 .w32)) (.var (.sreg .ctaidY))) t4) = some 0 := by
      rw [evalInt, evalVal_selp_false (evalVal_of_evalInt heq_ff), ← evalInt, ht4]
    have hcu_pad := evalInt_add32_exact (bas := .s) hsel_cu hcy_shl (by decide) (by decide)
    have hmad := evalInt_madLo32_exact (bas := .s) hstride32 hcz_v hcu_pad (by decide) (by decide)
    have hsel : evalInt env M3162 (.app3 .selp (.app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) (.const 0))
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app3 (.madLo ⟨.s, .w32⟩) t12 (.var (.sreg .ctaidY)) (.var (.sreg .ctaidZ))) (.var (.param 196 .w32)))
        (.app3 (.madLo ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.param 176 .w32)) (.const 7)) (.var (.param 212 .w32))) (.var (.sreg .ctaidZ))
          (.app2 (.ibin .add ⟨.s, .w32⟩) (.app3 .selp t13 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 196 .w32)) (.var (.sreg .ctaidY))) t4)
            t14))) = some 2147483648 := by
      rw [evalInt, evalVal_selp_false (evalVal_of_evalInt hsp464), ← evalInt, hmad]; decide
    have hs32 := evalInt_add32_exact (bas := .s) hsel ht6 (by decide) (by decide)
    have hcvt_of : ∀ {a : SymTerm}, evalInt env M3162 a = some 2147483648 →
        evalInt env M3162 (.app1 (.cvt true .w32 true .w64 .w64) a) = some 18446744071562067968 := by
      intro a ha
      rw [evalInt, SymTerm.evalVal]
      simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some, fn1_evalVal_cvt]
      decide
    have hcvt := hcvt_of hs32
    have ha64 := evalInt_add64 (bas := .s) ht10 hcvt
    have hsh := evalInt_shl64_lit (bas := .b) 2 2 (by decide) (by decide) ha64
    rw [evalInt_add64 (bas := .s) hp624 hsh]
    decide
  have hstart_eq : start = 17583596109824 := by
    change evalInt env M3162 t15 = some start at hstart
    rw [hdp_overflow] at hstart
    injection hstart with hs; exact hs.symm
  obtain ⟨view0, hv0', f0, hfl0, hinSh, _, hdp_nz⟩ := eval_dpsum_view F hlay
  change layout.outputs[0]? = some view at hv0
  rw [hv0'] at hv0; injection hv0 with hv_eq; subst hv_eq
  rw [hfl0] at hfl; injection hfl with hfl_eq; subst hfl_eq
  have hin010 : view0.shape.InShape (bumpLast [0, 1, 0] 0) := by
    simp only [bumpLast, Nat.cast_zero, add_zero]
    exact (hinSh 0 1 0).mpr ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  rcases hrun with hrun | ⟨-, hpad⟩
  · obtain ⟨e010, he010⟩ := hin010.exists_toInts
    obtain ⟨p, target, w_t, hev, _, _, hs_p, _⟩ := (hrun 0 (by decide)).2 e010 he010
    have hp224_nz : paramInt L3162 224 .w64 ≠ 0 := by simp [paramInt, L3162, Mem.intAt?, i224.2]
    have h4096_0 : (paramInt L3162 224 .w64 + (0 : ℤ) * 4).toNat = 4096 := by simp [paramInt, L3162, Mem.intAt?, i224.2]
    have hp624_val : paramInt L3162 624 .w64 = 17592186044416 := by simp [paramInt, L3162, Mem.intAt?, i624.2]
    have hev0 := (hdp_nz 2147483520 hp224_nz i212.2).2.2 e010 0 1 0 0 (by simpa [bumpLast] using he010) (by decide) (by decide) (by rw [h4096_0]; exact mi4096)
    simp only [hp624_val, signedBits, Width.bits, sz3162] at hev0
    dsimp only [MemSpec.of, memSpec] at hev
    have hptr := Option.some.inj (hev.symm.trans hev0)
    injection hptr with hp_eq _
    subst hp_eq
    simp only [Nat.cast_zero, zero_mul, sub_zero, hstart_eq] at hs_p
    omega
  · exact (hpad 0 (by decide)).1 hin010

end Issue3162Counterexample

/-! ## 11. Axiom Audit -/

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms read_events_land
#print axioms writes_land_under_safe3162
#print axioms one_writer_under_safe3162
#print axioms output_places_under_safe3162
#print axioms elements_written
#print axioms elements_written_under_safe3162
#print axioms all_structural_under_safe3162
#print axioms dq_accum_elements_written
#print axioms not_writes_land_issue3162

end FA_2.flash_bwd_dot_do_o_kernel.sm100_eb7de73db1.Structural
