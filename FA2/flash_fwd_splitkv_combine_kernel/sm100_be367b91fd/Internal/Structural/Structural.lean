import FA2.flash_fwd_splitkv_combine_kernel.sm100_be367b91fd.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for `flash_fwd_splitkv_combine_kernel`
(`sm100_be367b91fd`, `Log_max_splits = 7`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open _ZN5flash32flash_fwd_splitkv_combine_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELi4ELi7ELb1EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_splitkv_combine_kernel_spec flash_fwd_splitkv_combine_kernel_In)

namespace FA_2.flash_fwd_splitkv_combine_kernel.sm100_be367b91fd.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 927)) (SymTerm.const 0))
private def t1 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))) (SymTerm.const 0)
private def t2 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 2))
private def t3 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t2)
private def t4 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t3) (t4)
private def t6 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 465 (Width.w8))) (SymTerm.const 0)
private def t7 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 464 (Width.w8))) (SymTerm.const 0)
private def t8 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (t7)
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4)
private def t10 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t4)
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t9) (t10)
private def t12 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 180 (Width.w32)))
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t11) (t12)
private def t14 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 96 (Width.w32)))
private def t15 : SymTerm := SymTerm.app1 (Fn1.pnot) (t6)
private def t16 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t7)
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t2) (t10)
private def t18 : SymTerm := SymTerm.app1 (Fn1.pnot) (t7)
private def t19 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (t18)
private def t20 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 176 (Width.w32)))
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t11) (t12)
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 4)
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t22) (SymTerm.const 16)
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.const 16)
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t22) (SymTerm.const 16)
private def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 2)) (SymTerm.const 3)) (SymTerm.const 5))) (SymTerm.const 0)
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.const 16)
private def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.const 2)) (SymTerm.const 3)) (SymTerm.const 5))) (SymTerm.const 0)
private def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 4)) (SymTerm.const 1)) (SymTerm.const 32)
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.const 4)) (SymTerm.const 1)) (SymTerm.const 32)
private def t32 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t18)
private def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.param 180 (Width.w32)))
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t33) (SymTerm.var (Var.param 176 (Width.w32)))
private def t35 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t34)
private def t36 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t35)
private def t37 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t5) (t36))
private def t38 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 96 (Width.w32)))
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (t38) (SymTerm.const 1)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t34) (SymTerm.var (Var.param 180 (Width.w32)))
private def t41 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t40)
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t39) (t41)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t39) (SymTerm.const 1)) (SymTerm.const 3)) (t39) (SymTerm.const 0))
private def t43 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t42) (SymTerm.const 18446744069414584320)) (SymTerm.const 0)
private def t44 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t5)
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t44) (t42)
private def t46 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t42)
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t5) (t46)
private def t48 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t45) (t42))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t47) (t46)))))
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t48) (t40)
private def t50 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t39)
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t49) (t50)
private def t52 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 465 (Width.w8)))) (SymTerm.const 0)
private def t53 : SymTerm := SymTerm.app3 (Fn3.selp) (t52) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 1)
private def t54 : SymTerm := SymTerm.app3 (Fn3.selp) (t52) (SymTerm.const 1) (SymTerm.var (Var.param 176 (Width.w32)))
private def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.var (Var.param 180 (Width.w32)))
private def t56 : SymTerm := SymTerm.app3 (Fn3.selp) (t43) (t45) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t47))
private def t57 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (t35) (t41)) (SymTerm.const 18446744069414584320)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t35) (t41)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t36) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t41))))
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (t57) (t38)
private def t59 : SymTerm := SymTerm.app1 (Fn1.iun (IUn.abs) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32)))
private def t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t59) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.const 4294967295)
private def t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (t58) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t60) (t59)))
private def t62 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t58)
private def t63 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t61)
private def t64 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (t58) (t61)) (SymTerm.const 18446744069414584320)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t58) (t61)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t62) (t63)))
private def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.const 4294967295)
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t60) (SymTerm.var (Var.param 180 (Width.w32)))
private def t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 31)) (SymTerm.const 1)
private def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t66) (t67)
private def t69 : SymTerm := SymTerm.app1 (Fn1.iun (IUn.abs) { basic := Basic.s, width := Width.w32 }) (t68)
private def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t65) (t69)
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (t64) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t70) (t69)))
private def t72 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t71)
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t71) (t61)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (t64) (t71)) (SymTerm.const 18446744069414584320)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t64) (t71)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t64)) (t72))))
private def t74 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (t56) (t73)) (SymTerm.const 18446744069414584320)) (SymTerm.const 0)
private def t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t56) (t73)
private def t76 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t56)
private def t77 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t73)
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t76) (t77)
private def t79 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app3 (Fn3.selp) (t74) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t56) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t75) (t73))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t76) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t78) (t77)))))
private def t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t79) (t63)
private def t81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t80) (t72)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t70) (SymTerm.var (Var.param 96 (Width.w32)))
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t68) (SymTerm.const 31)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t66) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.const 0))
private def t84 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app3 (Fn3.selp) (t74) (t75) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t78)))
private def t85 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (t57) (t58)) (SymTerm.const 18446744069414584320)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t57) (t58)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t57)) (t62)))
private def t86 : SymTerm := SymTerm.app1 (Fn1.iun (IUn.abs) { basic := Basic.s, width := Width.w32 }) (t33)
private def t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t86) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.const 4294967295)
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (t85) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t87) (t86)))
private def t89 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t88)
private def t90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t84) (t89)
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t87) (SymTerm.var (Var.param 180 (Width.w32)))
private def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t33) (SymTerm.const 31)) (SymTerm.const 1)
private def t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t91) (t92)
private def t94 : SymTerm := SymTerm.app1 (Fn1.iun (IUn.abs) { basic := Basic.s, width := Width.w32 }) (t93)
private def t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t65) (t94)
private def t96 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (t85) (t88)) (SymTerm.const 18446744069414584320)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t85) (t88)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t85)) (t89)))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t95) (t94))))
private def t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t90) (t96)
private def t98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t95) (SymTerm.var (Var.param 96 (Width.w32)))
private def t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t93) (SymTerm.const 31)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t91) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.const 0))
private def t100 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (t84) (t89))
private def t101 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t44) (t42)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t5) (t46))))
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t101) (t40)
private def t103 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app3 (Fn3.selp) (t74) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t56) (t73)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t76) (t77))))
private def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t103) (t63)
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t99)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t97))) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t98))) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t102) (t50)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t83)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t104) (t72)))) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t82)))
private def t106 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t92)
private def t107 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t91)
private def t108 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (t90) (t96))
private def t109 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (t102) (t50))
private def t110 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t67)
private def t111 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t66)
private def t112 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (t104) (t72))
private def t113 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (t103) (t63))
private def t114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t105) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t20) (t106)) (t107)) (t108))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t20) (t109))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t20) (t110)) (t111)) (t112))) (t113)
private def t115 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t100) (t14)
private def t116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t105) (t115)) (t113)
private def t117 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 176 (Width.w32)))
private def t118 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t106) (t107)) (t108)
private def t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t110) (t111)) (t112)
private def t120 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (t101) (t40))
private def t121 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 180 (Width.w32)))
private def t122 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t115) (t118)) (t109)) (t113)) (t119)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t120) (t121))
private def t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t120) (t121)
private def t124 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t5) (t33)
private def t125 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)) (SymTerm.const 124))
private def t126 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t124) (t33)
private def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t5) (t126)) (SymTerm.var (Var.param 180 (Width.w32)))
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t124))) (t125)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t127)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (t127) (t126)))))
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t128) (t128))
private def t130 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t124)
private def t131 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (t5) (t33)) (SymTerm.var (Var.param 180 (Width.w32))))
private def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t130) (t12)) (t14)) (SymTerm.const (-1))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t12) (t131)) (SymTerm.const (-1)))) (t2)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t4))
private def t133 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.var (Var.outIndex 0))) (SymTerm.var (Var.param 96 (Width.w32)))) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.var (Var.outIndex 2))) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 2))
private def t134 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t133) (SymTerm.const 8)
private def t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.const (-2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2))
private def t136 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t133) (SymTerm.const 8)
private def t137 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t136) (SymTerm.const 1)) (SymTerm.const 3)) (SymTerm.const 5)
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t135) (SymTerm.const 3)) (SymTerm.const 31)) (SymTerm.const 0))) (t137)) (SymTerm.const 0)
private def t139 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t136) (SymTerm.const 2)) (SymTerm.const 0)
private def t140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t135) (SymTerm.const 4)
private def t141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t140) (SymTerm.const 3)) (SymTerm.const 31)) (SymTerm.const 0))) (t137)) (SymTerm.const 0)
private def t142 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)
private def t143 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3))
private def t144 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t35) (t2)) (t143)
private def t145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t2) (t143)
private def t146 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t142)
private def t147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t9) (t143)
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t147) (t12)
private def t149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t148) (t14)
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t148) (t14)
private def t151 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t147) (t12)
private def t152 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t142) (SymTerm.const 32)
private def t153 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t152)
private def t154 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t142) (SymTerm.const 64)
private def t155 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t154)
private def t156 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t142) (SymTerm.const 96)
private def t157 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t156)
private def t158 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 1))
private def t159 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 4)
private def t160 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t158) (SymTerm.app1 (Fn1.pnot) (t159))
private def t161 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t36) (t3)))
private def t162 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t160) (t161)
private def t163 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t164 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 992)
private def t165 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 204 (Width.w32))) (t3))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t163) (t164)) (SymTerm.const 2)))) (SymTerm.const 2))
private def t166 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t36) (SymTerm.var (Var.param 204 (Width.w32))))
private def t167 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t166) (SymTerm.const 4)
private def t168 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t165) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t167))
private def t169 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 2147483644))
private def t170 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t169) (SymTerm.const 4)
private def t171 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t170) (SymTerm.const 4)
private def t172 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t171) (SymTerm.const 1)
private def t173 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t169)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t170) (SymTerm.const 4)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t171))) (SymTerm.const 4294967295))
private def t174 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)
private def t175 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 512)
private def t176 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t163)) (SymTerm.const 4)
private def t177 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t164)) (SymTerm.const 4)
private def t178 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t175) (t176)) (t177)
private def t179 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t178) (SymTerm.const 128)
private def t180 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t178) (SymTerm.const 128)
private def t181 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t175)) (t176)) (t177)
private def t182 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t181) (SymTerm.const 128)
private def t183 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t181) (SymTerm.const 128)
private def t184 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t175)) (t176)) (t177)
private def t185 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t184) (SymTerm.const 128)
private def t186 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t184) (SymTerm.const 128)
private def t187 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t175)) (t176)) (t177)
private def t188 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t187) (SymTerm.const 128)
private def t189 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t187) (SymTerm.const 128)
private def t190 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t166) (SymTerm.const 2)
private def t191 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t168) (t190)
private def t192 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t174)
private def t193 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t168) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t166) (SymTerm.const 3))
private def t194 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t174)
private def t195 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t168) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t166) (SymTerm.const 12))
private def t196 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t174)
private def t197 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 3)
private def t198 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t158) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t197) (SymTerm.const 0)))
private def t199 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t198) (t161)
private def t200 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t159) (t165) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t165) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t172) (t167)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t190))
private def t201 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) true (Width.w64) (Width.w64)) (t197)
private def t202 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t201) (SymTerm.const 1)
private def t203 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t202) (SymTerm.const 1)
private def t204 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t201)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t202) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t202))) (SymTerm.const 4294967295))
private def t205 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t159) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t171) (t12)) (t20)) (t14)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t12) (t20)) (t14)))) (SymTerm.const 512)
private def t206 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t178) (t205)
private def t207 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t181) (t205)
private def t208 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t184) (t205)
private def t209 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t187) (t205)

private theorem summary_eq : summary =
  { ntid := 128
    params := [(444, Width.w32), (96, Width.w32), (180, Width.w32), (176, Width.w32), (168, Width.w64), (120, Width.w64), (204, Width.w32), (464, Width.w8), (160, Width.w64), (465, Width.w8), (112, Width.w64), (128, Width.w64), (144, Width.w64), (136, Width.w64)]
    writes := [
  { site := 406
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t0) (t1)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t5) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.app3 (Fn3.selp) (t8) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t13) (t14)) (SymTerm.app3 (Fn3.selp) (t16) (t17) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t13) (t20)) (t17))), SymTerm.app3 (Fn3.selp) (t8) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t13) (t14)) (SymTerm.app3 (Fn3.selp) (t16) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t13) (t20)) (SymTerm.const 0))), SymTerm.app3 (Fn3.selp) (t8) (t21) (SymTerm.app3 (Fn3.selp) (t16) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (t19) (t21) (SymTerm.const 0)))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app3 (Fn3.selp) (t8) (t23) (SymTerm.app3 (Fn3.selp) (t16) (t25) (SymTerm.app3 (Fn3.selp) (t19) (t23) (t25))))]
    writerThread := SymTerm.app3 (Fn3.selp) (t8) (t27) (SymTerm.app3 (Fn3.selp) (t16) (t29) (SymTerm.app3 (Fn3.selp) (t19) (t30) (t31)))
    writerInst := []
    writerDomain := [SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t8) (t19)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.const 0)) (SymTerm.const 1), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)) (SymTerm.const 0), SymTerm.app3 (Fn3.selp) (t8) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.const 128)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t8) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 4)) (SymTerm.const 0)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t16) (t32)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t22) (SymTerm.const 0)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t29) (SymTerm.const 128)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t16) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.const 4)) (SymTerm.const 0)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.const 128)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t30) (SymTerm.const 5))) (SymTerm.const 4))) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t32) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.const 128)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t32) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t31) (SymTerm.const 5))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 398
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t0) (SymTerm.app1 (Fn1.pnot) (t1))) (t37)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t51) (t53)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t48) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t49) (t40)))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t54)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t49) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t51) (t50))) (t55))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t79) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t80) (t63))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t54) (SymTerm.var (Var.param 180 (Width.w32)))))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t81) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t82) (t53)) (t83)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t80) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t81) (t72))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t68) (t55)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t84) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t90) (t89))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t54) (t33)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t97) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t98) (t53)) (t99)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t90) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t97) (t96))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t93) (t55)))) (SymTerm.const 2))
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.app3 (Fn3.selp) (t8) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t114) (t38))) (SymTerm.app3 (Fn3.selp) (t16) (t105) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t116) (t117)) (t105))), SymTerm.app3 (Fn3.selp) (t8) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t114) (t38)) (SymTerm.app3 (Fn3.selp) (t16) (t122) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t118) (t109)) (t119)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t116) (t117))) (t122))), SymTerm.app3 (Fn3.selp) (t8) (t120) (SymTerm.app3 (Fn3.selp) (t16) (t123) (SymTerm.app3 (Fn3.selp) (t19) (t120) (t123)))] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 581
    guard := t37
    addr := t129
    bytes := 4
    span := 2
    elem := { view := 0, indices := [t130, t132, t131, t125] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t134)]
    writerThread := t138
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t138) (SymTerm.const 128), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t135) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t138) (SymTerm.const 2)) (SymTerm.const 124))) (SymTerm.const 2)), t139] },
  { site := 581
    guard := t37
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t129) (SymTerm.const 4)
    bytes := 4
    span := 2
    elem := { view := 0, indices := [t130, t132, t131, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t125)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t134)]
    writerThread := t141
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t141) (SymTerm.const 128), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t140) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t141) (SymTerm.const 2)) (SymTerm.const 124))) (SymTerm.const 2)), t139] }
  ]
    reads := [
  { site := 137
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t142) (SymTerm.var (Var.param 444 (Width.w32)))) (t144))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t145) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t146) (t35))) (SymTerm.const 2))
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [t146, t149, t150, t151] }) 1
    cells := [] },
  { site := 158
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t152) (SymTerm.var (Var.param 444 (Width.w32)))) (t144))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t145) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t153) (t35))) (SymTerm.const 2))
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [t153, t149, t150, t151] }) 1
    cells := [] },
  { site := 177
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t154) (SymTerm.var (Var.param 444 (Width.w32)))) (t144))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t145) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t155) (t35))) (SymTerm.const 2))
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [t155, t149, t150, t151] }) 1
    cells := [] },
  { site := 196
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t156) (SymTerm.var (Var.param 444 (Width.w32)))) (t144))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t145) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t157) (t35))) (SymTerm.const 2))
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [t157, t149, t150, t151] }) 1
    cells := [] },
  { site := 493
    guard := t162
    addr := t168
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t174, SymTerm.const 0, SymTerm.const 0, t179, t180] }) 1
    cells := [] },
  { site := 493
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t168) (SymTerm.const 4)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t174, SymTerm.const 0, SymTerm.const 0, t182, t183] }) 1
    cells := [] },
  { site := 493
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t168) (SymTerm.const 8)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t174, SymTerm.const 0, SymTerm.const 0, t185, t186] }) 1
    cells := [] },
  { site := 493
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t168) (SymTerm.const 12)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t174, SymTerm.const 0, SymTerm.const 0, t188, t189] }) 1
    cells := [] },
  { site := 501
    guard := t162
    addr := t191
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t192, SymTerm.const 0, SymTerm.const 0, t179, t180] }) 1
    cells := [] },
  { site := 501
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t191) (SymTerm.const 4)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t192, SymTerm.const 0, SymTerm.const 0, t182, t183] }) 1
    cells := [] },
  { site := 501
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t191) (SymTerm.const 8)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t192, SymTerm.const 0, SymTerm.const 0, t185, t186] }) 1
    cells := [] },
  { site := 501
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t191) (SymTerm.const 12)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t192, SymTerm.const 0, SymTerm.const 0, t188, t189] }) 1
    cells := [] },
  { site := 509
    guard := t162
    addr := t193
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t194, SymTerm.const 0, SymTerm.const 0, t179, t180] }) 1
    cells := [] },
  { site := 509
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t193) (SymTerm.const 4)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t194, SymTerm.const 0, SymTerm.const 0, t182, t183] }) 1
    cells := [] },
  { site := 509
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t193) (SymTerm.const 8)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t194, SymTerm.const 0, SymTerm.const 0, t185, t186] }) 1
    cells := [] },
  { site := 509
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t193) (SymTerm.const 12)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t194, SymTerm.const 0, SymTerm.const 0, t188, t189] }) 1
    cells := [] },
  { site := 517
    guard := t162
    addr := t195
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t196, SymTerm.const 0, SymTerm.const 0, t179, t180] }) 1
    cells := [] },
  { site := 517
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t195) (SymTerm.const 4)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t196, SymTerm.const 0, SymTerm.const 0, t182, t183] }) 1
    cells := [] },
  { site := 517
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t195) (SymTerm.const 8)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t196, SymTerm.const 0, SymTerm.const 0, t185, t186] }) 1
    cells := [] },
  { site := 517
    guard := t162
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t195) (SymTerm.const 12)
    bytes := 4
    loop := some { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }
    lift := .elems ({ view := 0, indices := [t196, SymTerm.const 0, SymTerm.const 0, t188, t189] }) 1
    cells := [] },
  { site := 539
    guard := t199
    addr := t200
    bytes := 4
    loop := some { depth := 0, trips := t203, tripsHold := t204, site := 537, entry := t198 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), SymTerm.const 0, SymTerm.const 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t206) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t206) (SymTerm.const 128)] }) 1
    cells := [] },
  { site := 539
    guard := t199
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t200) (SymTerm.const 4)
    bytes := 4
    loop := some { depth := 0, trips := t203, tripsHold := t204, site := 537, entry := t198 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), SymTerm.const 0, SymTerm.const 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t207) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t207) (SymTerm.const 128)] }) 1
    cells := [] },
  { site := 539
    guard := t199
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t200) (SymTerm.const 8)
    bytes := 4
    loop := some { depth := 0, trips := t203, tripsHold := t204, site := 537, entry := t198 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), SymTerm.const 0, SymTerm.const 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t208) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t208) (SymTerm.const 128)] }) 1
    cells := [] },
  { site := 539
    guard := t199
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t200) (SymTerm.const 12)
    bytes := 4
    loop := some { depth := 0, trips := t203, tripsHold := t204, site := 537, entry := t198 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.iter 0), SymTerm.const 0, SymTerm.const 0, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t209) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t209) (SymTerm.const 128)] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }
 := rfl

private theorem summary_ntid : summary.ntid = 128 := by
  rw [summary_eq]

private def readOaccumMainLoop : LoopSummary :=
  { depth := 0, trips := t172, tripsHold := t173, site := 491, entry := t160 }

private def readOaccumRemLoop : LoopSummary :=
  { depth := 0, trips := t203, tripsHold := t204, site := 537, entry := t198 }

/-! ## 2. Pure Arithmetic, Bitwise, & `tid`-Only Reflection Helpers -/

private theorem evalInt_tidOnly_of_all {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (u : SymTerm) (f : Nat → ℤ)
    (honly : isTidOnlyIntTerm u = true)
    (hall : ((List.range 128).all fun x => evalTidOnly x u == some (f x)) = true)
    (htid : env .tid = some (.int t)) (ht : t < 128) :
    evalInt env M₀ u = some (f t) := by
  have hev := beq_iff_eq.mp (List.all_eq_true.mp hall t (List.mem_range.mpr ht))
  simp [evalInt, evalVal_of_isTidOnly htid honly, hev]

private theorem flat_row_decomp {g B H Lq : ℤ}
    (hg0 : 0 ≤ g) (hglt : g < B * H * Lq) (hB : 0 < B) (hH : 0 < H) (hLq : 0 < Lq) :
    (0 ≤ (g / Lq) / H ∧ (g / Lq) / H < B) ∧
    (0 ≤ (g / Lq) % H ∧ (g / Lq) % H < H) ∧
    (0 ≤ g % Lq ∧ g % Lq < Lq) ∧
    (((g / Lq) / H) * H + (g / Lq) % H) * Lq + g % Lq = g := by
  have hq0 : 0 ≤ g / Lq := Int.ediv_nonneg hg0 (le_of_lt hLq)
  have hBH_nn : 0 ≤ B * H := mul_nonneg (le_of_lt hB) (le_of_lt hH)
  have hq_lt : g / Lq < B * H := Int.ediv_lt_of_lt_mul hLq (by linarith)
  have hb0 : 0 ≤ (g / Lq) / H := Int.ediv_nonneg hq0 (le_of_lt hH)
  have hb_lt : (g / Lq) / H < B := Int.ediv_lt_of_lt_mul hH hq_lt
  have hh0 : 0 ≤ (g / Lq) % H := Int.emod_nonneg _ (ne_of_gt hH)
  have hh_lt : (g / Lq) % H < H := Int.emod_lt_of_pos _ hH
  have hi0 : 0 ≤ g % Lq := Int.emod_nonneg _ (ne_of_gt hLq)
  have hi_lt : g % Lq < Lq := Int.emod_lt_of_pos _ hLq
  have hd1 : H * ((g / Lq) / H) + (g / Lq) % H = g / Lq := Int.mul_ediv_add_emod (g / Lq) H
  have hd2 : Lq * (g / Lq) + g % Lq = g := Int.mul_ediv_add_emod g Lq
  refine ⟨⟨hb0, hb_lt⟩, ⟨hh0, hh_lt⟩, ⟨hi0, hi_lt⟩, ?_⟩
  linear_combination Lq * hd1 + hd2

private theorem o_addr_mod4 {p sb sr sh b r h d0 k : ℤ}
    (hp : p % 16 = 0) (hsb : 8 ∣ sb) (hsr : 8 ∣ sr) (hsh : 8 ∣ sh) (hd0 : 2 ∣ d0) :
    ((p + (b * sb + r * sr + h * sh + (d0 + k)) * 2) - k * 2) % 4 = 0 := by
  obtain ⟨qp, rfl⟩ : 16 ∣ p := Int.dvd_of_emod_eq_zero hp
  obtain ⟨qb, rfl⟩ := hsb
  obtain ⟨qr, rfl⟩ := hsr
  obtain ⟨qh, rfl⟩ := hsh
  obtain ⟨qd, rfl⟩ := hd0
  have heq : (16 * qp + (b * (8 * qb) + r * (8 * qr) + h * (8 * qh) + (2 * qd + k)) * 2) - k * 2 =
      4 * (4 * qp + 4 * b * qb + 4 * r * qr + 4 * h * qh + qd) := by ring
  rw [heq, Int.mul_emod_right]

private theorem signedBits_eq_of_nonneg {w : Width} {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ w.bits) (hy : 0 ≤ y) (heq : signedBits w x = y) :
    x < 2 ^ (w.bits - 1) ∧ x = y := by
  unfold signedBits at heq
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs at heq <;> omega

private theorem nat_and_3_eq_mod (x : Nat) (hx : x < 4) : x &&& 3 = x := by
  have hc : ((List.range 4).all fun u => (u &&& 3) == u) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx))

private theorem nat_and_31_of_lt32 (x : Nat) (hx : x < 32) : x &&& 31 = x := by
  have hc : ((List.range 32).all fun u => (u &&& 31) == u) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx))

private theorem nat_and_3_of_le128 (x : Nat) (hx : x ≤ 128) : x &&& 3 = x % 4 := by
  have hc : ((List.range 129).all fun u => (u &&& 3) == u % 4) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr (by omega)))

private theorem nat_and_2147483644_of_le128 (x : Nat) (hx : x ≤ 128) : x &&& 2147483644 = (x / 4) * 4 := by
  have hc : ((List.range 129).all fun u => (u &&& 2147483644) == (u / 4) * 4) = true := rfl
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr (by omega)))

/-! ## 3. Unconditional `launch_fits_of_cuda`, `view_forms`, `cuts_hold`, & `output_places` -/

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
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"params.num_splits", _, 444, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.h", _, 96, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_q", _, 180, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.b", _, 176, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.softmax_lseaccum_ptr", _, 168, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.oaccum_ptr", _, 120, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.d_rounded", _, 204, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.unpadded_lse", _, 464, .bool, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.softmax_lse_ptr", _, 160, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlenq_ngroups_swapped", _, 465, .bool, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_ptr", _, 112, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_batch_stride", _, 128, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_head_stride", _, 144, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_row_stride", _, 136, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨rfl, by
        dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Option.all,
          Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
        norm_num⟩
    · exact ⟨rfl, by
        dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Option.all,
          Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
        norm_num⟩

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl
  cases hcl

/-- Unconditional `output_places` (`OutputPlaces`): neither `output.o` nor `output.softmax_lse`
reads any global index-table cells in its address expression (`cellsRead = []`). -/
theorem output_places : summary.OutputPlaces (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ M₁ sz _ _ _ _ _ _ _ _ _ _ _ layout hlay view hview f_layout hf_layout idx
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  revert f_layout hf_layout idx
  rcases hview with _ | ⟨_, _ | ⟨_, hnil⟩⟩
  · intro f_layout hf_layout idx
    apply eval_eq_of_cellsRead binding params L M₁ M₀
    intro c hc _
    rcases idx with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
    injection hf_layout with hf_eq; subst hf_eq
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] at hc
    simp [cellsRead] at hc
  · intro f_layout hf_layout idx
    apply eval_eq_of_cellsRead binding params L M₁ M₀
    intro c hc _
    rcases idx with ⟨b_f, h_f, i_f, ⟨⟩⟩
    injection hf_layout with hf_eq; subst hf_eq
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] at hc
    simp [cellsRead] at hc
    all_goals try split at hc
    all_goals try split at hc
    all_goals try split at hc
    all_goals try split at hc
    all_goals try split at hc
    all_goals nomatch hc
  · nomatch hnil

/-! ## 4. Lowered Precondition Extraction & Safe-Domain Predicates -/

/-- Domain avoiding upstream Issue #3190 (`softmax_lse` tail OOB write when `(B * H * Lq) % 4 ≠ 0`)
and Issue #3096 (32-bit signed `shl.b32 cid.x, 2` / `b * h * seqlen_q` overflow), on standard
non-varlen split-KV launches (`unpadded_lse = 0, seqlenq_ngroups_swapped = 0`). -/
def SafeCombineWrites (L : Launch 𝕜) (sz : Sizes) : Prop :=
  paramInt L 464 .w8 = 0 ∧
  paramInt L 465 .w8 = 0 ∧
  ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) % 4 = 0 ∧
  (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) < 2 ^ 31

/-- Full structural safe domain (`SafeCombineWrites` together with `B ≤ 1 ∧ H ≤ 1`, absence of
32-bit signed `oaccum` split-stride overflow `B * H * Lq * 128 < 2 ^ 31`, and clean split-loop
partition `Nsplit < 4 ∨ Nsplit % 4 = 0` matching the 4x-unrolled `sm100` `oaccum` loop lift). -/
def SafeCombineAll (L : Launch 𝕜) (_M₀ : Mem 𝕜) (sz : Sizes) : Prop :=
  SafeCombineWrites L sz ∧ sz.B ≤ 1 ∧ sz.H ≤ 1 ∧
  (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) * 128 < 2 ^ 31 ∧
  (sz.Nsplit < 4 ∨ sz.Nsplit % 4 = 0)

private structure PreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hntid     : L.ntid = some ⟨128, 1, 1⟩
  hgx       : (L.nctaid.x : ℤ) = ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) + 3) / 4
  hgy       : L.nctaid.y = 1
  hgz       : L.nctaid.z = 1
  hcx_lim   : L.nctaid.x < 2 ^ 31
  hload_444 : MemRead.load L.param 444 .w32 = some (.int (paramInt L 444 .w32))
  hint_444  : MemRead.intAt? L.param 444 .w32 = some (paramInt L 444 .w32)
  hload_96  : MemRead.load L.param 96 .w32 = some (.int (paramInt L 96 .w32))
  hint_96   : MemRead.intAt? L.param 96 .w32 = some (paramInt L 96 .w32)
  hload_176 : MemRead.load L.param 176 .w32 = some (.int (paramInt L 176 .w32))
  hint_176  : MemRead.intAt? L.param 176 .w32 = some (paramInt L 176 .w32)
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hint_180  : MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32)
  hload_168 : MemRead.load L.param 168 .w64 = some (.int (paramInt L 168 .w64))
  hint_168  : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64)
  hload_120 : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hint_120  : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  hload_204 : MemRead.load L.param 204 .w32 = some (.int (paramInt L 204 .w32))
  hint_204  : MemRead.intAt? L.param 204 .w32 = some (paramInt L 204 .w32)
  hload_464 : MemRead.load L.param 464 .w8 = some (.int (paramInt L 464 .w8))
  hint_464  : MemRead.intAt? L.param 464 .w8 = some (paramInt L 464 .w8)
  hload_160 : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hint_160  : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  hload_465 : MemRead.load L.param 465 .w8 = some (.int (paramInt L 465 .w8))
  hint_465  : MemRead.intAt? L.param 465 .w8 = some (paramInt L 465 .w8)
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hint_136  : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  hNsplit   : 1 < sz.Nsplit ∧ sz.Nsplit ≤ 128
  h_nsplits : paramInt L 444 .w32 = (sz.Nsplit : ℤ)
  h_b       : paramInt L 176 .w32 = (sz.B : ℤ) ∧ (sz.B : ℤ) < 2 ^ 31
  h_h       : paramInt L 96 .w32 = (sz.H : ℤ) ∧ (sz.H : ℤ) < 2 ^ 31
  h_lq      : paramInt L 180 .w32 = (sz.Lq : ℤ) ∧ (sz.Lq : ℤ) < 2 ^ 31
  h_d       : sz.D = 128
  h_drnd    : paramInt L 204 .w32 = 128
  hp_o      : 0 ≤ paramInt L 112 .w64 ∧ paramInt L 112 .w64 < 2 ^ 64 ∧ paramInt L 112 .w64 % 16 = 0
  hp_oacc   : 0 ≤ paramInt L 120 .w64 ∧ paramInt L 120 .w64 < 2 ^ 64 ∧ paramInt L 120 .w64 % 16 = 0
  hp_lse    : 0 ≤ paramInt L 160 .w64 ∧ paramInt L 160 .w64 < 2 ^ 64
  hp_lseacc : 0 ≤ paramInt L 168 .w64 ∧ paramInt L 168 .w64 < 2 ^ 64
  hs_o_b    : (8 : ℤ) ∣ signedBits .w64 (paramInt L 128 .w64)
  hs_o_r    : (8 : ℤ) ∣ signedBits .w64 (paramInt L 136 .w64)
  hs_o_h    : (8 : ℤ) ∣ signedBits .w64 (paramInt L 144 .w64)
  h_flags   : (0 ≤ paramInt L 464 .w8 ∧ paramInt L 464 .w8 ≤ 1) ∧
              (0 ≤ paramInt L 465 .w8 ∧ paramInt L 465 .w8 ≤ 1)

set_option maxHeartbeats 8000000 in
private theorem launch_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    PreFacts L sz := by
  have p444 := hL.intParam_facts (off := 444) (w := .w32) (by decide) (by decide)
  have p96  := hL.intParam_facts (off := 96)  (w := .w32) (by decide) (by decide)
  have p176 := hL.intParam_facts (off := 176) (w := .w32) (by decide) (by decide)
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p168 := hL.intParam_facts (off := 168) (w := .w64) (by decide) (by decide)
  have p120 := hL.intParam_facts (off := 120) (w := .w64) (by decide) (by decide)
  have p204 := hL.intParam_facts (off := 204) (w := .w32) (by decide) (by decide)
  have p464 := hL.intParam_facts (off := 464) (w := .w8)  (by decide) (by decide)
  have p160 := hL.intParam_facts (off := 160) (w := .w64) (by decide) (by decide)
  have p465 := hL.intParam_facts (off := 465) (w := .w8)  (by decide) (by decide)
  have p112 := hL.intParam_facts (off := 112) (w := .w64) (by decide) (by decide)
  have p128 := hL.intParam_facts (off := 128) (w := .w64) (by decide) (by decide)
  have p144 := hL.intParam_facts (off := 144) (w := .w64) (by decide) (by decide)
  have p136 := hL.intParam_facts (off := 136) (w := .w64) (by decide) (by decide)
  rcases hL with ⟨hntid, _, hcx_lim, _, _, _⟩
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec,
    Spec.Lowering.lower] at hntid hpre
  rcases hpre with ⟨_hPre, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_h_oacc, _h_lseacc, h_b, h_h, h_d, h_lq, h_nsplit,
    h_drnd, h_kt, h_align16, h_stride_mod8, h_flags, h_ns_b, h_grid, _h_blk⟩
  clear _hPre _h_oacc _h_lseacc _h_blk
  have h192_some : ∃ z, MemRead.intAt? L.param 192 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 192 .w32 with _ | z
    · exfalso
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at h_d
    · exact ⟨z, rfl⟩
  obtain ⟨z192, h192⟩ := h192_some
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p444.2.1, p96.2.1, p176.2.1, p180.2.1, p120.2.1, p204.2.1, p464.2.1,
    p465.2.1, p112.2.1, p128.2.1, p144.2.1, p136.2.1, h192]
    at h_b h_h h_d h_lq h_nsplit h_drnd h_kt h_align16 h_stride_mod8 h_flags h_ns_b h_grid
  have h_d_val : sz.D = 128 := by omega
  have hs_z192 : signedBits .w32 z192 = 128 := by omega
  rw [hs_z192] at h_drnd
  have h_drnd_sb : signedBits .w32 (paramInt L 204 .w32) = 128 := by
    rcases h_drnd with ⟨_, h⟩ | ⟨hf, _⟩
    · simpa [show Int.tdiv (128 + 31) 32 * 32 = 128 by decide] using h
    · exfalso; exact hf (by decide)
  have h_drnd_eq : paramInt L 204 .w32 = 128 :=
    (signedBits_eq_of_nonneg p204.2.2.1 p204.2.2.2 (by decide) h_drnd_sb).2
  obtain ⟨h_b_31, h_b_eq⟩ := signedBits_eq_of_nonneg p176.2.2.1 p176.2.2.2 (Nat.cast_nonneg sz.B) h_b
  obtain ⟨h_h_31, h_h_eq⟩ := signedBits_eq_of_nonneg p96.2.2.1 p96.2.2.2 (Nat.cast_nonneg sz.H) h_h
  obtain ⟨h_lq_31, h_lq_eq⟩ := signedBits_eq_of_nonneg p180.2.2.1 p180.2.2.2 (Nat.cast_nonneg sz.Lq) h_lq
  obtain ⟨h_ns_31, h_ns_eq⟩ := signedBits_eq_of_nonneg p444.2.2.1 p444.2.2.2 (Nat.cast_nonneg sz.Nsplit) h_nsplit
  simp only [Width.bits, Nat.reduceSub] at h_b_31 h_h_31 h_lq_31
  rw [h_b_eq] at h_b_31; rw [h_h_eq] at h_h_31; rw [h_lq_eq] at h_lq_31
  have p168_b := p168.2.2; have p120_b := p120.2.2; have p464_b := p464.2.2
  have p160_b := p160.2.2; have p465_b := p465.2.2; have p112_b := p112.2.2
  simp only [Width.bits, Int.reducePow] at p168_b p120_b p464_b p160_b p465_b p112_b
  rw [h_nsplit] at h_ns_b
  have hN_b : 1 < sz.Nsplit ∧ sz.Nsplit ≤ 128 := by omega
  rw [h_b, h_h, h_lq] at h_grid
  have hbhlq_nn : (0 : ℤ) ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) + 4 - 1)] at h_grid
  have hgx_eq : (L.nctaid.x : ℤ) = ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) + 3) / 4 := by omega
  have hgy_eq : L.nctaid.y = 1 := by omega
  have hgz_eq : L.nctaid.z = 1 := by omega
  have ha_o : paramInt L 112 .w64 % 16 = 0 := Int.emod_eq_zero_of_dvd h_align16.1
  have ha_oa : paramInt L 120 .w64 % 16 = 0 := Int.emod_eq_zero_of_dvd h_align16.2
  rcases h_stride_mod8 with ⟨hsm_b, hsm_r, hsm_h⟩
  exact {
    hntid     := hntid
    hgx       := hgx_eq
    hgy       := hgy_eq
    hgz       := hgz_eq
    hcx_lim   := hcx_lim
    hload_444 := p444.1, hint_444 := p444.2.1
    hload_96  := p96.1,  hint_96  := p96.2.1
    hload_176 := p176.1, hint_176 := p176.2.1
    hload_180 := p180.1, hint_180 := p180.2.1
    hload_168 := p168.1, hint_168 := p168.2.1
    hload_120 := p120.1, hint_120 := p120.2.1
    hload_204 := p204.1, hint_204 := p204.2.1
    hload_464 := p464.1, hint_464 := p464.2.1
    hload_160 := p160.1, hint_160 := p160.2.1
    hload_465 := p465.1, hint_465 := p465.2.1
    hload_112 := p112.1, hint_112 := p112.2.1
    hload_128 := p128.1, hint_128 := p128.2.1
    hload_144 := p144.1, hint_144 := p144.2.1
    hload_136 := p136.1, hint_136 := p136.2.1
    hNsplit   := hN_b
    h_nsplits := h_ns_eq
    h_b       := ⟨h_b_eq, h_b_31⟩
    h_h       := ⟨h_h_eq, h_h_31⟩
    h_lq      := ⟨h_lq_eq, h_lq_31⟩
    h_d       := h_d_val
    h_drnd    := h_drnd_eq
    hp_o      := ⟨p112_b.1, p112_b.2, ha_o⟩
    hp_oacc   := ⟨p120_b.1, p120_b.2, ha_oa⟩
    hp_lse    := ⟨p160_b.1, p160_b.2⟩
    hp_lseacc := ⟨p168_b.1, p168_b.2⟩
    hs_o_b    := hsm_b
    hs_o_r    := hsm_r
    hs_o_h    := hsm_h
    h_flags   := ⟨⟨p464_b.1, h_flags.1⟩, ⟨p465_b.1, h_flags.2⟩⟩
  }

/-! ## 5. View Layout Evaluation Lemmas (`o`, `softmax_lse`, `oaccum`, `softmax_lseaccum`) -/

set_option maxHeartbeats 8000000 in
private theorem eval_o_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.outputs[0]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ bi ii hi di : ℤ,
        view.shape.InShape [bi, ii, hi, di] ↔
          (0 ≤ bi ∧ bi < sz.B) ∧ (0 ≤ ii ∧ ii < sz.Lq) ∧ (0 ≤ hi ∧ hi < sz.H) ∧ (0 ≤ di ∧ di < sz.D)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (bi ii hi di : ℤ),
        Spec.Shape.Index.toInts e = [bi, ii, hi, di] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L 112 .w64 +
            (bi * signedBits .w64 (paramInt L 128 .w64) +
             ii * signedBits .w64 (paramInt L 136 .w64) +
             hi * signedBits .w64 (paramInt L 144 .w64) + di) * 2)
            (.float .bf16))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro bi ii hi di
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
    exact ⟨fun ⟨hb, hi, hh, hd⟩ => ⟨hb, hi, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
           fun ⟨hb, hi, hh, hd⟩ => ⟨hb, hi, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
  · intro ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩ bi ii hi di he
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
    rcases he with ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hint_112, F.hint_128, F.hint_136, F.hint_144]

set_option maxHeartbeats 8000000 in
private theorem eval_lse_out_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (h464 : paramInt L 464 .w8 = 0) (h465 : paramInt L 465 .w8 = 0)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.outputs[1]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ bi hi ii : ℤ,
        view.shape.InShape [bi, hi, ii] ↔
          (0 ≤ bi ∧ bi < sz.B) ∧ (0 ≤ hi ∧ hi < sz.H) ∧ (0 ≤ ii ∧ ii < sz.Lq)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (bi hi ii : ℤ),
        Spec.Shape.Index.toInts e = [bi, hi, ii] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L 160 .w64 + (((bi * (sz.H : ℤ) + hi) * (sz.Lq : ℤ) + ii) * 4))
            (.float .fp32))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have hs96  : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by rw [F.h_h.1]; exact signedBits_w32_of_lt F.h_h.2
  have hs180 : signedBits .w32 (paramInt L 180 .w32) = (sz.Lq : ℤ) := by rw [F.h_lq.1]; exact signedBits_w32_of_lt F.h_lq.2
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro bi hi ii
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
    exact ⟨fun ⟨hb, hh, hi⟩ => ⟨hb, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hi⟩,
           fun ⟨hb, hh, hi⟩ => ⟨hb, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hi⟩⟩
  · intro ⟨b_f, h_f, i_f, ⟨⟩⟩ bi hi ii he
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hint_160, F.hint_464, F.hint_465, F.hint_96, F.hint_180, h464, h465, hs96, hs180]

set_option maxHeartbeats 8000000 in
private theorem eval_lseaccum_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.inputs[1]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ si bi hi ii : ℤ,
        view.shape.InShape [si, bi, hi, ii] ↔
          (0 ≤ si ∧ si < sz.Nsplit) ∧ (0 ≤ bi ∧ bi < sz.B) ∧ (0 ≤ hi ∧ hi < sz.H) ∧ (0 ≤ ii ∧ ii < sz.Lq)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (si bi hi ii : ℤ),
        Spec.Shape.Index.toInts e = [si, bi, hi, ii] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L 168 .w64 + ((((si * (sz.B : ℤ) + bi) * (sz.H : ℤ) + hi) * (sz.Lq : ℤ) + ii) * 4))
            (.float .fp32))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have hs176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by rw [F.h_b.1]; exact signedBits_w32_of_lt F.h_b.2
  have hs96  : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by rw [F.h_h.1]; exact signedBits_w32_of_lt F.h_h.2
  have hs180 : signedBits .w32 (paramInt L 180 .w32) = (sz.Lq : ℤ) := by rw [F.h_lq.1]; exact signedBits_w32_of_lt F.h_lq.2
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro si bi hi ii
    simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
    exact ⟨fun ⟨hs, hb, hh, hi⟩ => ⟨hs, hb, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hi⟩,
           fun ⟨hs, hb, hh, hi⟩ => ⟨hs, hb, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hi⟩⟩
  · intro ⟨s_f, b_f, h_f, i_f, ⟨⟩⟩ si bi hi ii he
    simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
    rcases he with ⟨rfl, rfl, rfl, rfl⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hint_168, F.hint_176, F.hint_96, F.hint_180, hs176, hs96, hs180]

set_option maxHeartbeats 8000000 in
private theorem eval_oaccum_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : (memSpec (𝕜 := 𝕜)).State sz} {i_in : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L sz)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.inputs[0]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ si bi hi ii di : ℤ,
        view.shape.InShape [si, bi, hi, ii, di] ↔
          (0 ≤ si ∧ si < sz.Nsplit) ∧ (0 ≤ bi ∧ bi < sz.B) ∧ (0 ≤ hi ∧ hi < sz.H) ∧
          (0 ≤ ii ∧ ii < sz.Lq) ∧ (0 ≤ di ∧ di < sz.D)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (si bi hi ii di : ℤ),
        Spec.Shape.Index.toInts e = [si, bi, hi, ii, di] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L 120 .w64 +
            (((((si * (sz.B : ℤ) + bi) * (sz.H : ℤ) + hi) * (sz.Lq : ℤ) + ii) * 128 + di) * 4))
            (.float .fp32))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  have hs176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by rw [F.h_b.1]; exact signedBits_w32_of_lt F.h_b.2
  have hs96  : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by rw [F.h_h.1]; exact signedBits_w32_of_lt F.h_h.2
  have hs180 : signedBits .w32 (paramInt L 180 .w32) = (sz.Lq : ℤ) := by rw [F.h_lq.1]; exact signedBits_w32_of_lt F.h_lq.2
  have hs204 : signedBits .w32 (paramInt L 204 .w32) = 128 := by rw [F.h_drnd]; decide
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro si bi hi ii di
    simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
    exact ⟨fun ⟨hs, hb, hh, hi, hd⟩ => ⟨hs, hb, hh, hi, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
           fun ⟨hs, hb, hh, hi, hd⟩ => ⟨hs, hb, hh, hi, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
  · intro ⟨s_f, b_f, h_f, i_f, d_f, ⟨⟩⟩ si bi hi ii di he
    simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
    rcases he with ⟨rfl, rfl, rfl, rfl, rfl⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hint_120, F.hint_176, F.hint_96, F.hint_180, F.hint_204, hs176, hs96, hs180, hs204]

/-! ## 6. Shared PTX `SymTerm` Evaluation Primitives -/

private structure EnvAgrees (L : Launch 𝕜) (cid : Dim3) (t : Nat) (env : Var → Option (Val 𝕜)) : Prop where
  htid : env .tid = some (.int t)
  hcx  : env (.sreg .ctaidX) = some (.int cid.x)
  hpar : ∀ off w, env (.param off w) = MemRead.load L.param off w

private theorem envAgrees_cutThreadEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat) :
    EnvAgrees L cid t (cutThreadEnv cuts L cid t) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem envAgrees_cutIterEnv (cuts : CutVal) (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (iter : Nat) :
    EnvAgrees L cid t (cutIterEnv cuts L cid t l? iter) := by
  cases l? <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem evalInt_env_param {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (M : Mem 𝕜) {off : Nat} {w : Width} {z : ℤ}
    (hl : MemRead.load L.param off w = some (.int z)) :
    evalInt env M (.var (.param off w)) = some z := by
  simp [evalInt, SymTerm.evalVal, he.hpar off w, hl]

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

private theorem evalInt_setp_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp c ⟨.u, .w32⟩) a b) =
      some (if c.eval x y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte, Option.map_some]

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

private theorem evalInt_cvt_u32_64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {sd : Bool} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w32 sd .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, ne_eq, not_true_eq_false, and_false, reduceCtorEq, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_shl64_lit {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a : SymTerm} {x : ℤ}
    (c : ℤ) (k : Nat) (hc : c = (k : ℤ)) (hk : k ≤ 64) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shl ⟨bas, .w64⟩) a (.const c)) = some ((x * 2 ^ k) % 2 ^ 64) := by
  subst hc; exact evalInt_shl64 hk ha

private theorem evalInt_shl32_lit {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a : SymTerm} {x : ℤ}
    (c : ℤ) (k : Nat) (hc : c = (k : ℤ)) (hk : k ≤ 32) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shl ⟨bas, .w32⟩) a (.const c)) = some ((x * 2 ^ k) % 2 ^ 32) := by
  subst hc; exact evalInt_shl32 hk ha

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

private theorem scratch_regs_pred_one (vb : Val 𝕜) :
    (Scratch.regs [Val.int 0, vb]).pred 1 = false := by
  simp only [Scratch.regs, show ¬ (1 = 0) by decide, ↓reduceIte, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  exact beq_eq_false_iff_ne.mpr (by intro hc; injection hc; omega)

private theorem fn2_evalVal_pbin_and_zero_left (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (vb : Val 𝕜) :
    Fn2.evalVal env M (.pbin .and) (.int 0) vb = some (.int 0) := by
  cases vb with
  | int z => simp [Fn2.evalVal, Fn2.isData, Fn2.eval]
  | num _ _ | pair _ _ =>
    change Scratch.run (.pbin .and ⟨0⟩ (.reg ⟨1⟩) (.reg ⟨2⟩)) .pred 0 [Val.int 0, _] = some (.int 0)
    simp [Scratch.run, Scratch.thread, exec, Thread.eval, RegFile.get, scratch_regs_pred_one,
      Thread.set, Thread.next, RegFile.set, upd]

private theorem not_holdsIn_pbin_and_left {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (ha : evalInt env M a = some 0) :
    ¬ HoldsIn env M (.app2 (.pbin .and) a b) := by
  intro h
  simp only [HoldsIn, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some] at h
  cases hb : b.evalVal env M with
  | none => simp [hb] at h
  | some vb => simp [hb, fn2_evalVal_pbin_and_zero_left] at h

private theorem evalVal_selp_true {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm}
    (hc : c.evalVal env M = some (.int 1)) :
    (SymTerm.app3 .selp c a b).evalVal env M = a.evalVal env M := by
  simp [SymTerm.evalVal, hc]

private theorem evalInt_selp_true {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a : SymTerm} {v : ℤ}
    (hc : evalInt env M c = some 1) (ha : evalInt env M a = some v) (b : SymTerm) :
    evalInt env M (.app3 .selp c a b) = some v := by
  rw [evalInt, evalVal_selp_true (evalVal_of_evalInt hc), ← evalInt]; exact ha

private theorem evalInt_cvt_s32_64_nonneg {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {sd : Bool} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 sd .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1,
      Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_cvt_u64_u32_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some (x % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_emod_of_dvd x (by decide : (2 ^ 32 : ℤ) ∣ 2 ^ 64),
      Int.emod_emod_of_dvd x (by decide : (2 ^ 32 : ℤ) ∣ 2 ^ 32)]

private theorem evalInt_add32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x + y) (h1 : x + y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some (x + y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_add, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_sub32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x - y) (h1 : x - y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) = some (x - y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_mulLo32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x * y) (h1 : x * y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_mulLo, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_and_b32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} (m : ℤ)
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hm0 : 0 ≤ m) (hm1 : m < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const m)) = some ((x.toNat &&& m.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hm0 hm1]
  have hlt : (x.toNat &&& m.toNat) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_div_s32_var {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 < y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w32⟩) a b) = some (x / y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    toSigned_w32_of_lt hx1, toSigned_w32_of_lt hy1, ↓reduceIte, true_and]
  have hne : ¬ (y = 0 ∨ x = -2 ^ (32 - 1) ∧ y = -1) := by omega
  simp only [hne, ↓reduceIte, Int.tdiv_eq_ediv_of_nonneg hx0, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (le_of_lt hy0)) (lt_of_le_of_lt (Int.ediv_le_self y hx0) (lt_trans hx1 (by decide)))

private theorem evalInt_rem_s32_var {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 < y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .rem ⟨.s, .w32⟩) a b) = some (x % y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    toSigned_w32_of_lt hx1, toSigned_w32_of_lt hy1, ↓reduceIte, true_and]
  have hne : ¬ (y = 0 ∨ x = -2 ^ (32 - 1) ∧ y = -1) := by omega
  have hy_ne : y ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Int.tmod_eq_emod_of_nonneg hx0, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.emod_nonneg x hy_ne) (lt_trans (Int.emod_lt_of_pos x hy0) (lt_trans hy1 (by decide : (2 ^ 31 : ℤ) < 2 ^ 32)))

private theorem evalInt_madLo32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z)
    (h0 : 0 ≤ x * y + z) (h1 : x * y + z < 2 ^ 32) :
    evalInt env M (.app3 (.madLo ⟨bas, .w32⟩) a b c) = some (x * y + z) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madLo, Fn3.eval, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_mulWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 32) :
    evalInt env M (.app2 (.mulWide ⟨.u, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) (by nlinarith)

private theorem evalInt_sub64_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) = some ((x - y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some]

private theorem evalInt_div_s64_var {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 63) (hy0 : 0 < y) (hy1 : y < 2 ^ 63) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w64⟩) a b) = some (x / y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    toSigned_w64_of_lt hx1, toSigned_w64_of_lt hy1, ↓reduceIte, true_and]
  have hne : ¬ (y = 0 ∨ x = -2 ^ (64 - 1) ∧ y = -1) := by omega
  simp only [hne, ↓reduceIte, Int.tdiv_eq_ediv_of_nonneg hx0, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (le_of_lt hy0)) (lt_of_le_of_lt (Int.ediv_le_self y hx0) (lt_trans hx1 (by decide)))

private theorem evalInt_rem_s64_var {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 63) (hy0 : 0 < y) (hy1 : y < 2 ^ 63) :
    evalInt env M (.app2 (.ibin .rem ⟨.s, .w64⟩) a b) = some (x % y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    toSigned_w64_of_lt hx1, toSigned_w64_of_lt hy1, ↓reduceIte, true_and]
  have hne : ¬ (y = 0 ∨ x = -2 ^ (64 - 1) ∧ y = -1) := by omega
  have hy_ne : y ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Int.tmod_eq_emod_of_nonneg hx0, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.emod_nonneg x hy_ne) (lt_trans (Int.emod_lt_of_pos x hy0) (lt_trans hy1 (by decide : (2 ^ 63 : ℤ) < 2 ^ 64)))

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

private theorem evalInt_or_zero_right {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : evalInt env M a = some (x : ℤ)) (hx : (x : ℤ) < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .or ⟨.u, .w64⟩) a (.const 0)) = some (x : ℤ) := by
  have hor := evalInt_or_u64 ha (evalInt_const env M 0) (Nat.cast_nonneg _) hx (by decide) (by decide)
  simpa only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 by decide, Nat.or_zero] using hor

private theorem evalInt_zbin_emod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} (d : ℤ)
    (ha : evalInt env M a = some x) (hd : d ≠ 0) :
    evalInt env M (.app2 (.zbin .emod .int) a (.const d)) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    hd, ↓reduceIte, Option.map_some]

private theorem indicesAt_3_eq {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat}
    {a b c : SymTerm} {va vb vc : ℤ}
    (ha : evalInt env M a = some va) (hb : evalInt env M b = some vb) (hc : evalInt env M c = some vc) :
    (ViewElem.mk v [a, b, c]).indicesAt env M = some [va, vb, vc] := by
  simp [ViewElem.indicesAt, ha, hb, hc]

private theorem indicesAt_4_eq {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat}
    {a b c d : SymTerm} {va vb vc vd : ℤ}
    (ha : evalInt env M a = some va) (hb : evalInt env M b = some vb)
    (hc : evalInt env M c = some vc) (hd : evalInt env M d = some vd) :
    (ViewElem.mk v [a, b, c, d]).indicesAt env M = some [va, vb, vc, vd] := by
  simp [ViewElem.indicesAt, ha, hb, hc, hd]

private theorem indicesAt_5_eq {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat}
    {a b c d e : SymTerm} {va vb vc vd ve : ℤ}
    (ha : evalInt env M a = some va) (hb : evalInt env M b = some vb)
    (hc : evalInt env M c = some vc) (hd : evalInt env M d = some vd) (he : evalInt env M e = some ve) :
    (ViewElem.mk v [a, b, c, d, e]).indicesAt env M = some [va, vb, vc, vd, ve] := by
  simp [ViewElem.indicesAt, ha, hb, hc, hd, he]

private theorem eval_w0_indices {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bi hi ii : ℤ}
    (hc : evalInt env M t8 = some 1)
    (hb : evalInt env M (.app2 (.ibin .div ⟨.s, .w64⟩) t13 t14) = some bi)
    (hh : evalInt env M (.app2 (.ibin .rem ⟨.s, .w64⟩) t13 t14) = some hi)
    (hr : evalInt env M t21 = some ii) :
    ({ view := 1, indices := [SymTerm.app3 (Fn3.selp) (t8) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t13) (t14)) (SymTerm.app3 (Fn3.selp) (t16) (t17) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t13) (t20)) (t17))), SymTerm.app3 (Fn3.selp) (t8) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t13) (t14)) (SymTerm.app3 (Fn3.selp) (t16) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t13) (t20)) (SymTerm.const 0))), SymTerm.app3 (Fn3.selp) (t8) (t21) (SymTerm.app3 (Fn3.selp) (t16) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (t19) (t21) (SymTerm.const 0)))] } : ViewElem).indicesAt env M = some [bi, hi, ii] :=
  indicesAt_3_eq (evalInt_selp_true hc hb _) (evalInt_selp_true hc hh _) (evalInt_selp_true hc hr _)

/-! ## 7. Shared Kernel Subterm Evaluations under `SafeCombineWrites` -/

private theorem grid_bounds_of_safe {L : Launch 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineWrites L sz)
    {cid : Dim3} (hcx : cid.x < L.nctaid.x) :
    0 < (sz.B : ℤ) ∧ 0 < (sz.H : ℤ) ∧ 0 < (sz.Lq : ℤ) ∧
    (sz.H : ℤ) * (sz.Lq : ℤ) < 2 ^ 31 ∧
    4 * (cid.x : ℤ) + 4 ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by
  obtain ⟨_, _, hdiv4, hbhlq_31⟩ := hSafe
  have hgx := F.hgx
  have hbhlq_pos : 0 < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by omega
  have hb0 : (0 : ℤ) ≤ sz.B := Nat.cast_nonneg _
  have hh0 : (0 : ℤ) ≤ sz.H := Nat.cast_nonneg _
  have hl0 : (0 : ℤ) ≤ sz.Lq := Nat.cast_nonneg _
  have hb_pos : 0 < (sz.B : ℤ) := by
    by_contra h; have hb_z : (sz.B : ℤ) = 0 := by omega
    rw [hb_z] at hbhlq_pos; norm_num at hbhlq_pos
  have hh_pos : 0 < (sz.H : ℤ) := by
    by_contra h; have hh_z : (sz.H : ℤ) = 0 := by omega
    rw [hh_z] at hbhlq_pos; norm_num at hbhlq_pos
  have hl_pos : 0 < (sz.Lq : ℤ) := by
    by_contra h; have hl_z : (sz.Lq : ℤ) = 0 := by omega
    rw [hl_z] at hbhlq_pos; norm_num at hbhlq_pos
  have hhlq_le : (sz.H : ℤ) * (sz.Lq : ℤ) ≤ (sz.B : ℤ) * ((sz.H : ℤ) * (sz.Lq : ℤ)) :=
    le_mul_of_one_le_left (mul_nonneg hh0 hl0) hb_pos
  have hhlq_31 : (sz.H : ℤ) * (sz.Lq : ℤ) < 2 ^ 31 := by linarith
  have hcx4 : 4 * (cid.x : ℤ) + 4 ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by omega
  exact ⟨hb_pos, hh_pos, hl_pos, hhlq_31, hcx4⟩

private theorem eval_t1_c_both {L : Launch 𝕜} {sz : Sizes} (F : PreFacts L sz)
    (h464 : paramInt L 464 .w8 = 0) (h465 : paramInt L 465 .w8 = 0)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (M₀ : Mem 𝕜) :
    evalInt env M₀ t1 = some 1 ∧
    evalInt env M₀ (.app1 .pnot t1) = some 0 ∧
    evalInt env M₀ t8 = some 1 := by
  have hp464 : evalInt env M₀ (.var (.param 464 .w8)) = some 0 := by
    rw [← h464]; exact evalInt_env_param he M₀ F.hload_464
  have hp465 : evalInt env M₀ (.var (.param 465 .w8)) = some 0 := by
    rw [← h465]; exact evalInt_env_param he M₀ F.hload_465
  have ht1 : evalInt env M₀ t1 = some 1 := by
    unfold t1
    have hcvt := evalInt_cvt_u8_u16 hp464 (by decide) (by decide)
    rw [evalInt_setp_s16 hcvt (evalInt_const env M₀ 0)]; decide
  have hpnot1 : evalInt env M₀ (.app1 .pnot t1) = some 0 := by
    rw [evalInt_pnot ht1]; decide
  have hc_sw : evalInt env M₀ t6 = some 1 := by
    unfold t6; rw [evalInt_setp_s64 hp465 (evalInt_const env M₀ 0)]; decide
  have hc_un : evalInt env M₀ t7 = some 1 := by
    unfold t7; rw [evalInt_setp_s64 hp464 (evalInt_const env M₀ 0)]; decide
  have hc_b : evalInt env M₀ t8 = some 1 := by
    unfold t8; rw [evalInt_pbin_and hc_sw hc_un]; decide
  exact ⟨ht1, hpnot1, hc_b⟩

private theorem eval_cta_size_terms {L : Launch 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineWrites L sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (M₀ : Mem 𝕜)
    (hcx : cid.x < L.nctaid.x) :
    evalInt env M₀ t2 = some (4 * (cid.x : ℤ)) ∧
    evalInt env M₀ t3 = some (4 * (cid.x : ℤ)) ∧
    evalInt env M₀ t9 = some (4 * (cid.x : ℤ)) ∧
    evalInt env M₀ t12 = some (sz.Lq : ℤ) ∧
    evalInt env M₀ t14 = some (sz.H : ℤ) ∧
    evalInt env M₀ t33 = some ((sz.H : ℤ) * (sz.Lq : ℤ)) ∧
    evalInt env M₀ t35 = some ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) ∧
    evalInt env M₀ t36 = some ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) := by
  obtain ⟨hb_pos, hh_pos, hl_pos, hhlq_31, hcx4_le⟩ := grid_bounds_of_safe F hSafe hcx
  have hbhlq_31 := hSafe.2.2.2
  have hcx_lim := F.hcx_lim
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, he.hcx]
  have hp96 : evalInt env M₀ (.var (.param 96 .w32)) = some (sz.H : ℤ) := by
    rw [← F.h_h.1]; exact evalInt_env_param he M₀ F.hload_96
  have hp176 : evalInt env M₀ (.var (.param 176 .w32)) = some (sz.B : ℤ) := by
    rw [← F.h_b.1]; exact evalInt_env_param he M₀ F.hload_176
  have hp180 : evalInt env M₀ (.var (.param 180 .w32)) = some (sz.Lq : ℤ) := by
    rw [← F.h_lq.1]; exact evalInt_env_param he M₀ F.hload_180
  have hshl_cx : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 2)) =
      some (4 * (cid.x : ℤ)) := by
    rw [evalInt_shl32_lit (bas := .b) 2 2 rfl (by decide) hcx_v,
        show (cid.x : ℤ) * 2 ^ 2 = 4 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have ht2 : evalInt env M₀ t2 = some (4 * (cid.x : ℤ)) := by
    unfold t2; exact evalInt_cvt_u32_64 (sd := false) hshl_cx (by omega) (by omega)
  have hcx4_32 : evalInt env M₀ t3 = some (4 * (cid.x : ℤ)) := by
    unfold t3; rw [evalInt_cvt_u64_u32_mod ht2, Int.emod_eq_of_lt (by omega) (by omega)]
  have hcx4_u64 : evalInt env M₀ t9 = some (4 * (cid.x : ℤ)) := by
    unfold t9
    rw [evalInt_mulLo64 (bas := .s) hcx_v (evalInt_const env M₀ 4),
        show (cid.x : ℤ) * 4 = 4 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have hlq_u64 : evalInt env M₀ t12 = some (sz.Lq : ℤ) := by
    unfold t12; exact evalInt_cvt_s32_64_nonneg (sd := false) hp180 (Nat.cast_nonneg _) F.h_lq.2
  have hh_u64 : evalInt env M₀ t14 = some (sz.H : ℤ) := by
    unfold t14; exact evalInt_cvt_s32_64_nonneg (sd := false) hp96 (Nat.cast_nonneg _) F.h_h.2
  have hhlq_32 : evalInt env M₀ t33 = some ((sz.H : ℤ) * (sz.Lq : ℤ)) := by
    unfold t33; exact evalInt_mulLo32_exact (bas := .s) hp96 hp180 (by positivity) (by omega)
  have hbhlq_raw : evalInt env M₀ t34 = some ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) := by
    unfold t34
    have hm := evalInt_mulLo32_exact (bas := .s) hhlq_32 hp176 (by positivity)
      (by linarith [show (sz.H : ℤ) * (sz.Lq : ℤ) * (sz.B : ℤ) = (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) by ring])
    rwa [show (sz.H : ℤ) * (sz.Lq : ℤ) * (sz.B : ℤ) = (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) by ring] at hm
  have hbhlq_64 : evalInt env M₀ t35 = some ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) := by
    unfold t35; exact evalInt_cvt_s32_64_nonneg (sd := true) hbhlq_raw (by positivity) hbhlq_31
  have hbhlq_32 : evalInt env M₀ t36 = some ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) := by
    unfold t36; rw [evalInt_cvt_u64_u32_mod hbhlq_64, Int.emod_eq_of_lt (by positivity) (by omega)]
  exact ⟨ht2, hcx4_32, hcx4_u64, hlq_u64, hh_u64, hhlq_32, hbhlq_64, hbhlq_32⟩

/-! ## 8. `writes_land_under_safe` & `one_writer` -/

set_option maxHeartbeats 8000000 in
private theorem eval_w2_w3_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineWrites L sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) :
    let gRow : ℤ := 4 * (cid.x : ℤ) + (t / 32 : ℕ)
    let bVal : ℤ := (gRow / (sz.Lq : ℤ)) / (sz.H : ℤ)
    let hVal : ℤ := (gRow / (sz.Lq : ℤ)) % (sz.H : ℤ)
    let iVal : ℤ := gRow % (sz.Lq : ℤ)
    let base : ℤ := paramInt L 112 .w64 +
      (bVal * signedBits .w64 (paramInt L 128 .w64) +
       iVal * signedBits .w64 (paramInt L 136 .w64) +
       hVal * signedBits .w64 (paramInt L 144 .w64) + ((t % 32) * 4 : ℕ)) * 2
    HoldsIn env M₀ t37 ∧
    evalInt env M₀ t130 = some bVal ∧
    evalInt env M₀ t132 = some iVal ∧
    evalInt env M₀ t131 = some hVal ∧
    evalInt env M₀ t125 = some (((t % 32) * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t125)) = some (((t % 32) * 4 + 2 : ℕ) : ℤ) ∧
    evalInt env M₀ t129 = some (base % 2 ^ 64) ∧
    evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t129 (.const 4)) = some ((base + 4) % 2 ^ 64) := by
  dsimp only
  obtain ⟨hb_pos, hh_pos, hl_pos, hhlq_31, hcx4_le⟩ := grid_bounds_of_safe F hSafe hcx
  have hbhlq_31 := hSafe.2.2.2
  obtain ⟨ht2, hcx4_32, _, hlq_u64, hh_u64, hhlq_32, _, hbhlq_32⟩ := eval_cta_size_terms F hSafe he M₀ hcx
  let gRow : ℤ := 4 * (cid.x : ℤ) + (t / 32 : ℕ)
  have hg0 : 0 ≤ gRow := by dsimp only [gRow]; omega
  have hg_lt : gRow < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by dsimp only [gRow]; omega
  have hg_31 : gRow < 2 ^ 31 := lt_of_lt_of_le hg_lt (le_of_lt hbhlq_31)
  have htdiv32_s : evalInt env M₀ t4 = some ((t / 32 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t4 (fun u => ((u / 32 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hrow32 : evalInt env M₀ t5 = some gRow := by
    unfold t5; exact evalInt_add32_exact (bas := .s) hcx4_32 htdiv32_s hg0 (by omega)
  have hgd : HoldsIn env M₀ t37 := by
    unfold t37
    have hsp := evalInt_setp_s32 (c := .ge) hrow32 hbhlq_32
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hg_31, toSigned_w32_of_lt hbhlq_31,
      not_le.mpr hg_lt, ↓reduceIte] at hsp
    have hpn := evalInt_pnot hsp
    rw [holdsIn_iff_evalInt hpn]; decide
  have hhlq_pos : 0 < (sz.H : ℤ) * (sz.Lq : ℤ) := mul_pos hh_pos hl_pos
  have hdiv_eq : gRow / ((sz.H : ℤ) * (sz.Lq : ℤ)) = (gRow / (sz.Lq : ℤ)) / (sz.H : ℤ) := by
    rw [mul_comm (sz.H : ℤ) (sz.Lq : ℤ), ← Int.ediv_ediv_of_nonneg (le_of_lt hl_pos)]
  have hrem_div_eq : (gRow % ((sz.H : ℤ) * (sz.Lq : ℤ))) / (sz.Lq : ℤ) = (gRow / (sz.Lq : ℤ)) % (sz.H : ℤ) := by
    have hd1 : ((sz.H : ℤ) * (sz.Lq : ℤ)) * (gRow / ((sz.H : ℤ) * (sz.Lq : ℤ))) + gRow % ((sz.H : ℤ) * (sz.Lq : ℤ)) = gRow :=
      Int.mul_ediv_add_emod gRow ((sz.H : ℤ) * (sz.Lq : ℤ))
    have hrem_eq : gRow % ((sz.H : ℤ) * (sz.Lq : ℤ)) = gRow + (-(gRow / ((sz.H : ℤ) * (sz.Lq : ℤ))) * (sz.H : ℤ)) * (sz.Lq : ℤ) := by
      linear_combination hd1
    rw [hrem_eq, Int.add_mul_ediv_right _ _ (ne_of_gt hl_pos), hdiv_eq]
    have hd2 := Int.mul_ediv_add_emod (gRow / (sz.Lq : ℤ)) (sz.H : ℤ)
    linarith
  obtain ⟨hb_in, hh_in, hi_in, hflat_g⟩ := flat_row_decomp hg0 hg_lt hb_pos hh_pos hl_pos
  let bVal : ℤ := (gRow / (sz.Lq : ℤ)) / (sz.H : ℤ)
  let hVal : ℤ := (gRow / (sz.Lq : ℤ)) % (sz.H : ℤ)
  let iVal : ℤ := gRow % (sz.Lq : ℤ)
  have hb32 : evalInt env M₀ t124 = some bVal := by
    unfold t124
    rw [evalInt_div_s32_var hrow32 hhlq_32 hg0 hg_31 hhlq_pos hhlq_31, hdiv_eq]
  have hw2_b : evalInt env M₀ t130 = some bVal := by
    unfold t130
    exact evalInt_cvt_s32_64_nonneg (sd := false) hb32 hb_in.1 (lt_trans hb_in.2 F.h_b.2)
  have hp180 : evalInt env M₀ (.var (.param 180 .w32)) = some (sz.Lq : ℤ) := by
    rw [← F.h_lq.1]; exact evalInt_env_param he M₀ F.hload_180
  have hw2_h : evalInt env M₀ t131 = some hVal := by
    unfold t131
    have hr := evalInt_rem_s32_var hrow32 hhlq_32 hg0 hg_31 hhlq_pos hhlq_31
    have hr0 : 0 ≤ gRow % ((sz.H : ℤ) * (sz.Lq : ℤ)) := Int.emod_nonneg _ (ne_of_gt hhlq_pos)
    have hr31 : gRow % ((sz.H : ℤ) * (sz.Lq : ℤ)) < 2 ^ 31 :=
      lt_trans (Int.emod_lt_of_pos _ hhlq_pos) hhlq_31
    have hd := evalInt_div_s32_var hr hp180 hr0 hr31 hl_pos F.h_lq.2
    rw [hrem_div_eq] at hd
    exact evalInt_cvt_s32_64_nonneg (sd := false) hd hh_in.1 (lt_trans hh_in.2 F.h_h.2)
  have htdiv32_u64 : evalInt env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t4) = some ((t / 32 : ℕ) : ℤ) :=
    evalInt_cvt_s32_64_nonneg (sd := false) htdiv32_s (Nat.cast_nonneg _) (by omega)
  have hw2_i : evalInt env M₀ t132 = some iVal := by
    unfold t132
    have hm1a := evalInt_mulLo64 (bas := .s) hw2_b hlq_u64
    have hm1b := evalInt_mulLo64 (bas := .s) hm1a hh_u64
    have hm1n := evalInt_mulLo64 (bas := .s) hm1b (evalInt_const env M₀ (-1))
    have hm2a := evalInt_mulLo64 (bas := .s) hlq_u64 hw2_h
    have hm2n := evalInt_mulLo64 (bas := .s) hm2a (evalInt_const env M₀ (-1))
    have ha1 := evalInt_add64 (bas := .s) hm1n hm2n
    have ha2 := evalInt_add64 (bas := .s) ha1 ht2
    rw [evalInt_add64 (bas := .s) ha2 htdiv32_u64]
    simp only [mul_emod_left, Int.emod_add_emod, Int.add_emod_emod]
    have hi_eq : bVal * (sz.Lq : ℤ) * (sz.H : ℤ) * -1 + (sz.Lq : ℤ) * hVal * -1 + 4 * (cid.x : ℤ) + (t / 32 : ℕ) = iVal := by
      dsimp only [bVal, hVal, iVal, gRow] at hflat_g ⊢
      linarith
    rw [hi_eq, Int.emod_eq_of_lt hi_in.1 (lt_trans hi_in.2 (by have := F.h_lq.2; omega))]
  have hw2_d0 : evalInt env M₀ t125 = some (((t % 32) * 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t125 (fun u => (((u % 32) * 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hw3_d0 : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t125)) = some (((t % 32) * 4 + 2 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t125)) (fun u => (((u % 32) * 4 + 2 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hbmul_nn : 0 ≤ bVal * ((sz.H : ℤ) * (sz.Lq : ℤ)) := mul_nonneg hb_in.1 (le_of_lt hhlq_pos)
  have hbmul_le : bVal * ((sz.H : ℤ) * (sz.Lq : ℤ)) ≤ gRow := by
    dsimp only [bVal]; rw [← hdiv_eq]; exact Int.ediv_mul_le gRow (ne_of_gt hhlq_pos)
  have hbmul_32 : bVal * ((sz.H : ℤ) * (sz.Lq : ℤ)) < 2 ^ 32 := lt_of_le_of_lt hbmul_le (lt_trans hg_31 (by decide))
  have hbmul : evalInt env M₀ t126 = some (bVal * ((sz.H : ℤ) * (sz.Lq : ℤ))) := by
    unfold t126
    exact evalInt_mulLo32_exact (bas := .s) hb32 hhlq_32 hbmul_nn hbmul_32
  have hsub_b : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t5 t126) =
      some (gRow % ((sz.H : ℤ) * (sz.Lq : ℤ))) := by
    have hs := evalInt_sub32_exact (bas := .s) hrow32 hbmul (by linarith) (by linarith [show (2 ^ 31 : ℤ) < 2 ^ 32 by decide])
    have hd1 := Int.mul_ediv_add_emod gRow ((sz.H : ℤ) * (sz.Lq : ℤ))
    rw [hdiv_eq] at hd1
    have heq : gRow - bVal * ((sz.H : ℤ) * (sz.Lq : ℤ)) = gRow % ((sz.H : ℤ) * (sz.Lq : ℤ)) := by
      dsimp only [bVal]; linear_combination -hd1
    rwa [heq] at hs
  have hh32 : evalInt env M₀ t127 = some hVal := by
    unfold t127
    have hr0 : 0 ≤ gRow % ((sz.H : ℤ) * (sz.Lq : ℤ)) := Int.emod_nonneg _ (ne_of_gt hhlq_pos)
    have hr31 : gRow % ((sz.H : ℤ) * (sz.Lq : ℤ)) < 2 ^ 31 :=
      lt_trans (Int.emod_lt_of_pos _ hhlq_pos) hhlq_31
    rw [evalInt_div_s32_var hsub_b hp180 hr0 hr31 hl_pos F.h_lq.2, hrem_div_eq]
  have hmad_nn : 0 ≤ (sz.Lq : ℤ) * hVal + bVal * ((sz.H : ℤ) * (sz.Lq : ℤ)) :=
    add_nonneg (mul_nonneg (le_of_lt hl_pos) hh_in.1) hbmul_nn
  have hmad_le : (sz.Lq : ℤ) * hVal + bVal * ((sz.H : ℤ) * (sz.Lq : ℤ)) ≤ gRow := by
    dsimp only [bVal, hVal] at hflat_g ⊢; linarith [hi_in.1]
  have hmad_i : evalInt env M₀ (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) t127 t126) =
      some ((bVal * (sz.H : ℤ) + hVal) * (sz.Lq : ℤ)) := by
    have hm := evalInt_madLo32_exact (bas := .s) hp180 hh32 hbmul hmad_nn (lt_of_le_of_lt hmad_le (lt_trans hg_31 (by decide)))
    rwa [show (sz.Lq : ℤ) * hVal + bVal * ((sz.H : ℤ) * (sz.Lq : ℤ)) = (bVal * (sz.H : ℤ) + hVal) * (sz.Lq : ℤ) by ring] at hm
  have hi32 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t5
      (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) t127 t126)) = some iVal := by
    have hprod_nn : 0 ≤ (bVal * (sz.H : ℤ) + hVal) * (sz.Lq : ℤ) := by linarith [show (sz.Lq : ℤ) * hVal + bVal * ((sz.H : ℤ) * (sz.Lq : ℤ)) = (bVal * (sz.H : ℤ) + hVal) * (sz.Lq : ℤ) by ring]
    have hprod_le : (bVal * (sz.H : ℤ) + hVal) * (sz.Lq : ℤ) ≤ gRow := by linarith [show (sz.Lq : ℤ) * hVal + bVal * ((sz.H : ℤ) * (sz.Lq : ℤ)) = (bVal * (sz.H : ℤ) + hVal) * (sz.Lq : ℤ) by ring]
    have hs := evalInt_sub32_exact (bas := .s) hrow32 hmad_i (by linarith) (by linarith [show (2 ^ 31 : ℤ) < 2 ^ 32 by decide])
    have heq : gRow - (bVal * (sz.H : ℤ) + hVal) * (sz.Lq : ℤ) = iVal := by
      dsimp only [bVal, hVal, iVal] at hflat_g ⊢; linarith
    rwa [heq] at hs
  have hb64 := evalInt_cvt_s32_64_nonneg (sd := true) hb32 hb_in.1 (lt_trans hb_in.2 F.h_b.2)
  have hh64 := evalInt_cvt_s32_64_nonneg (sd := true) hh32 hh_in.1 (lt_trans hh_in.2 F.h_h.2)
  have hi64 := evalInt_cvt_s32_64_nonneg (sd := true) hi32 hi_in.1 (lt_trans hi_in.2 F.h_lq.2)
  have hp112 := evalInt_env_param he M₀ F.hload_112
  have hp128 := evalInt_env_param he M₀ F.hload_128
  have hp136 := evalInt_env_param he M₀ F.hload_136
  have hp144 := evalInt_env_param he M₀ F.hload_144
  let base : ℤ := paramInt L 112 .w64 +
    (bVal * signedBits .w64 (paramInt L 128 .w64) +
     iVal * signedBits .w64 (paramInt L 136 .w64) +
     hVal * signedBits .w64 (paramInt L 144 .w64) + ((t % 32) * 4 : ℕ)) * 2
  have hts64 : ∀ z : ℤ, z % 2 ^ 64 = signedBits .w64 z % 2 ^ 64 :=
    fun z => by rw [signedBits_eq_toSigned]; exact (toSigned_emod .w64 z).symm
  have ho_off : evalInt env M₀ t128 =
      some ((bVal * signedBits .w64 (paramInt L 128 .w64) +
             iVal * signedBits .w64 (paramInt L 136 .w64) +
             hVal * signedBits .w64 (paramInt L 144 .w64) + ((t % 32) * 4 : ℕ)) % 2 ^ 64) := by
    unfold t128
    have hm_b := evalInt_mulLo64 (bas := .s) hp128 hb64
    have hm_h := evalInt_mulLo64 (bas := .s) hp144 hh64
    have hm_r := evalInt_mulLo64 (bas := .s) hp136 hi64
    have ha1 := evalInt_add64 (bas := .s) hm_b hw2_d0
    have ha2 := evalInt_add64 (bas := .s) ha1 hm_h
    rw [evalInt_add64 (bas := .s) ha2 hm_r]
    have h128_eq : (paramInt L 128 .w64 * bVal) % 2 ^ 64 = (bVal * signedBits .w64 (paramInt L 128 .w64)) % 2 ^ 64 := by
      rw [mul_comm, Int.mul_emod, hts64 (paramInt L 128 .w64), ← Int.mul_emod]
    have h144_eq : (paramInt L 144 .w64 * hVal) % 2 ^ 64 = (hVal * signedBits .w64 (paramInt L 144 .w64)) % 2 ^ 64 := by
      rw [mul_comm, Int.mul_emod, hts64 (paramInt L 144 .w64), ← Int.mul_emod]
    have h136_eq : (paramInt L 136 .w64 * iVal) % 2 ^ 64 = (iVal * signedBits .w64 (paramInt L 136 .w64)) % 2 ^ 64 := by
      rw [mul_comm, Int.mul_emod, hts64 (paramInt L 136 .w64), ← Int.mul_emod]
    rw [h128_eq, h144_eq, h136_eq]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    apply congrArg some; apply congrArg (· % 2 ^ 64); ring
  have hw2_addr : evalInt env M₀ t129 = some (base % 2 ^ 64) := by
    unfold t129
    have hdbl := evalInt_add64 (bas := .s) ho_off ho_off
    rw [evalInt_add64 (bas := .s) hp112 hdbl]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    apply congrArg some; apply congrArg (· % 2 ^ 64); dsimp only [base]; ring
  have hw3_addr : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t129 (.const 4)) = some ((base + 4) % 2 ^ 64) := by
    rw [evalInt_add64 (bas := .b) hw2_addr (evalInt_const env M₀ 4), Int.emod_add_emod]
  exact ⟨hgd, hw2_b, hw2_i, hw2_h, hw2_d0, hw3_d0, hw2_addr, hw3_addr⟩

set_option maxHeartbeats 8000000 in
/-- Conditional `writes_land` under `SafeCombineWrites` (holds for general `B, H, Lq`). -/
theorem writes_land_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeCombineWrites L sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes, summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  intro L M₀ sz s i cuts hSafe hL _ _ hpre _ w hw
  have F := launch_pre_facts hL hpre
  rw [summary_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · -- W0: softmax_lse (unpadded_lse = 0)
    intro cid t hgrid
    rw [summary_ntid] at hgrid
    obtain ⟨hcx, _, _, ht⟩ := hgrid
    refine ⟨trivial, ?_⟩
    intro iter hiter hgd layout hlay
    subst hiter
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    obtain ⟨hb_pos, hh_pos, hl_pos, _, hcx4_le⟩ := grid_bounds_of_safe F hSafe hcx
    have hbhlq_31 := hSafe.2.2.2
    obtain ⟨ht1, _, hc_both⟩ := eval_t1_c_both F hSafe.1 hSafe.2.1 he M₀
    have ht0 : evalInt env M₀ t0 = some (if t < 128 ∧ t % 32 = 0 then 1 else 0) :=
      evalInt_tidOnly_of_all t0 (fun u => if u < 128 ∧ u % 32 = 0 then 1 else 0) rfl (by rfl) he.htid ht
    have hgd_ev := evalInt_pbin_and ht0 ht1
    rw [holdsIn_iff_evalInt hgd_ev] at hgd
    have ht_dom : t < 128 ∧ t % 32 = 0 := by split_ifs at hgd <;> omega
    obtain ⟨_, hcx4_32, hcx4_u64, hlq_u64, hh_u64, _, _, _⟩ := eval_cta_size_terms F hSafe he M₀ hcx
    have htdivR_32 : evalInt env M₀ t4 = some ((t / 32 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t4 (fun u => ((u / 32 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    let gRow : ℤ := 4 * (cid.x : ℤ) + (t / 32 : ℕ)
    have hg0 : 0 ≤ gRow := by dsimp only [gRow]; omega
    have hg_lt : gRow < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by dsimp only [gRow]; omega
    have hg_32 : gRow < 2 ^ 32 := by omega
    have hg_63 : gRow < 2 ^ 63 := by omega
    have hw0_row32 : evalInt env M₀ t5 = some gRow := by
      unfold t5; exact evalInt_add32_exact (bas := .s) hcx4_32 htdivR_32 hg0 hg_32
    have hmw_w0 := evalInt_mulWide_u32 hw0_row32 (evalInt_const env M₀ 4) hg0 hg_32 (by decide) (by decide)
    have hp160 := evalInt_env_param he M₀ F.hload_160
    have hw0_addr := evalInt_add64 (bas := .s) hp160 hmw_w0
    have htdivR_u64 : evalInt env M₀ t10 = some ((t / 32 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t10 (fun u => ((u / 32 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hg_ev : evalInt env M₀ t11 = some gRow := by
      unfold t11
      rw [evalInt_add64 (bas := .s) hcx4_u64 htdivR_u64, Int.emod_eq_of_lt hg0 (by omega)]
    have hw0_div : evalInt env M₀ t13 = some (gRow / (sz.Lq : ℤ)) := by
      unfold t13; exact evalInt_div_s64_var hg_ev hlq_u64 hg0 hg_63 hl_pos (by have := F.h_lq.2; omega)
    have hw0_rem : evalInt env M₀ t21 = some (gRow % (sz.Lq : ℤ)) := by
      unfold t21; exact evalInt_rem_s64_var hg_ev hlq_u64 hg0 hg_63 hl_pos (by have := F.h_lq.2; omega)
    have hq0 : 0 ≤ gRow / (sz.Lq : ℤ) := Int.ediv_nonneg hg0 (le_of_lt hl_pos)
    have hq63 : gRow / (sz.Lq : ℤ) < 2 ^ 63 := lt_of_le_of_lt (Int.ediv_le_self _ hg0) hg_63
    have hb_br := evalInt_div_s64_var hw0_div hh_u64 hq0 hq63 hh_pos (by have := F.h_h.2; omega)
    have hh_br := evalInt_rem_s64_var hw0_div hh_u64 hq0 hq63 hh_pos (by have := F.h_h.2; omega)
    obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lse_out_view F hSafe.1 hSafe.2.1 hlay
    obtain ⟨hb_in, hh_in, hi_in, hflat_g⟩ := flat_row_decomp hg0 hg_lt hb_pos hh_pos hl_pos
    let p : ℤ := paramInt L 160 .w64 + gRow * 4
    refine ⟨view, hv1, f_layout, hfl, _,
      indicesAt_3_eq (v := 1) (evalInt_selp_true hc_both hb_br _) (evalInt_selp_true hc_both hh_br _) (evalInt_selp_true hc_both hw0_rem _),
      _, hw0_addr, Nat.zero_lt_one, rfl, Or.inl ?_⟩
    intro k hk
    have hk1 : k < 1 := hk
    obtain rfl : k = 0 := by omega
    simp only [bumpLast, Nat.cast_zero, add_zero]
    refine ⟨(hinSh _ _ _).mpr ⟨hb_in, hh_in, hi_in⟩, ?_⟩
    intro e he_idx
    have hev := heval_e e _ _ _ he_idx
    have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float .fp32)) := by
      convert hev using 3
      dsimp only [p]
      linear_combination -4 * hflat_g
    exact ⟨p, .float .fp32, .w32, hev', rfl, rfl, by simp [Width.bytes, p, gRow], Or.inl (by trivial)⟩
  · -- W1: unpadded_lse != 0 branch (vacuous under unpadded_lse = 0)
    intro cid t hgrid
    rw [summary_ntid] at hgrid
    obtain ⟨_, _, _, ht⟩ := hgrid
    refine ⟨trivial, ?_⟩
    intro iter hiter hgd
    subst hiter
    exfalso
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    obtain ⟨_, hpnot1, _⟩ := eval_t1_c_both F hSafe.1 hSafe.2.1 he M₀
    have ht0 : evalInt env M₀ t0 = some (if t < 128 ∧ t % 32 = 0 then 1 else 0) :=
      evalInt_tidOnly_of_all t0 (fun u => if u < 128 ∧ u % 32 = 0 then 1 else 0) rfl (by rfl) he.htid ht
    have hand1 : evalInt env M₀ (.app2 (.pbin .and) t0 (.app1 .pnot t1)) = some 0 := by
      rw [evalInt_pbin_and ht0 hpnot1]; simp
    exact not_holdsIn_pbin_and_left hand1 hgd
  · -- W2: output.o first bf16x2 pair
    intro cid t hgrid
    rw [summary_ntid] at hgrid
    obtain ⟨hcx, _, _, ht⟩ := hgrid
    refine ⟨trivial, ?_⟩
    intro iter hiter _ layout hlay
    subst hiter
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    obtain ⟨hb_pos, hh_pos, hl_pos, _, hcx4_le⟩ := grid_bounds_of_safe F hSafe hcx
    obtain ⟨_, hw2_b, hw2_i, hw2_h, hw2_d0, _, hw2_addr, _⟩ := eval_w2_w3_common F hSafe he hcx ht
    have hidx_ev := indicesAt_4_eq (v := 0) hw2_b hw2_i hw2_h hw2_d0
    obtain ⟨view, hv0, f_layout, hfl, hinSh, heval_e⟩ := eval_o_view F hlay
    let gRow : ℤ := 4 * (cid.x : ℤ) + (t / 32 : ℕ)
    have hg0 : 0 ≤ gRow := by dsimp only [gRow]; omega
    have hg_lt : gRow < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by dsimp only [gRow]; omega
    obtain ⟨hb_in, hh_in, hi_in, _⟩ := flat_row_decomp hg0 hg_lt hb_pos hh_pos hl_pos
    refine ⟨view, hv0, f_layout, hfl, _, hidx_ev, _, hw2_addr, by decide, rfl, Or.inl ?_⟩
    intro k hk
    have hk2 : k < 2 := hk
    have hd_in : 0 ≤ (((t % 32) * 4 : ℕ) : ℤ) + (k : ℤ) ∧ (((t % 32) * 4 : ℕ) : ℤ) + (k : ℤ) < (sz.D : ℤ) := by
      have := F.h_d; omega
    refine ⟨(hinSh _ _ _ _).mpr ⟨hb_in, hi_in, hh_in, hd_in⟩, ?_⟩
    intro e he_idx
    simp only [bumpLast] at he_idx
    have hev := heval_e e _ _ _ _ he_idx
    refine ⟨_, .float .bf16, .w16, hev, rfl, rfl, ?_, Or.inr ?_⟩
    · apply congrArg (· % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
    · exact o_addr_mod4 F.hp_o.2.2 F.hs_o_b F.hs_o_r F.hs_o_h ⟨(t % 32) * 2, by push_cast; ring⟩
  · -- W3: output.o second bf16x2 pair
    intro cid t hgrid
    rw [summary_ntid] at hgrid
    obtain ⟨hcx, _, _, ht⟩ := hgrid
    refine ⟨trivial, ?_⟩
    intro iter hiter _ layout hlay
    subst hiter
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    obtain ⟨hb_pos, hh_pos, hl_pos, _, hcx4_le⟩ := grid_bounds_of_safe F hSafe hcx
    obtain ⟨_, hw2_b, hw2_i, hw2_h, _, hw3_d0, _, hw3_addr⟩ := eval_w2_w3_common F hSafe he hcx ht
    have hidx_ev := indicesAt_4_eq (v := 0) hw2_b hw2_i hw2_h hw3_d0
    obtain ⟨view, hv0, f_layout, hfl, hinSh, heval_e⟩ := eval_o_view F hlay
    let gRow : ℤ := 4 * (cid.x : ℤ) + (t / 32 : ℕ)
    have hg0 : 0 ≤ gRow := by dsimp only [gRow]; omega
    have hg_lt : gRow < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by dsimp only [gRow]; omega
    obtain ⟨hb_in, hh_in, hi_in, _⟩ := flat_row_decomp hg0 hg_lt hb_pos hh_pos hl_pos
    refine ⟨view, hv0, f_layout, hfl, _, hidx_ev, _, hw3_addr, by decide, rfl, Or.inl ?_⟩
    intro k hk
    have hk2 : k < 2 := hk
    have hd_in : 0 ≤ (((t % 32) * 4 + 2 : ℕ) : ℤ) + (k : ℤ) ∧ (((t % 32) * 4 + 2 : ℕ) : ℤ) + (k : ℤ) < (sz.D : ℤ) := by
      have := F.h_d; omega
    refine ⟨(hinSh _ _ _ _).mpr ⟨hb_in, hi_in, hh_in, hd_in⟩, ?_⟩
    intro e he_idx
    simp only [bumpLast] at he_idx
    have hev := heval_e e _ _ _ _ he_idx
    refine ⟨_, .float .bf16, .w16, hev, rfl, rfl, ?_, Or.inr ?_⟩
    · apply congrArg (· % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
    · exact o_addr_mod4 F.hp_o.2.2 F.hs_o_b F.hs_o_r F.hs_o_h ⟨(t % 32) * 2 + 1, by push_cast; ring⟩

private theorem idx_aligned_1_of_cons {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : Nat}
    {a : SymTerm} {rest : List SymTerm} {idx : List ℤ}
    (h : (ViewElem.mk v (a :: rest)).indicesAt env M₀ = some idx) :
    idx ≠ [] ∧ (1 : ℤ) ∣ idx.getLastD 0 := by
  simp only [ViewElem.indicesAt, List.mapM_cons, Option.bind_eq_bind] at h
  rcases ha : evalInt env M₀ a with _ | va <;> simp [ha] at h
  rcases hr : rest.mapM (evalInt env M₀) with _ | vr <;> simp [hr] at h
  subst h; exact ⟨List.cons_ne_nil _ _, one_dvd _⟩

private theorem idx_aligned_2_of_4 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : Nat}
    {a b c d : SymTerm} {vd : ℤ} {idx : List ℤ}
    (hd : evalInt env M₀ d = some vd) (hdvd : (2 : ℤ) ∣ vd)
    (h : (ViewElem.mk v [a, b, c, d]).indicesAt env M₀ = some idx) :
    idx ≠ [] ∧ (2 : ℤ) ∣ idx.getLastD 0 := by
  simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind] at h
  rcases ha : evalInt env M₀ a with _ | va <;> simp [ha] at h
  rcases hb : evalInt env M₀ b with _ | vb <;> simp [hb] at h
  rcases hc : evalInt env M₀ c with _ | vc <;> simp [hc] at h
  simp only [hd, Option.bind_some, Option.some.injEq] at h
  subst h; exact ⟨List.cons_ne_nil _ _, hdvd⟩

private theorem hasBuffer_false_of_output (L : Launch 𝕜) {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k : Nat} {o} (ho : layout.outputs[k]? = some o) :
    o.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = false := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at sz hlay
  injection hlay with hlay_eq; subst hlay_eq
  rcases k with _ | _ | k
  · injection ho with ho_eq; subst ho_eq; rfl
  · injection ho with ho_eq; subst ho_eq; rfl
  · nomatch ho

private theorem write_pair_elems {w₁ w₂ : WriteEventSummary}
    (hw₁ : w₁ ∈ summary.writes) (hw₂ : w₂ ∈ summary.writes) :
    summary.OneWriterElems (memSpec (𝕜 := 𝕜)) w₁ w₂ := by
  have hw01_align : ∀ w : WriteEventSummary,
      (∃ a b c, w.elem = ViewElem.mk 1 [a, b, c]) →
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) (cid : Dim3) (t iter : Nat) (idx : List ℤ),
        InGrid L summary.ntid cid t → summary.CutValSatisfies L M₀ cuts →
        LoopSummary.InIteration w.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter →
        HoldsIn (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ w.guard →
        w.elem.indicesAt (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ = some idx →
        idx ≠ [] ∧ ((1 : Nat) : ℤ) ∣ idx.getLastD 0 := by
    rintro w ⟨a, b, c, helem⟩ _ M₀ _ _ _ _ idx _ _ _ _ hi
    rw [helem] at hi; exact idx_aligned_1_of_cons hi
  have hw2_align : ∀ w : WriteEventSummary,
      w.loop = none →
      (∃ a b c, w.elem = ViewElem.mk 0 [a, b, c, t125]) →
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) (cid : Dim3) (t iter : Nat) (idx : List ℤ),
        InGrid L summary.ntid cid t → summary.CutValSatisfies L M₀ cuts →
        LoopSummary.InIteration w.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter →
        HoldsIn (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ w.guard →
        w.elem.indicesAt (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ = some idx →
        idx ≠ [] ∧ ((2 : Nat) : ℤ) ∣ idx.getLastD 0 := by
    rintro w hlp ⟨a, b, c, helem⟩ L M₀ cuts cid t iter idx hg _ hit _ hi
    rw [summary_ntid] at hg
    rw [hlp] at hit hi; subst hit
    rw [helem] at hi
    have hd0 : evalInt (withCutVal cuts (threadEnv L cid t)) M₀ t125 = some (((t % 32) * 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t125 (fun u => (((u % 32) * 4 : ℕ) : ℤ)) rfl (by rfl) rfl hg.2.2.2
    exact idx_aligned_2_of_4 hd0 ⟨(t % 32) * 2, by push_cast; ring⟩ hi
  have hw3_align : ∀ w : WriteEventSummary,
      w.loop = none →
      (∃ a b c, w.elem = ViewElem.mk 0 [a, b, c, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t125)]) →
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) (cid : Dim3) (t iter : Nat) (idx : List ℤ),
        InGrid L summary.ntid cid t → summary.CutValSatisfies L M₀ cuts →
        LoopSummary.InIteration w.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter →
        HoldsIn (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ w.guard →
        w.elem.indicesAt (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ = some idx →
        idx ≠ [] ∧ ((2 : Nat) : ℤ) ∣ idx.getLastD 0 := by
    rintro w hlp ⟨a, b, c, helem⟩ L M₀ cuts cid t iter idx hg _ hit _ hi
    rw [summary_ntid] at hg
    rw [hlp] at hit hi; subst hit
    rw [helem] at hi
    have hd0 : evalInt (withCutVal cuts (threadEnv L cid t)) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t125)) = some (((t % 32) * 4 + 2 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t125)) (fun u => (((u % 32) * 4 + 2 : ℕ) : ℤ)) rfl (by rfl) rfl hg.2.2.2
    exact idx_aligned_2_of_4 hd0 ⟨(t % 32) * 2 + 1, by push_cast; ring⟩ hi
  rw [summary_eq] at hw₁ hw₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
  rcases hw₁ with rfl | rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl | rfl
  · exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) (s := 1) (b := 4) rfl rfl rfl rfl
      (hw01_align _ ⟨_, _, _, rfl⟩) (hw01_align _ ⟨_, _, _, rfl⟩)
  · exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) (s := 1) (b := 4) rfl rfl rfl rfl
      (hw01_align _ ⟨_, _, _, rfl⟩) (hw01_align _ ⟨_, _, _, rfl⟩)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hview; nomatch hview
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hview; nomatch hview
  · exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) (s := 1) (b := 4) rfl rfl rfl rfl
      (hw01_align _ ⟨_, _, _, rfl⟩) (hw01_align _ ⟨_, _, _, rfl⟩)
  · exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) (s := 1) (b := 4) rfl rfl rfl rfl
      (hw01_align _ ⟨_, _, _, rfl⟩) (hw01_align _ ⟨_, _, _, rfl⟩)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hview; nomatch hview
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hview; nomatch hview
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hview; nomatch hview
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hview; nomatch hview
  · exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) (s := 2) (b := 4) rfl rfl rfl rfl
      (hw2_align _ rfl ⟨_, _, _, rfl⟩) (hw2_align _ rfl ⟨_, _, _, rfl⟩)
  · exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) (s := 2) (b := 4) rfl rfl rfl rfl
      (hw2_align _ rfl ⟨_, _, _, rfl⟩) (hw3_align _ rfl ⟨_, _, _, rfl⟩)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hview; nomatch hview
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hview; nomatch hview
  · exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) (s := 2) (b := 4) rfl rfl rfl rfl
      (hw3_align _ rfl ⟨_, _, _, rfl⟩) (hw2_align _ rfl ⟨_, _, _, rfl⟩)
  · exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) (s := 2) (b := 4) rfl rfl rfl rfl
      (hw3_align _ rfl ⟨_, _, _, rfl⟩) (hw3_align _ rfl ⟨_, _, _, rfl⟩)

set_option maxHeartbeats 8000000 in
/-- Unconditional `OneWriter` (`summary.OneWriter`): neither output view has a padding buffer
(`hasBuffer = false`), `W0, W1` have `span = 1` on view `1`, and `W2, W3` have even-aligned
`span = 2` runs on view `0`. -/
theorem one_writer : summary.OneWriter (memSpec (𝕜 := 𝕜)) := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout :=
    fun sz => ⟨_, rfl⟩
  refine summary.oneWriter_of_elems (memSpec (𝕜 := 𝕜)) hlayout ?_ ?_
  · intro n₁ n₂ h₁ h₂ _
    exact write_pair_elems (List.getElem_mem h₁) (List.getElem_mem h₂)
  · intro n₁ _ h₁ _ _ L M₀ sz s i cuts _ _ _ _ _ hplaced layout hlay o₁ ho₁ _ _
      cid _ t _ iter₁ _ _ _ hg _ hit₁ _ hg₁ _ _ _ idx₁ hi₁ hpad₁ _ _ _ _
    exfalso
    obtain ⟨_, _, _, hwl⟩ := hplaced
    obtain ⟨-, hland₁⟩ := hwl summary.writes[n₁] (List.getElem_mem h₁) cid t hg
    obtain ⟨o', ho', _, _, idx', hi', _, _, hsp₁, -, hrun₁⟩ := hland₁ iter₁ hit₁ hg₁ layout hlay
    rw [ho₁, Option.some.injEq] at ho'; subst ho'
    rw [hi₁, Option.some.injEq] at hi'; subst hi'
    rcases hrun₁ with hrun₁ | ⟨hbuf₁, -⟩
    · exact hpad₁ 0 hsp₁ (hrun₁ 0 hsp₁).1
    · rw [hasBuffer_false_of_output L hlay ho₁] at hbuf₁; exact Bool.noConfusion hbuf₁

/-! ## 9. `read_events_land` (`lseaccum_reads_land_under_safe` & `read_events_land_under_safe`) -/

private theorem eval_rlse_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineWrites L sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) :
    let gRow : ℤ := 4 * (cid.x : ℤ) + (t % 4 : ℕ)
    0 < (sz.B : ℤ) ∧ 0 < (sz.H : ℤ) ∧ 0 < (sz.Lq : ℤ) ∧
    4 * (cid.x : ℤ) + 4 ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) ∧
    evalInt env M₀ t2 = some (4 * (cid.x : ℤ)) ∧
    evalInt env M₀ t35 = some ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) ∧
    evalInt env M₀ t147 = some gRow ∧
    evalInt env M₀ t148 = some (gRow / (sz.Lq : ℤ)) ∧
    evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t148 t14) = some ((gRow / (sz.Lq : ℤ)) / (sz.H : ℤ)) ∧
    evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t148 t14) = some ((gRow / (sz.Lq : ℤ)) % (sz.H : ℤ)) ∧
    evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t147 t12) = some (gRow % (sz.Lq : ℤ)) := by
  dsimp only
  obtain ⟨hb_pos, hh_pos, hl_pos, _, hcx4_le⟩ := grid_bounds_of_safe F hSafe hcx
  have hbhlq_31 := hSafe.2.2.2
  obtain ⟨ht2, _, hcx4_u64, hlq_u64, hh_u64, _, hbhlq_64, _⟩ := eval_cta_size_terms F hSafe he M₀ hcx
  have htm4_u64 : evalInt env M₀ t143 = some ((t % 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t143 (fun u => ((u % 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  let gRow : ℤ := 4 * (cid.x : ℤ) + (t % 4 : ℕ)
  have hg0 : 0 ≤ gRow := by dsimp only [gRow]; omega
  have hg_63 : gRow < 2 ^ 63 := by dsimp only [gRow]; omega
  have hrlse_g : evalInt env M₀ t147 = some gRow := by
    unfold t147
    rw [evalInt_add64 (bas := .s) hcx4_u64 htm4_u64, Int.emod_eq_of_lt hg0 (by omega)]
  have hrlse_div : evalInt env M₀ t148 = some (gRow / (sz.Lq : ℤ)) := by
    unfold t148; exact evalInt_div_s64_var hrlse_g hlq_u64 hg0 hg_63 hl_pos (by have := F.h_lq.2; omega)
  have hq0 : 0 ≤ gRow / (sz.Lq : ℤ) := Int.ediv_nonneg hg0 (le_of_lt hl_pos)
  have hq63 : gRow / (sz.Lq : ℤ) < 2 ^ 63 := lt_of_le_of_lt (Int.ediv_le_self _ hg0) hg_63
  have hrlse_b := evalInt_div_s64_var hrlse_div hh_u64 hq0 hq63 hh_pos (by have := F.h_h.2; omega)
  have hrlse_h := evalInt_rem_s64_var hrlse_div hh_u64 hq0 hq63 hh_pos (by have := F.h_h.2; omega)
  have hrlse_i := evalInt_rem_s64_var hrlse_g hlq_u64 hg0 hg_63 hl_pos (by have := F.h_lq.2; omega)
  exact ⟨hb_pos, hh_pos, hl_pos, hcx4_le, ht2, hbhlq_64, hrlse_g, hrlse_div, hrlse_b, hrlse_h, hrlse_i⟩

set_option maxHeartbeats 8000000 in
/-- All `softmax_lseaccum` reads (`r.loop = none`) land under `SafeCombineWrites` for general `B, H, Lq`. -/
theorem lseaccum_reads_land_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeCombineWrites L sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ summary.reads, r.loop = none →
        summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts r := by
  intro L M₀ sz s i cuts hSafe hL _ _ hpre _ r hr hlp
  have F := launch_pre_facts hL hpre
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- R_lse[0]
    intro cid t hgrid
    rw [summary_ntid] at hgrid
    obtain ⟨hcx, _, _, ht⟩ := hgrid
    refine ⟨trivial, ?_⟩
    intro iter hiter hgd layout hlay
    subst hiter
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have hbhlq_31 := hSafe.2.2.2
    obtain ⟨hbpos, hhpos, hlqpos, hcx4_le, ht2, hbhlq64, hrlse_g, hrlse_div, hrlse_b, hrlse_h, hrlse_i⟩ :=
      eval_rlse_common F hSafe he hcx ht
    have hp444 : evalInt env M₀ (.var (.param 444 .w32)) = some (sz.Nsplit : ℤ) := by
      rw [← F.h_nsplits]; exact evalInt_env_param he M₀ F.hload_444
    have hp168 := evalInt_env_param he M₀ F.hload_168
    have hN_b := F.hNsplit
    have hs32 : evalInt env M₀ t142 = some ((0 + t / 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t142 (fun u => ((0 + u / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have htm4 : evalInt env M₀ t143 = some ((t % 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t143 (fun u => ((u % 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hsp_s := evalInt_setp_s32 (c := .ge) hs32 hp444
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : ((0 + t / 4 : ℕ) : ℤ) < 2147483648),
      toSigned_w32_of_lt (by omega : (sz.Nsplit : ℤ) < 2147483648)] at hsp_s
    have hsub_r := evalInt_sub64_mod (bas := .s) hbhlq64 ht2
    have hdiff_nn : 0 ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) := by omega
    have hdiff_lt : (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) < 2 ^ 63 := by omega
    rw [Int.emod_eq_of_lt hdiff_nn (by omega)] at hsub_r
    have hoob : evalInt env M₀ t144 =
        some (if (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) ≤ (t % 4 : ℕ) then 1 else 0) := by
      unfold t144
      rw [evalInt_setp_s64 (c := .le) hsub_r htm4]
      simp only [Cmp.eval, decide_eq_true_eq, toSigned_w64_of_lt hdiff_lt,
        toSigned_w64_of_lt (by omega : ((t % 4 : ℕ) : ℤ) < 9223372036854775808)]
    have hor_ev := evalInt_pbin_or hsp_s hoob
    have hgd_ev := evalInt_pnot hor_ev
    rw [holdsIn_iff_evalInt hgd_ev] at hgd
    have hs_lt : 0 + t / 4 < sz.Nsplit := by split_ifs at hgd <;> omega
    have hrow_lt : 4 * (cid.x : ℤ) + (t % 4 : ℕ) < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by split_ifs at hgd <;> omega
    have hs64 : evalInt env M₀ t146 = some ((0 + t / 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t146 (fun u => ((0 + u / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hadd_r1 : evalInt env M₀ t145 = some ((4 * (cid.x : ℤ) + (t % 4 : ℕ)) % 2 ^ 64) := by
      unfold t145; exact evalInt_add64 (bas := .s) ht2 htm4
    have hmul_s := evalInt_mulLo64 (bas := .s) hs64 hbhlq64
    have hadd_r2 := evalInt_add64 (bas := .s) hadd_r1 hmul_s
    have hshl_r := evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) hadd_r2
    have haddr_ev := evalInt_add64 (bas := .s) hp168 hshl_r
    simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left, Nat.reducePow] at haddr_ev
    have hb_idx_ev : evalInt env M₀ (t149) = some (((4 * (cid.x : ℤ) + (t % 4 : ℕ)) / (sz.Lq : ℤ)) / (sz.H : ℤ)) := by
      unfold t149; exact hrlse_b
    have hh_idx_ev : evalInt env M₀ (t150) = some (((4 * (cid.x : ℤ) + (t % 4 : ℕ)) / (sz.Lq : ℤ)) % (sz.H : ℤ)) := by
      unfold t150; exact hrlse_h
    have hi_idx_ev : evalInt env M₀ (t151) = some ((4 * (cid.x : ℤ) + (t % 4 : ℕ)) % (sz.Lq : ℤ)) := by
      unfold t151; exact hrlse_i
    have hidx_ev := indicesAt_4_eq (v := 1) hs64 hb_idx_ev hh_idx_ev hi_idx_ev
    obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lseaccum_view F hlay
    let gRow : ℤ := 4 * (cid.x : ℤ) + (t % 4 : ℕ)
    have hg0 : 0 ≤ gRow := by dsimp only [gRow]; omega
    obtain ⟨hb_in, hh_in, hi_in, hflat_g⟩ := flat_row_decomp hg0 hrow_lt hbpos hhpos hlqpos
    let p : ℤ := paramInt L 168 .w64 + (((0 + t / 4 : ℕ) : ℤ) * ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) + gRow) * 4
    have haddr_p := haddr_ev.trans (by
      apply congrArg some; apply congrArg (· % 2 ^ 64); dsimp only [p, gRow]; ring :
      _ = some (p % 2 ^ 64))
    refine ⟨view, hv1, f_layout, hfl, _, hidx_ev, _, haddr_p, Nat.zero_lt_one, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [bumpLast, Nat.cast_zero, add_zero]
    refine ⟨Or.inr ((hinSh _ _ _ _).mpr ⟨⟨Nat.cast_nonneg _, by exact_mod_cast hs_lt⟩, hb_in, hh_in, hi_in⟩), ?_⟩
    intro e he_idx
    have hev := heval_e e _ _ _ _ he_idx
    have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float .fp32)) := by
      convert hev using 3
      dsimp only [p, gRow]
      linear_combination -4 * hflat_g
    exact ⟨p, .float .fp32, .w32, hev', rfl, rfl, by simp [Width.bytes, p], Or.inl (by trivial)⟩
  · -- R_lse[1]
    intro cid t hgrid
    rw [summary_ntid] at hgrid
    obtain ⟨hcx, _, _, ht⟩ := hgrid
    refine ⟨trivial, ?_⟩
    intro iter hiter hgd layout hlay
    subst hiter
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have hbhlq_31 := hSafe.2.2.2
    obtain ⟨hbpos, hhpos, hlqpos, hcx4_le, ht2, hbhlq64, hrlse_g, hrlse_div, hrlse_b, hrlse_h, hrlse_i⟩ :=
      eval_rlse_common F hSafe he hcx ht
    have hp444 : evalInt env M₀ (.var (.param 444 .w32)) = some (sz.Nsplit : ℤ) := by
      rw [← F.h_nsplits]; exact evalInt_env_param he M₀ F.hload_444
    have hp168 := evalInt_env_param he M₀ F.hload_168
    have hN_b := F.hNsplit
    have hs32 : evalInt env M₀ t152 = some ((32 + t / 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t152 (fun u => ((32 + u / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have htm4 : evalInt env M₀ t143 = some ((t % 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t143 (fun u => ((u % 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hsp_s := evalInt_setp_s32 (c := .ge) hs32 hp444
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : ((32 + t / 4 : ℕ) : ℤ) < 2147483648),
      toSigned_w32_of_lt (by omega : (sz.Nsplit : ℤ) < 2147483648)] at hsp_s
    have hsub_r := evalInt_sub64_mod (bas := .s) hbhlq64 ht2
    have hdiff_nn : 0 ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) := by omega
    have hdiff_lt : (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) < 2 ^ 63 := by omega
    rw [Int.emod_eq_of_lt hdiff_nn (by omega)] at hsub_r
    have hoob : evalInt env M₀ t144 =
        some (if (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) ≤ (t % 4 : ℕ) then 1 else 0) := by
      unfold t144
      rw [evalInt_setp_s64 (c := .le) hsub_r htm4]
      simp only [Cmp.eval, decide_eq_true_eq, toSigned_w64_of_lt hdiff_lt,
        toSigned_w64_of_lt (by omega : ((t % 4 : ℕ) : ℤ) < 9223372036854775808)]
    have hor_ev := evalInt_pbin_or hsp_s hoob
    have hgd_ev := evalInt_pnot hor_ev
    rw [holdsIn_iff_evalInt hgd_ev] at hgd
    have hs_lt : 32 + t / 4 < sz.Nsplit := by split_ifs at hgd <;> omega
    have hrow_lt : 4 * (cid.x : ℤ) + (t % 4 : ℕ) < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by split_ifs at hgd <;> omega
    have hs64 : evalInt env M₀ t153 = some ((32 + t / 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t153 (fun u => ((32 + u / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hadd_r1 : evalInt env M₀ t145 = some ((4 * (cid.x : ℤ) + (t % 4 : ℕ)) % 2 ^ 64) := by
      unfold t145; exact evalInt_add64 (bas := .s) ht2 htm4
    have hmul_s := evalInt_mulLo64 (bas := .s) hs64 hbhlq64
    have hadd_r2 := evalInt_add64 (bas := .s) hadd_r1 hmul_s
    have hshl_r := evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) hadd_r2
    have haddr_ev := evalInt_add64 (bas := .s) hp168 hshl_r
    simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left, Nat.reducePow] at haddr_ev
    have hb_idx_ev : evalInt env M₀ (t149) = some (((4 * (cid.x : ℤ) + (t % 4 : ℕ)) / (sz.Lq : ℤ)) / (sz.H : ℤ)) := by
      unfold t149; exact hrlse_b
    have hh_idx_ev : evalInt env M₀ (t150) = some (((4 * (cid.x : ℤ) + (t % 4 : ℕ)) / (sz.Lq : ℤ)) % (sz.H : ℤ)) := by
      unfold t150; exact hrlse_h
    have hi_idx_ev : evalInt env M₀ (t151) = some ((4 * (cid.x : ℤ) + (t % 4 : ℕ)) % (sz.Lq : ℤ)) := by
      unfold t151; exact hrlse_i
    have hidx_ev := indicesAt_4_eq (v := 1) hs64 hb_idx_ev hh_idx_ev hi_idx_ev
    obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lseaccum_view F hlay
    let gRow : ℤ := 4 * (cid.x : ℤ) + (t % 4 : ℕ)
    have hg0 : 0 ≤ gRow := by dsimp only [gRow]; omega
    obtain ⟨hb_in, hh_in, hi_in, hflat_g⟩ := flat_row_decomp hg0 hrow_lt hbpos hhpos hlqpos
    let p : ℤ := paramInt L 168 .w64 + (((32 + t / 4 : ℕ) : ℤ) * ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) + gRow) * 4
    have haddr_p := haddr_ev.trans (by
      apply congrArg some; apply congrArg (· % 2 ^ 64); dsimp only [p, gRow]; ring :
      _ = some (p % 2 ^ 64))
    refine ⟨view, hv1, f_layout, hfl, _, hidx_ev, _, haddr_p, Nat.zero_lt_one, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [bumpLast, Nat.cast_zero, add_zero]
    refine ⟨Or.inr ((hinSh _ _ _ _).mpr ⟨⟨Nat.cast_nonneg _, by exact_mod_cast hs_lt⟩, hb_in, hh_in, hi_in⟩), ?_⟩
    intro e he_idx
    have hev := heval_e e _ _ _ _ he_idx
    have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float .fp32)) := by
      convert hev using 3
      dsimp only [p, gRow]
      linear_combination -4 * hflat_g
    exact ⟨p, .float .fp32, .w32, hev', rfl, rfl, by simp [Width.bytes, p], Or.inl (by trivial)⟩
  · -- R_lse[2]
    intro cid t hgrid
    rw [summary_ntid] at hgrid
    obtain ⟨hcx, _, _, ht⟩ := hgrid
    refine ⟨trivial, ?_⟩
    intro iter hiter hgd layout hlay
    subst hiter
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have hbhlq_31 := hSafe.2.2.2
    obtain ⟨hbpos, hhpos, hlqpos, hcx4_le, ht2, hbhlq64, hrlse_g, hrlse_div, hrlse_b, hrlse_h, hrlse_i⟩ :=
      eval_rlse_common F hSafe he hcx ht
    have hp444 : evalInt env M₀ (.var (.param 444 .w32)) = some (sz.Nsplit : ℤ) := by
      rw [← F.h_nsplits]; exact evalInt_env_param he M₀ F.hload_444
    have hp168 := evalInt_env_param he M₀ F.hload_168
    have hN_b := F.hNsplit
    have hs32 : evalInt env M₀ t154 = some ((64 + t / 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t154 (fun u => ((64 + u / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have htm4 : evalInt env M₀ t143 = some ((t % 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t143 (fun u => ((u % 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hsp_s := evalInt_setp_s32 (c := .ge) hs32 hp444
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : ((64 + t / 4 : ℕ) : ℤ) < 2147483648),
      toSigned_w32_of_lt (by omega : (sz.Nsplit : ℤ) < 2147483648)] at hsp_s
    have hsub_r := evalInt_sub64_mod (bas := .s) hbhlq64 ht2
    have hdiff_nn : 0 ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) := by omega
    have hdiff_lt : (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) < 2 ^ 63 := by omega
    rw [Int.emod_eq_of_lt hdiff_nn (by omega)] at hsub_r
    have hoob : evalInt env M₀ t144 =
        some (if (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) ≤ (t % 4 : ℕ) then 1 else 0) := by
      unfold t144
      rw [evalInt_setp_s64 (c := .le) hsub_r htm4]
      simp only [Cmp.eval, decide_eq_true_eq, toSigned_w64_of_lt hdiff_lt,
        toSigned_w64_of_lt (by omega : ((t % 4 : ℕ) : ℤ) < 9223372036854775808)]
    have hor_ev := evalInt_pbin_or hsp_s hoob
    have hgd_ev := evalInt_pnot hor_ev
    rw [holdsIn_iff_evalInt hgd_ev] at hgd
    have hs_lt : 64 + t / 4 < sz.Nsplit := by split_ifs at hgd <;> omega
    have hrow_lt : 4 * (cid.x : ℤ) + (t % 4 : ℕ) < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by split_ifs at hgd <;> omega
    have hs64 : evalInt env M₀ t155 = some ((64 + t / 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t155 (fun u => ((64 + u / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hadd_r1 : evalInt env M₀ t145 = some ((4 * (cid.x : ℤ) + (t % 4 : ℕ)) % 2 ^ 64) := by
      unfold t145; exact evalInt_add64 (bas := .s) ht2 htm4
    have hmul_s := evalInt_mulLo64 (bas := .s) hs64 hbhlq64
    have hadd_r2 := evalInt_add64 (bas := .s) hadd_r1 hmul_s
    have hshl_r := evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) hadd_r2
    have haddr_ev := evalInt_add64 (bas := .s) hp168 hshl_r
    simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left, Nat.reducePow] at haddr_ev
    have hb_idx_ev : evalInt env M₀ (t149) = some (((4 * (cid.x : ℤ) + (t % 4 : ℕ)) / (sz.Lq : ℤ)) / (sz.H : ℤ)) := by
      unfold t149; exact hrlse_b
    have hh_idx_ev : evalInt env M₀ (t150) = some (((4 * (cid.x : ℤ) + (t % 4 : ℕ)) / (sz.Lq : ℤ)) % (sz.H : ℤ)) := by
      unfold t150; exact hrlse_h
    have hi_idx_ev : evalInt env M₀ (t151) = some ((4 * (cid.x : ℤ) + (t % 4 : ℕ)) % (sz.Lq : ℤ)) := by
      unfold t151; exact hrlse_i
    have hidx_ev := indicesAt_4_eq (v := 1) hs64 hb_idx_ev hh_idx_ev hi_idx_ev
    obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lseaccum_view F hlay
    let gRow : ℤ := 4 * (cid.x : ℤ) + (t % 4 : ℕ)
    have hg0 : 0 ≤ gRow := by dsimp only [gRow]; omega
    obtain ⟨hb_in, hh_in, hi_in, hflat_g⟩ := flat_row_decomp hg0 hrow_lt hbpos hhpos hlqpos
    let p : ℤ := paramInt L 168 .w64 + (((64 + t / 4 : ℕ) : ℤ) * ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) + gRow) * 4
    have haddr_p := haddr_ev.trans (by
      apply congrArg some; apply congrArg (· % 2 ^ 64); dsimp only [p, gRow]; ring :
      _ = some (p % 2 ^ 64))
    refine ⟨view, hv1, f_layout, hfl, _, hidx_ev, _, haddr_p, Nat.zero_lt_one, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [bumpLast, Nat.cast_zero, add_zero]
    refine ⟨Or.inr ((hinSh _ _ _ _).mpr ⟨⟨Nat.cast_nonneg _, by exact_mod_cast hs_lt⟩, hb_in, hh_in, hi_in⟩), ?_⟩
    intro e he_idx
    have hev := heval_e e _ _ _ _ he_idx
    have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float .fp32)) := by
      convert hev using 3
      dsimp only [p, gRow]
      linear_combination -4 * hflat_g
    exact ⟨p, .float .fp32, .w32, hev', rfl, rfl, by simp [Width.bytes, p], Or.inl (by trivial)⟩
  · -- R_lse[3]
    intro cid t hgrid
    rw [summary_ntid] at hgrid
    obtain ⟨hcx, _, _, ht⟩ := hgrid
    refine ⟨trivial, ?_⟩
    intro iter hiter hgd layout hlay
    subst hiter
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have hbhlq_31 := hSafe.2.2.2
    obtain ⟨hbpos, hhpos, hlqpos, hcx4_le, ht2, hbhlq64, hrlse_g, hrlse_div, hrlse_b, hrlse_h, hrlse_i⟩ :=
      eval_rlse_common F hSafe he hcx ht
    have hp444 : evalInt env M₀ (.var (.param 444 .w32)) = some (sz.Nsplit : ℤ) := by
      rw [← F.h_nsplits]; exact evalInt_env_param he M₀ F.hload_444
    have hp168 := evalInt_env_param he M₀ F.hload_168
    have hN_b := F.hNsplit
    have hs32 : evalInt env M₀ t156 = some ((96 + t / 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t156 (fun u => ((96 + u / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have htm4 : evalInt env M₀ t143 = some ((t % 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t143 (fun u => ((u % 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hsp_s := evalInt_setp_s32 (c := .ge) hs32 hp444
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : ((96 + t / 4 : ℕ) : ℤ) < 2147483648),
      toSigned_w32_of_lt (by omega : (sz.Nsplit : ℤ) < 2147483648)] at hsp_s
    have hsub_r := evalInt_sub64_mod (bas := .s) hbhlq64 ht2
    have hdiff_nn : 0 ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) := by omega
    have hdiff_lt : (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) < 2 ^ 63 := by omega
    rw [Int.emod_eq_of_lt hdiff_nn (by omega)] at hsub_r
    have hoob : evalInt env M₀ t144 =
        some (if (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) - 4 * (cid.x : ℤ) ≤ (t % 4 : ℕ) then 1 else 0) := by
      unfold t144
      rw [evalInt_setp_s64 (c := .le) hsub_r htm4]
      simp only [Cmp.eval, decide_eq_true_eq, toSigned_w64_of_lt hdiff_lt,
        toSigned_w64_of_lt (by omega : ((t % 4 : ℕ) : ℤ) < 9223372036854775808)]
    have hor_ev := evalInt_pbin_or hsp_s hoob
    have hgd_ev := evalInt_pnot hor_ev
    rw [holdsIn_iff_evalInt hgd_ev] at hgd
    have hs_lt : 96 + t / 4 < sz.Nsplit := by split_ifs at hgd <;> omega
    have hrow_lt : 4 * (cid.x : ℤ) + (t % 4 : ℕ) < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by split_ifs at hgd <;> omega
    have hs64 : evalInt env M₀ t157 = some ((96 + t / 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all t157 (fun u => ((96 + u / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hadd_r1 : evalInt env M₀ t145 = some ((4 * (cid.x : ℤ) + (t % 4 : ℕ)) % 2 ^ 64) := by
      unfold t145; exact evalInt_add64 (bas := .s) ht2 htm4
    have hmul_s := evalInt_mulLo64 (bas := .s) hs64 hbhlq64
    have hadd_r2 := evalInt_add64 (bas := .s) hadd_r1 hmul_s
    have hshl_r := evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) hadd_r2
    have haddr_ev := evalInt_add64 (bas := .s) hp168 hshl_r
    simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left, Nat.reducePow] at haddr_ev
    have hb_idx_ev : evalInt env M₀ (t149) = some (((4 * (cid.x : ℤ) + (t % 4 : ℕ)) / (sz.Lq : ℤ)) / (sz.H : ℤ)) := by
      unfold t149; exact hrlse_b
    have hh_idx_ev : evalInt env M₀ (t150) = some (((4 * (cid.x : ℤ) + (t % 4 : ℕ)) / (sz.Lq : ℤ)) % (sz.H : ℤ)) := by
      unfold t150; exact hrlse_h
    have hi_idx_ev : evalInt env M₀ (t151) = some ((4 * (cid.x : ℤ) + (t % 4 : ℕ)) % (sz.Lq : ℤ)) := by
      unfold t151; exact hrlse_i
    have hidx_ev := indicesAt_4_eq (v := 1) hs64 hb_idx_ev hh_idx_ev hi_idx_ev
    obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lseaccum_view F hlay
    let gRow : ℤ := 4 * (cid.x : ℤ) + (t % 4 : ℕ)
    have hg0 : 0 ≤ gRow := by dsimp only [gRow]; omega
    obtain ⟨hb_in, hh_in, hi_in, hflat_g⟩ := flat_row_decomp hg0 hrow_lt hbpos hhpos hlqpos
    let p : ℤ := paramInt L 168 .w64 + (((96 + t / 4 : ℕ) : ℤ) * ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) + gRow) * 4
    have haddr_p := haddr_ev.trans (by
      apply congrArg some; apply congrArg (· % 2 ^ 64); dsimp only [p, gRow]; ring :
      _ = some (p % 2 ^ 64))
    refine ⟨view, hv1, f_layout, hfl, _, hidx_ev, _, haddr_p, Nat.zero_lt_one, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [bumpLast, Nat.cast_zero, add_zero]
    refine ⟨Or.inr ((hinSh _ _ _ _).mpr ⟨⟨Nat.cast_nonneg _, by exact_mod_cast hs_lt⟩, hb_in, hh_in, hi_in⟩), ?_⟩
    intro e he_idx
    have hev := heval_e e _ _ _ _ he_idx
    have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float .fp32)) := by
      convert hev using 3
      dsimp only [p, gRow]
      linear_combination -4 * hflat_g
    exact ⟨p, .float .fp32, .w32, hev', rfl, rfl, by simp [Width.bytes, p], Or.inl (by trivial)⟩
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp
  · nomatch hlp

private theorem eval_nsplit_preds {L : Launch 𝕜} (M₀ : Mem 𝕜) {sz : Sizes}
    (F : PreFacts L sz) {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) :
    evalInt env M₀ t158 = some 1 ∧
    evalInt env M₀ t159 = some (if sz.Nsplit < 4 then 1 else 0) ∧
    evalInt env M₀ t160 = some (if sz.Nsplit < 4 then 0 else 1) ∧
    evalInt env M₀ t197 = some ((sz.Nsplit % 4 : ℕ) : ℤ) ∧
    evalInt env M₀ t198 = some (if sz.Nsplit % 4 = 0 then 0 else 1) := by
  have hN := F.hNsplit
  have hp444 : evalInt env M₀ (.var (.param 444 .w32)) = some (sz.Nsplit : ℤ) := by
    rw [← F.h_nsplits]; exact evalInt_env_param he M₀ F.hload_444
  have hge1 : evalInt env M₀ t158 = some 1 := by
    unfold t158
    have hlt := evalInt_setp_s32 (c := .lt) hp444 (evalInt_const env M₀ 1)
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : (sz.Nsplit : ℤ) < 2147483648),
      show toSigned .w32 1 = 1 by decide, show ¬ ((sz.Nsplit : ℤ) < 1) by omega, ↓reduceIte] at hlt
    rw [evalInt_pnot hlt]; decide
  have hlt4 : evalInt env M₀ t159 = some (if sz.Nsplit < 4 then 1 else 0) := by
    unfold t159
    have h := evalInt_setp_u32 (c := .lt) hp444 (evalInt_const env M₀ 4)
    simp only [Cmp.eval, decide_eq_true_eq] at h
    rw [h]; apply congrArg some; split_ifs <;> omega
  have hme : evalInt env M₀ t160 = some (if sz.Nsplit < 4 then 0 else 1) := by
    unfold t160
    have hpn := evalInt_pnot hlt4
    rw [evalInt_pbin_and hge1 hpn]
    apply congrArg some; split_ifs <;> omega
  have hand3 : evalInt env M₀ t197 = some ((sz.Nsplit % 4 : ℕ) : ℤ) := by
    unfold t197
    have ha := evalInt_and_b32 3 hp444 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 3 by decide, nat_and_3_of_le128 sz.Nsplit (by omega)] at ha
    exact ha
  have hre : evalInt env M₀ t198 = some (if sz.Nsplit % 4 = 0 then 0 else 1) := by
    unfold t198
    have heq0 := evalInt_setp_s32 (c := .eq) hand3 (evalInt_const env M₀ 0)
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : ((sz.Nsplit % 4 : ℕ) : ℤ) < 2147483648),
      show toSigned .w32 0 = 0 by decide] at heq0
    have hpn := evalInt_pnot heq0
    rw [evalInt_pbin_and hge1 hpn]
    apply congrArg some; split_ifs <;> omega
  exact ⟨hge1, hlt4, hme, hand3, hre⟩

private theorem eval_main_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (cuts : CutVal) (cid : Dim3) (t : Nat) :
    (¬ sz.Nsplit < 4 → evalInt (cutThreadEnv cuts L cid t) M₀ t172 = some ((sz.Nsplit / 4 : ℕ) : ℤ)) ∧
    LoopSummary.TripsCounted (some readOaccumMainLoop) (cutThreadEnv cuts L cid t) M₀ := by
  let tenv := cutThreadEnv cuts L cid t
  have he : EnvAgrees L cid t tenv := envAgrees_cutThreadEnv cuts L cid t
  have hN := F.hNsplit
  have hp444 : evalInt tenv M₀ (.var (.param 444 .w32)) = some (sz.Nsplit : ℤ) := by
    rw [← F.h_nsplits]; exact evalInt_env_param he M₀ F.hload_444
  have hge4_facts : ¬ sz.Nsplit < 4 →
      evalInt tenv M₀ t169 = some (((sz.Nsplit / 4) * 4 : ℕ) : ℤ) ∧
      evalInt tenv M₀ t170 = some ((((sz.Nsplit / 4) * 4 : ℕ) : ℤ) - 4) ∧
      evalInt tenv M₀ t171 = some (((sz.Nsplit / 4 : ℕ) : ℤ) - 1) ∧
      evalInt tenv M₀ t172 = some ((sz.Nsplit / 4 : ℕ) : ℤ) := by
    intro hge4
    have hand := evalInt_and_b32 2147483644 hp444 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (2147483644 : ℤ).toNat = 2147483644 by decide,
      nat_and_2147483644_of_le128 sz.Nsplit (by omega)] at hand
    have ha4 : evalInt tenv M₀ t169 = some (((sz.Nsplit / 4) * 4 : ℕ) : ℤ) := by
      unfold t169; exact evalInt_cvt_u32_64 (sd := true) hand (Nat.cast_nonneg _) (by omega)
    have hsub4 : evalInt tenv M₀ t170 = some ((((sz.Nsplit / 4) * 4 : ℕ) : ℤ) - 4) := by
      unfold t170
      rw [evalInt_sub64_mod (bas := .s) ha4 (evalInt_const tenv M₀ 4), Int.emod_eq_of_lt (by omega) (by omega)]
    have hdiv4 : evalInt tenv M₀ t171 = some (((sz.Nsplit / 4 : ℕ) : ℤ) - 1) := by
      unfold t171
      rw [evalInt_div_s64_var hsub4 (evalInt_const tenv M₀ 4) (by omega) (by omega) (by decide) (by decide)]
      congr 1; omega
    have htr : evalInt tenv M₀ t172 = some ((sz.Nsplit / 4 : ℕ) : ℤ) := by
      unfold t172
      rw [evalInt_add64 (bas := .s) hdiv4 (evalInt_const tenv M₀ 1),
          show ((sz.Nsplit / 4 : ℕ) : ℤ) - 1 + 1 = ((sz.Nsplit / 4 : ℕ) : ℤ) by ring,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
    exact ⟨ha4, hsub4, hdiv4, htr⟩
  refine ⟨fun h => (hge4_facts h).2.2.2, ?_⟩
  dsimp only [readOaccumMainLoop, LoopSummary.TripsCounted]
  intro hentry
  have hme := (eval_nsplit_preds M₀ F he).2.2.1
  rw [holdsIn_iff_evalInt hme] at hentry
  have hge4 : ¬ sz.Nsplit < 4 := by split_ifs at hentry <;> omega
  obtain ⟨ha4, hsub4, hdiv4, _⟩ := hge4_facts hge4
  unfold t173
  have hle1 := evalInt_setp_s64 (c := .le) (evalInt_const tenv M₀ 4) ha4
  simp only [Cmp.eval, decide_eq_true_eq, show toSigned .w64 4 = 4 by decide,
    toSigned_w64_of_lt (by omega : (((sz.Nsplit / 4) * 4 : ℕ) : ℤ) < 2 ^ 63),
    show (4 : ℤ) ≤ (((sz.Nsplit / 4) * 4 : ℕ) : ℤ) by omega, ↓reduceIte] at hle1
  have hrem := evalInt_rem_s64_var hsub4 (evalInt_const tenv M₀ 4) (by omega) (by omega) (by decide) (by decide)
  rw [show ((((sz.Nsplit / 4) * 4 : ℕ) : ℤ) - 4) % 4 = 0 by omega] at hrem
  have heq0 := evalInt_setp_s64 (c := .eq) hrem (evalInt_const tenv M₀ 0)
  simp only [Cmp.eval, decide_eq_true_eq, show toSigned .w64 0 = 0 by decide, ↓reduceIte] at heq0
  have hand1 := evalInt_pbin_and hle1 heq0
  have hm4 := evalInt_mulLo64 (bas := .s) (evalInt_const tenv M₀ 4) hdiv4
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm4
  have ha_ub := evalInt_add64 (bas := .s) (evalInt_const tenv M₀ 4) hm4
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at ha_ub
  have hle2 := evalInt_setp_s64 (c := .le) ha_ub (evalInt_const tenv M₀ 4294967295)
  simp only [Cmp.eval, decide_eq_true_eq,
    toSigned_w64_of_lt (by omega : 4 + 4 * (((sz.Nsplit / 4 : ℕ) : ℤ) - 1) < 2 ^ 63),
    show toSigned .w64 4294967295 = 4294967295 by decide,
    show 4 + 4 * (((sz.Nsplit / 4 : ℕ) : ℤ) - 1) ≤ 4294967295 by omega, ↓reduceIte] at hle2
  have hall := evalInt_pbin_and hand1 hle2
  rw [holdsIn_iff_evalInt hall]; decide

private theorem eval_rem_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (cuts : CutVal) (cid : Dim3) (t : Nat) :
    (sz.Nsplit % 4 ≠ 0 → evalInt (cutThreadEnv cuts L cid t) M₀ t203 = some ((sz.Nsplit % 4 : ℕ) : ℤ)) ∧
    LoopSummary.TripsCounted (some readOaccumRemLoop) (cutThreadEnv cuts L cid t) M₀ := by
  let tenv := cutThreadEnv cuts L cid t
  have he : EnvAgrees L cid t tenv := envAgrees_cutThreadEnv cuts L cid t
  have hN := F.hNsplit
  obtain ⟨_, _, _, hand3, hre⟩ := eval_nsplit_preds M₀ F he
  have hne0_facts : sz.Nsplit % 4 ≠ 0 →
      evalInt tenv M₀ t201 = some ((sz.Nsplit % 4 : ℕ) : ℤ) ∧
      evalInt tenv M₀ t202 = some (((sz.Nsplit % 4 : ℕ) : ℤ) - 1) ∧
      evalInt tenv M₀ t203 = some ((sz.Nsplit % 4 : ℕ) : ℤ) := by
    intro hne0
    have ha3 : evalInt tenv M₀ t201 = some ((sz.Nsplit % 4 : ℕ) : ℤ) := by
      unfold t201; exact evalInt_cvt_u32_64 (sd := true) hand3 (Nat.cast_nonneg _) (by omega)
    have hsub1 : evalInt tenv M₀ t202 = some (((sz.Nsplit % 4 : ℕ) : ℤ) - 1) := by
      unfold t202
      rw [evalInt_sub64_mod (bas := .s) ha3 (evalInt_const tenv M₀ 1), Int.emod_eq_of_lt (by omega) (by omega)]
    have htr : evalInt tenv M₀ t203 = some ((sz.Nsplit % 4 : ℕ) : ℤ) := by
      unfold t203
      rw [evalInt_add64 (bas := .s) hsub1 (evalInt_const tenv M₀ 1),
          show ((sz.Nsplit % 4 : ℕ) : ℤ) - 1 + 1 = ((sz.Nsplit % 4 : ℕ) : ℤ) by ring,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
    exact ⟨ha3, hsub1, htr⟩
  refine ⟨fun h => (hne0_facts h).2.2, ?_⟩
  dsimp only [readOaccumRemLoop, LoopSummary.TripsCounted]
  intro hentry
  rw [holdsIn_iff_evalInt hre] at hentry
  have hne0 : sz.Nsplit % 4 ≠ 0 := by split_ifs at hentry <;> omega
  obtain ⟨ha3, hsub1, _⟩ := hne0_facts hne0
  unfold t204
  have hle1 := evalInt_setp_s64 (c := .le) (evalInt_const tenv M₀ 1) ha3
  simp only [Cmp.eval, decide_eq_true_eq, show toSigned .w64 1 = 1 by decide,
    toSigned_w64_of_lt (by omega : ((sz.Nsplit % 4 : ℕ) : ℤ) < 2 ^ 63),
    show (1 : ℤ) ≤ ((sz.Nsplit % 4 : ℕ) : ℤ) by omega, ↓reduceIte] at hle1
  have hrem := evalInt_rem_s64_var hsub1 (evalInt_const tenv M₀ 1) (by omega) (by omega) (by decide) (by decide)
  rw [Int.emod_one] at hrem
  have heq0 := evalInt_setp_s64 (c := .eq) hrem (evalInt_const tenv M₀ 0)
  simp only [Cmp.eval, decide_eq_true_eq, show toSigned .w64 0 = 0 by decide, ↓reduceIte] at heq0
  have hand1 := evalInt_pbin_and hle1 heq0
  have hm1 := evalInt_mulLo64 (bas := .s) (evalInt_const tenv M₀ 1) hsub1
  rw [one_mul, Int.emod_eq_of_lt (by omega) (by omega)] at hm1
  have ha_ub := evalInt_add64 (bas := .s) (evalInt_const tenv M₀ 1) hm1
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at ha_ub
  have hle2 := evalInt_setp_s64 (c := .le) ha_ub (evalInt_const tenv M₀ 4294967295)
  simp only [Cmp.eval, decide_eq_true_eq,
    toSigned_w64_of_lt (by omega : 1 + (((sz.Nsplit % 4 : ℕ) : ℤ) - 1) < 2 ^ 63),
    show toSigned .w64 4294967295 = 4294967295 by decide,
    show 1 + (((sz.Nsplit % 4 : ℕ) : ℤ) - 1) ≤ 4294967295 by omega, ↓reduceIte] at hle2
  have hall := evalInt_pbin_and hand1 hle2
  rw [holdsIn_iff_evalInt hall]; decide

private theorem eval_oaccum_base_and_lins {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) :
    sz.B = 1 ∧ sz.H = 1 ∧ 0 ≤ 4 * (cid.x : ℤ) + (t / 32 : ℕ) ∧ 4 * (cid.x : ℤ) + (t / 32 : ℕ) < (sz.Lq : ℤ) ∧
    evalInt env M₀ t165 =
      some ((paramInt L 120 .w64 + ((4 * (cid.x : ℤ) + (t / 32 : ℕ)) * 128 + ((t % 32) * 4 : ℕ)) * 4) % 2 ^ 64) ∧
    evalInt env M₀ t166 = some ((sz.Lq : ℤ) * 128) ∧
    evalInt env M₀ t190 = some ((sz.Lq : ℤ) * 128 * 4) ∧
    evalInt env M₀ t167 = some ((sz.Lq : ℤ) * 128 * 16) ∧
    evalInt env M₀ t178 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ)) ∧
    evalInt env M₀ t181 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ) + 1) ∧
    evalInt env M₀ t184 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ) + 2) ∧
    evalInt env M₀ t187 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ) + 3) := by
  obtain ⟨hb_pos, hh_pos, hl_pos, _, hcx4_le⟩ := grid_bounds_of_safe F hSafe.1 hcx
  have hb_eq1 : sz.B = 1 := by have := hSafe.2.1; omega
  have hh_eq1 : sz.H = 1 := by have := hSafe.2.2.1; omega
  have hstride_31 := hSafe.2.2.2.1
  rw [hb_eq1, hh_eq1] at hcx4_le hstride_31
  simp only [Nat.cast_one, one_mul] at hcx4_le hstride_31
  obtain ⟨_, hcx4_32, _, _, _, _, _, hbhlq_32⟩ := eval_cta_size_terms F hSafe.1 he M₀ hcx
  rw [hb_eq1, hh_eq1] at hbhlq_32
  simp only [Nat.cast_one, one_mul] at hbhlq_32
  have hcx_v : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, he.hcx]
  have hcx512 : evalInt env M₀ t175 = some (512 * (cid.x : ℤ)) := by
    unfold t175
    rw [evalInt_mulLo64 (bas := .s) hcx_v (evalInt_const env M₀ 512),
        show (cid.x : ℤ) * 512 = 512 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have hlin_a : evalInt env M₀ t176 = some (((t % 32) * 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t176 (fun u => (((u % 32) * 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hlin_b : evalInt env M₀ t177 = some (((t / 32) * 128 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t177 (fun u => (((u / 32) * 128 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hlin0 : evalInt env M₀ t178 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ)) := by
    unfold t178
    have ha1 := evalInt_add64 (bas := .s) hcx512 hlin_a
    rw [evalInt_add64 (bas := .s) ha1 hlin_b]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    have heq : 512 * (cid.x : ℤ) + ↑(t % 32 * 4) + ↑(t / 32 * 128) = 512 * (cid.x : ℤ) + 4 * (t : ℤ) := by omega
    rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
  have hlin1 : evalInt env M₀ t181 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ) + 1) := by
    unfold t181
    have ha0 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 1) hcx512
    have ha1 := evalInt_add64 (bas := .s) ha0 hlin_a
    rw [evalInt_add64 (bas := .s) ha1 hlin_b]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    have heq : 1 + 512 * (cid.x : ℤ) + ↑(t % 32 * 4) + ↑(t / 32 * 128) = 512 * (cid.x : ℤ) + 4 * (t : ℤ) + 1 := by omega
    rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
  have hlin2 : evalInt env M₀ t184 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ) + 2) := by
    unfold t184
    have ha0 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 2) hcx512
    have ha1 := evalInt_add64 (bas := .s) ha0 hlin_a
    rw [evalInt_add64 (bas := .s) ha1 hlin_b]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    have heq : 2 + 512 * (cid.x : ℤ) + ↑(t % 32 * 4) + ↑(t / 32 * 128) = 512 * (cid.x : ℤ) + 4 * (t : ℤ) + 2 := by omega
    rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
  have hlin3 : evalInt env M₀ t187 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ) + 3) := by
    unfold t187
    have ha0 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 3) hcx512
    have ha1 := evalInt_add64 (bas := .s) ha0 hlin_a
    rw [evalInt_add64 (bas := .s) ha1 hlin_b]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    have heq : 3 + 512 * (cid.x : ℤ) + ↑(t % 32 * 4) + ↑(t / 32 * 128) = 512 * (cid.x : ℤ) + 4 * (t : ℤ) + 3 := by omega
    rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
  have hp120 := evalInt_env_param he M₀ F.hload_120
  have hp204 : evalInt env M₀ (.var (.param 204 .w32)) = some 128 := by
    rw [← F.h_drnd]; exact evalInt_env_param he M₀ F.hload_204
  have hmul_cx := evalInt_mulLo32_exact (bas := .s) hp204 hcx4_32 (by omega) (by omega)
  have hcvt_cx := evalInt_cvt_s32_64_nonneg (sd := true) hmul_cx (by omega) (by omega)
  have htid_base : evalInt env M₀ (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t163) (t164)) (SymTerm.const 2))) = some ((t * 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t163) (t164)) (SymTerm.const 2))) (fun u => ((u * 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hbase : evalInt env M₀ t165 =
      some ((paramInt L 120 .w64 + ((4 * (cid.x : ℤ) + (t / 32 : ℕ)) * 128 + ((t % 32) * 4 : ℕ)) * 4) % 2 ^ 64) := by
    unfold t165
    have ha := evalInt_add64 (bas := .s) hcvt_cx htid_base
    have hsh := evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) ha
    rw [evalInt_add64 (bas := .s) hp120 hsh]
    simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left, Nat.reducePow]
    apply congrArg some; apply congrArg (· % 2 ^ 64)
    have ht_eq : ((t * 4 : ℕ) : ℤ) = ((t / 32 : ℕ) : ℤ) * 128 + ((t % 32) * 4 : ℕ) := by omega
    rw [ht_eq]; ring
  have hmul_lq := evalInt_mulLo32_exact (bas := .s) hbhlq_32 hp204 (by omega) (by omega)
  have hst_raw : evalInt env M₀ t166 = some ((sz.Lq : ℤ) * 128) := by
    unfold t166; exact evalInt_cvt_s32_64_nonneg (sd := true) hmul_lq (by omega) hstride_31
  have hst1 : evalInt env M₀ t190 = some ((sz.Lq : ℤ) * 128 * 4) := by
    unfold t190
    rw [evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) hst_raw,
        show (2 : ℤ) ^ 2 = 4 by decide, Int.emod_eq_of_lt (by omega) (by omega)]
  have hst4 : evalInt env M₀ t167 = some ((sz.Lq : ℤ) * 128 * 16) := by
    unfold t167
    rw [evalInt_shl64_lit (bas := .b) 4 4 rfl (by decide) hst_raw,
        show (2 : ℤ) ^ 4 = 16 by decide, Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨hb_eq1, hh_eq1, by omega, by omega, hbase, hst_raw, hst1, hst4, hlin0, hlin1, hlin2, hlin3⟩

private theorem eval_main_iter_splits {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    let env := cutIterEnv cuts L cid t (some readOaccumMainLoop) iter
    evalInt env M₀ t174 = some (4 * (iter : ℤ) + 0) ∧
    evalInt env M₀ t192 = some (4 * (iter : ℤ) + 1) ∧
    evalInt env M₀ t194 = some (4 * (iter : ℤ) + 2) ∧
    evalInt env M₀ t196 = some (4 * (iter : ℤ) + 3) := by
  dsimp only
  let env := cutIterEnv cuts L cid t (some readOaccumMainLoop) iter
  have hN := F.hNsplit
  have hiter_v : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := rfl
  have hs0 : evalInt env M₀ t174 = some (4 * (iter : ℤ)) := by
    unfold t174
    rw [evalInt_mulLo64 (bas := .s) hiter_v (evalInt_const env M₀ 4),
        show (iter : ℤ) * 4 = 4 * (iter : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have hs1 : evalInt env M₀ t192 = some (4 * (iter : ℤ) + 1) := by
    unfold t192
    rw [evalInt_add64 (bas := .s) (evalInt_const env M₀ 1) hs0,
        show 1 + 4 * (iter : ℤ) = 4 * (iter : ℤ) + 1 by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have hs2 : evalInt env M₀ t194 = some (4 * (iter : ℤ) + 2) := by
    unfold t194
    rw [evalInt_add64 (bas := .s) (evalInt_const env M₀ 2) hs0,
        show 2 + 4 * (iter : ℤ) = 4 * (iter : ℤ) + 2 by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have hs3 : evalInt env M₀ t196 = some (4 * (iter : ℤ) + 3) := by
    unfold t196
    rw [evalInt_add64 (bas := .s) (evalInt_const env M₀ 3) hs0,
        show 3 + 4 * (iter : ℤ) = 4 * (iter : ℤ) + 3 by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨by simpa using hs0, hs1, hs2, hs3⟩

private theorem eval_main_iter_addrs {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    let env := cutIterEnv cuts L cid t (some readOaccumMainLoop) iter
    evalInt env M₀ t168 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 0) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) ∧
    evalInt env M₀ t191 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 1) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) ∧
    evalInt env M₀ t193 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 2) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) ∧
    evalInt env M₀ t195 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 3) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  dsimp only
  let env := cutIterEnv cuts L cid t (some readOaccumMainLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some readOaccumMainLoop) iter
  obtain ⟨_, _, _, _, hbase, hst_raw, hst1, hst4, _, _, _, _⟩ := eval_oaccum_base_and_lins F hSafe he hcx ht
  have hiter_v : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := rfl
  have ha0 : evalInt env M₀ t168 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 0) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
    unfold t168
    have hm := evalInt_mulLo64 (bas := .s) hiter_v hst4
    rw [evalInt_add64 (bas := .s) hbase hm]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
  have ha1 : evalInt env M₀ t191 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 1) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
    unfold t191
    rw [evalInt_add64 (bas := .s) ha0 hst1]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
  have ha2 : evalInt env M₀ t193 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 2) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
    unfold t193
    have hst2 := evalInt_shl64_lit (bas := .b) 3 3 rfl (by decide) hst_raw
    rw [evalInt_add64 (bas := .s) ha0 hst2]
    simp only [Int.emod_add_emod, Int.add_emod_emod, show (2 : ℤ) ^ 3 = 8 by decide]
    apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
  have ha3 : evalInt env M₀ t195 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 3) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
    unfold t195
    have hst3 := evalInt_mulLo64 (bas := .s) hst_raw (evalInt_const env M₀ 12)
    rw [evalInt_add64 (bas := .s) ha0 hst3]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
  exact ⟨ha0, ha1, ha2, ha3⟩

private theorem eval_main_iter_divrems {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) :
    let env := cutIterEnv cuts L cid t (some readOaccumMainLoop) iter
    (evalInt env M₀ t179 = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
     evalInt env M₀ t180 = some (((t % 32) * 4 + 0 : ℕ) : ℤ)) ∧
    (evalInt env M₀ t182 = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
     evalInt env M₀ t183 = some (((t % 32) * 4 + 1 : ℕ) : ℤ)) ∧
    (evalInt env M₀ t185 = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
     evalInt env M₀ t186 = some (((t % 32) * 4 + 2 : ℕ) : ℤ)) ∧
    (evalInt env M₀ t188 = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
     evalInt env M₀ t189 = some (((t % 32) * 4 + 3 : ℕ) : ℤ)) := by
  dsimp only
  let env := cutIterEnv cuts L cid t (some readOaccumMainLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some readOaccumMainLoop) iter
  have hcx_lim := F.hcx_lim
  obtain ⟨_, _, _, _, _, _, _, _, hlin0, hlin1, hlin2, hlin3⟩ := eval_oaccum_base_and_lins F hSafe he hcx ht
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold t179; rw [evalInt_div_s64_var hlin0 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · unfold t180; rw [evalInt_rem_s64_var hlin0 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · unfold t182; rw [evalInt_div_s64_var hlin1 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · unfold t183; rw [evalInt_rem_s64_var hlin1 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · unfold t185; rw [evalInt_div_s64_var hlin2 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · unfold t186; rw [evalInt_rem_s64_var hlin2 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · unfold t188; rw [evalInt_div_s64_var hlin3 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · unfold t189; rw [evalInt_rem_s64_var hlin3 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega

private theorem eval_main_addr_0_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t168 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 0) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  exact (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).1
private theorem eval_main_addr_0_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t168 (.const 4)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 0) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 1 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 4), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_main_addr_0_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t168 (.const 8)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 0) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 2 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 8), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_main_addr_0_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t168 (.const 12)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 0) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 3 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 12), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_main_addr_1_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t191 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 1) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  exact (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.1
private theorem eval_main_addr_1_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t191 (.const 4)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 1) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 1 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 4), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_main_addr_1_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t191 (.const 8)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 1) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 2 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 8), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_main_addr_1_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t191 (.const 12)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 1) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 3 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 12), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_main_addr_2_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t193 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 2) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  exact (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.2.1
private theorem eval_main_addr_2_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t193 (.const 4)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 2) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 1 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.2.1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 4), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_main_addr_2_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t193 (.const 8)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 2) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 2 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.2.1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 8), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_main_addr_2_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t193 (.const 12)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 2) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 3 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.2.1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 12), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_main_addr_3_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t195 =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 3) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  exact (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.2.2
private theorem eval_main_addr_3_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t195 (.const 4)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 3) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 1 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.2.2
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 4), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_main_addr_3_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t195 (.const 8)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 3) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 2 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.2.2
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 8), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_main_addr_3_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t195 (.const 12)) =
      some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + 3) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 3 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_main_iter_addrs F hSafe cuts cid t iter hcx ht hiter).2.2.2
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 12), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring

private theorem eval_main_divrem_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t179 = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t180 = some (((t % 32) * 4 + 0 : ℕ) : ℤ) := by
  exact (eval_main_iter_divrems F hSafe cuts cid t iter hcx ht).1
private theorem eval_main_divrem_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t182 = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t183 = some (((t % 32) * 4 + 1 : ℕ) : ℤ) := by
  exact (eval_main_iter_divrems F hSafe cuts cid t iter hcx ht).2.1
private theorem eval_main_divrem_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t185 = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t186 = some (((t % 32) * 4 + 2 : ℕ) : ℤ) := by
  exact (eval_main_iter_divrems F hSafe cuts cid t iter hcx ht).2.2.1
private theorem eval_main_divrem_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ)) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t188 = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
    evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ t189 = some (((t % 32) * 4 + 3 : ℕ) : ℤ) := by
  exact (eval_main_iter_divrems F hSafe cuts cid t iter hcx ht).2.2.2

private theorem eval_rem_iter {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : (iter : ℤ) < (sz.Nsplit : ℤ)) (hlt4 : sz.Nsplit < 4) :
    let env := cutIterEnv cuts L cid t (some readOaccumRemLoop) iter
    sz.B = 1 ∧ sz.H = 1 ∧ 0 ≤ 4 * (cid.x : ℤ) + (t / 32 : ℕ) ∧ 4 * (cid.x : ℤ) + (t / 32 : ℕ) < (sz.Lq : ℤ) ∧
    evalInt env M₀ t200 =
      some ((paramInt L 120 .w64 + ((((iter : ℤ) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) ∧
    (evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t206 (.const 128)) = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
     evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t206 (.const 128)) = some (((t % 32) * 4 + 0 : ℕ) : ℤ)) ∧
    (evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t207 (.const 128)) = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
     evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t207 (.const 128)) = some (((t % 32) * 4 + 1 : ℕ) : ℤ)) ∧
    (evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t208 (.const 128)) = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
     evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t208 (.const 128)) = some (((t % 32) * 4 + 2 : ℕ) : ℤ)) ∧
    (evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t209 (.const 128)) = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
     evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t209 (.const 128)) = some (((t % 32) * 4 + 3 : ℕ) : ℤ)) := by
  dsimp only
  let env := cutIterEnv cuts L cid t (some readOaccumRemLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some readOaccumRemLoop) iter
  have hcx_lim := F.hcx_lim
  obtain ⟨hb1, hh1, hg0, hglt, hbase, _, hst1, _, hlin0, hlin1, hlin2, hlin3⟩ := eval_oaccum_base_and_lins F hSafe he hcx ht
  have hlt4_ev : evalInt env M₀ t159 = some 1 := by
    have h := (eval_nsplit_preds M₀ F he).2.1
    simpa [hlt4] using h
  have hiter_v : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := rfl
  have hr_addr : evalInt env M₀ t200 =
      some ((paramInt L 120 .w64 + ((((iter : ℤ) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
    unfold t200
    have hm := evalInt_mulLo64 (bas := .s) hiter_v hst1
    rw [evalInt_add64 (bas := .s) (evalInt_selp_true hlt4_ev hbase _) hm]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
  have hr_off : evalInt env M₀ t205 = some 0 := by
    unfold t205
    rw [evalInt_mulLo64 (bas := .s) (evalInt_selp_true hlt4_ev (evalInt_const env M₀ 0) _) (evalInt_const env M₀ 512)]; decide
  have hrlin0 : evalInt env M₀ t206 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ)) := by
    unfold t206; rw [evalInt_add64 (bas := .s) hlin0 hr_off, add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
  have hrlin1 : evalInt env M₀ t207 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ) + 1) := by
    unfold t207; rw [evalInt_add64 (bas := .s) hlin1 hr_off, add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
  have hrlin2 : evalInt env M₀ t208 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ) + 2) := by
    unfold t208; rw [evalInt_add64 (bas := .s) hlin2 hr_off, add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
  have hrlin3 : evalInt env M₀ t209 = some (512 * (cid.x : ℤ) + 4 * (t : ℤ) + 3) := by
    unfold t209; rw [evalInt_add64 (bas := .s) hlin3 hr_off, add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨hb1, hh1, hg0, hglt, hr_addr, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [evalInt_div_s64_var hrlin0 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · rw [evalInt_rem_s64_var hrlin0 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · rw [evalInt_div_s64_var hrlin1 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · rw [evalInt_rem_s64_var hrlin1 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · rw [evalInt_div_s64_var hrlin2 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · rw [evalInt_rem_s64_var hrlin2 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · rw [evalInt_div_s64_var hrlin3 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega
  · rw [evalInt_rem_s64_var hrlin3 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide)]; congr 1; omega

private theorem eval_rem_addr_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : (iter : ℤ) < (sz.Nsplit : ℤ)) (hlt4 : sz.Nsplit < 4) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ t200 =
      some ((paramInt L 120 .w64 + ((((iter : ℤ) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 0 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  exact (eval_rem_iter F hSafe cuts cid t iter hcx ht hiter hlt4).2.2.2.2.1
private theorem eval_rem_addr_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : (iter : ℤ) < (sz.Nsplit : ℤ)) (hlt4 : sz.Nsplit < 4) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t200 (.const 4)) =
      some ((paramInt L 120 .w64 + ((((iter : ℤ) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 1 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_rem_iter F hSafe cuts cid t iter hcx ht hiter hlt4).2.2.2.2.1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 4), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_rem_addr_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : (iter : ℤ) < (sz.Nsplit : ℤ)) (hlt4 : sz.Nsplit < 4) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t200 (.const 8)) =
      some ((paramInt L 120 .w64 + ((((iter : ℤ) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 2 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_rem_iter F hSafe cuts cid t iter hcx ht hiter hlt4).2.2.2.2.1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 8), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring
private theorem eval_rem_addr_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : (iter : ℤ) < (sz.Nsplit : ℤ)) (hlt4 : sz.Nsplit < 4) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ (.app2 (.ibin .add ⟨.b, .w64⟩) t200 (.const 12)) =
      some ((paramInt L 120 .w64 + ((((iter : ℤ) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + 3 : ℕ) : ℤ)) * 4)) % 2 ^ 64) := by
  have h0 := (eval_rem_iter F hSafe cuts cid t iter hcx ht hiter hlt4).2.2.2.2.1
  rw [evalInt_add64 (bas := .b) h0 (evalInt_const _ _ 12), Int.emod_add_emod]
  apply congrArg some; apply congrArg (· % 2 ^ 64); push_cast; ring

private theorem eval_rem_divrem_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : (iter : ℤ) < (sz.Nsplit : ℤ)) (hlt4 : sz.Nsplit < 4) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t206 (.const 128)) = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t206 (.const 128)) = some (((t % 32) * 4 + 0 : ℕ) : ℤ) := by
  exact (eval_rem_iter F hSafe cuts cid t iter hcx ht hiter hlt4).2.2.2.2.2.1
private theorem eval_rem_divrem_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : (iter : ℤ) < (sz.Nsplit : ℤ)) (hlt4 : sz.Nsplit < 4) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t207 (.const 128)) = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t207 (.const 128)) = some (((t % 32) * 4 + 1 : ℕ) : ℤ) := by
  exact (eval_rem_iter F hSafe cuts cid t iter hcx ht hiter hlt4).2.2.2.2.2.2.1
private theorem eval_rem_divrem_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : (iter : ℤ) < (sz.Nsplit : ℤ)) (hlt4 : sz.Nsplit < 4) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t208 (.const 128)) = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t208 (.const 128)) = some (((t % 32) * 4 + 2 : ℕ) : ℤ) := by
  exact (eval_rem_iter F hSafe cuts cid t iter hcx ht hiter hlt4).2.2.2.2.2.2.2.1
private theorem eval_rem_divrem_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz)
    (cuts : CutVal) (cid : Dim3) (t iter : Nat)
    (hcx : cid.x < L.nctaid.x) (ht : t < 128) (hiter : (iter : ℤ) < (sz.Nsplit : ℤ)) (hlt4 : sz.Nsplit < 4) :
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t209 (.const 128)) = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
    evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t209 (.const 128)) = some (((t % 32) * 4 + 3 : ℕ) : ℤ) := by
  exact (eval_rem_iter F hSafe cuts cid t iter hcx ht hiter hlt4).2.2.2.2.2.2.2.2

private theorem oaccum_main_read_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz) (cuts : CutVal)
    (u j : Nat) (hu : u < 4) (hj : j < 4)
    {ts td tr : SymTerm} {r : ReadEventSummary}
    (hg : r.guard = t162) (hlp : r.loop = some readOaccumMainLoop)
    (hlift : r.lift = .elems ({ view := 0, indices := [ts, .const 0, .const 0, td, tr] }) 1)
    (hb4 : r.bytes = 4)
    (hts : ∀ (cid : Dim3) (t iter : Nat), cid.x < L.nctaid.x → t < 128 → 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ) →
      evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ ts = some (4 * (iter : ℤ) + u))
    (hta : ∀ (cid : Dim3) (t iter : Nat), cid.x < L.nctaid.x → t < 128 → 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ) →
      evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ r.addr =
        some ((paramInt L 120 .w64 + ((((4 * (iter : ℤ) + u) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + j : ℕ) : ℤ)) * 4)) % 2 ^ 64))
    (htdr : ∀ (cid : Dim3) (t iter : Nat), cid.x < L.nctaid.x → t < 128 → 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ) →
      evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ td = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
      evalInt (cutIterEnv cuts L cid t (some readOaccumMainLoop) iter) M₀ tr = some (((t % 32) * 4 + j : ℕ) : ℤ)) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts r := by
  dsimp only [StructuralSummary.ReadEventLands]
  rw [hlp, hg, hlift, hb4]
  intro cid t hgrid
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, _, _, ht⟩ := hgrid
  obtain ⟨htrips, htc⟩ := eval_main_loop F cuts cid t
  refine ⟨htc, ?_⟩
  intro iter ⟨n_tr, htr_ev, hiter_n⟩ hgd layout hlay
  let env := cutIterEnv cuts L cid t (some readOaccumMainLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some readOaccumMainLoop) iter
  by_cases hlt4 : sz.Nsplit < 4
  · exfalso
    have hme0 : evalInt env M₀ t160 = some 0 := by
      have h := (eval_nsplit_preds M₀ F he).2.2.1; simpa [hlt4] using h
    unfold t162 at hgd
    exact not_holdsIn_pbin_and_left hme0 hgd
  · change evalInt (cutThreadEnv cuts L cid t) M₀ t172 = some n_tr at htr_ev
    rw [htrips hlt4, Option.some.injEq] at htr_ev; subst htr_ev
    have hiter_4 : 4 * (iter : ℤ) + 3 < (sz.Nsplit : ℤ) := by omega
    obtain ⟨hb1, hh1, hg0, hglt, _, _, _, _, _, _, _, _⟩ := eval_oaccum_base_and_lins F hSafe he hcx ht
    have hts_ev := hts cid t iter hcx ht hiter_4
    have hta_ev := hta cid t iter hcx ht hiter_4
    obtain ⟨htd_ev, htr_ev'⟩ := htdr cid t iter hcx ht hiter_4
    have hidx_ev := indicesAt_5_eq (v := 0) hts_ev (evalInt_const env M₀ 0) (evalInt_const env M₀ 0) htd_ev htr_ev'
    obtain ⟨view, hv0, f_layout, hfl, hinSh, heval_e⟩ := eval_oaccum_view (s_st := s) (i_in := i) F hlay
    refine ⟨view, hv0, f_layout, hfl, _, hidx_ev, _, hta_ev, Nat.zero_lt_one, ?_⟩
    intro k hk
    obtain rfl : k = 0 := by omega
    simp only [bumpLast, Nat.cast_zero, add_zero]
    have hd_in : 0 ≤ (((t % 32) * 4 + j : ℕ) : ℤ) ∧ (((t % 32) * 4 + j : ℕ) : ℤ) < (sz.D : ℤ) := by
      have := F.h_d; omega
    refine ⟨Or.inr ((hinSh _ _ _ _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by decide, by omega⟩, ⟨by decide, by omega⟩, ⟨hg0, hglt⟩, hd_in⟩), ?_⟩
    intro e he_idx
    have hev := heval_e e _ _ _ _ _ he_idx
    let p : ℤ := paramInt L 120 .w64 +
      ((((4 * (iter : ℤ) + u) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + j : ℕ) : ℤ)) * 4)
    have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float .fp32)) := by
      convert hev using 3; rw [hb1, hh1]; dsimp only [p]; push_cast; ring
    exact ⟨p, .float .fp32, .w32, hev', rfl, rfl, by simp [Width.bytes, p], Or.inl (by trivial)⟩

private theorem oaccum_rem_read_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L sz) (hSafe : SafeCombineAll L M₀ sz) (cuts : CutVal)
    (j : Nat) (hj : j < 4)
    {td tr : SymTerm} {r : ReadEventSummary}
    (hg : r.guard = t199) (hlp : r.loop = some readOaccumRemLoop)
    (hlift : r.lift = .elems ({ view := 0, indices := [.var (.iter 0), .const 0, .const 0, td, tr] }) 1)
    (hb4 : r.bytes = 4)
    (hta : ∀ (cid : Dim3) (t iter : Nat), cid.x < L.nctaid.x → t < 128 → (iter : ℤ) < (sz.Nsplit : ℤ) → sz.Nsplit < 4 →
      evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ r.addr =
        some ((paramInt L 120 .w64 + ((((iter : ℤ) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + j : ℕ) : ℤ)) * 4)) % 2 ^ 64))
    (htdr : ∀ (cid : Dim3) (t iter : Nat), cid.x < L.nctaid.x → t < 128 → (iter : ℤ) < (sz.Nsplit : ℤ) → sz.Nsplit < 4 →
      evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ td = some (4 * (cid.x : ℤ) + (t / 32 : ℕ)) ∧
      evalInt (cutIterEnv cuts L cid t (some readOaccumRemLoop) iter) M₀ tr = some (((t % 32) * 4 + j : ℕ) : ℤ)) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts r := by
  dsimp only [StructuralSummary.ReadEventLands]
  rw [hlp, hg, hlift, hb4]
  intro cid t hgrid
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, _, _, ht⟩ := hgrid
  obtain ⟨htrips, htc⟩ := eval_rem_loop F cuts cid t
  refine ⟨htc, ?_⟩
  intro iter ⟨n_tr, htr_ev, hiter_n⟩ hgd layout hlay
  let env := cutIterEnv cuts L cid t (some readOaccumRemLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some readOaccumRemLoop) iter
  by_cases hmod0 : sz.Nsplit % 4 = 0
  · exfalso
    have hre0 : evalInt env M₀ t198 = some 0 := by
      have h := (eval_nsplit_preds M₀ F he).2.2.2.2; simpa [hmod0] using h
    unfold t199 at hgd
    exact not_holdsIn_pbin_and_left hre0 hgd
  · have hlt4 : sz.Nsplit < 4 := by rcases hSafe.2.2.2.2 with h | h; exact h; exact absurd h hmod0
    change evalInt (cutThreadEnv cuts L cid t) M₀ t203 = some n_tr at htr_ev
    rw [htrips hmod0, Option.some.injEq] at htr_ev; subst htr_ev
    have hiter_lt : (iter : ℤ) < (sz.Nsplit : ℤ) := by omega
    obtain ⟨hb1, hh1, hg0, hglt, _, _, _, _, _, _, _, _⟩ := eval_oaccum_base_and_lins F hSafe he hcx ht
    have hta_ev := hta cid t iter hcx ht hiter_lt hlt4
    obtain ⟨htd_ev, htr_ev'⟩ := htdr cid t iter hcx ht hiter_lt hlt4
    have hiter_v : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := rfl
    have hidx_ev := indicesAt_5_eq (v := 0) hiter_v (evalInt_const env M₀ 0) (evalInt_const env M₀ 0) htd_ev htr_ev'
    obtain ⟨view, hv0, f_layout, hfl, hinSh, heval_e⟩ := eval_oaccum_view (s_st := s) (i_in := i) F hlay
    refine ⟨view, hv0, f_layout, hfl, _, hidx_ev, _, hta_ev, Nat.zero_lt_one, ?_⟩
    intro k hk
    obtain rfl : k = 0 := by omega
    simp only [bumpLast, Nat.cast_zero, add_zero]
    have hd_in : 0 ≤ (((t % 32) * 4 + j : ℕ) : ℤ) ∧ (((t % 32) * 4 + j : ℕ) : ℤ) < (sz.D : ℤ) := by
      have := F.h_d; omega
    refine ⟨Or.inr ((hinSh _ _ _ _ _).mpr ⟨⟨Nat.cast_nonneg _, hiter_lt⟩, ⟨by decide, by omega⟩, ⟨by decide, by omega⟩, ⟨hg0, hglt⟩, hd_in⟩), ?_⟩
    intro e he_idx
    have hev := heval_e e _ _ _ _ _ he_idx
    let p : ℤ := paramInt L 120 .w64 +
      ((((iter : ℤ) * (sz.Lq : ℤ) + (4 * (cid.x : ℤ) + (t / 32 : ℕ))) * 128 + (((t % 32) * 4 + j : ℕ) : ℤ)) * 4)
    have hev' : eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p (.float .fp32)) := by
      convert hev using 3; rw [hb1, hh1]; dsimp only [p]; push_cast; ring
    exact ⟨p, .float .fp32, .w32, hev', rfl, rfl, by simp [Width.bytes, p], Or.inl (by trivial)⟩

set_option maxHeartbeats 8000000 in
/-- Full `read_events_land` (`summary.ReadEventsLand` under `SafeCombineAll`). -/
theorem read_events_land_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeCombineAll L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ summary.reads, summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts r := by
  intro L M₀ sz s i cuts hSafe hL hM hS hpre hcuts r hr
  have F := launch_pre_facts hL hpre
  rw [summary_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lseaccum_reads_land_under_safe L M₀ sz s i cuts hSafe.1 hL hM hS hpre hcuts _ (List.mem_of_getElem? (i := 0) (by rw [summary_eq]; rfl)) rfl
  · exact lseaccum_reads_land_under_safe L M₀ sz s i cuts hSafe.1 hL hM hS hpre hcuts _ (List.mem_of_getElem? (i := 1) (by rw [summary_eq]; rfl)) rfl
  · exact lseaccum_reads_land_under_safe L M₀ sz s i cuts hSafe.1 hL hM hS hpre hcuts _ (List.mem_of_getElem? (i := 2) (by rw [summary_eq]; rfl)) rfl
  · exact lseaccum_reads_land_under_safe L M₀ sz s i cuts hSafe.1 hL hM hS hpre hcuts _ (List.mem_of_getElem? (i := 3) (by rw [summary_eq]; rfl)) rfl
  · refine oaccum_main_read_lands F hSafe cuts 0 0 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_0_0 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_0 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 0 1 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_0_1 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_1 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 0 2 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_0_2 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_2 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 0 3 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_0_3 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_3 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 1 0 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_1_0 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_0 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 1 1 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_1_1 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_1 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 1 2 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_1_2 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_2 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 1 3 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_1_3 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_3 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 2 0 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.2.1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_2_0 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_0 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 2 1 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.2.1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_2_1 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_1 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 2 2 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.2.1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_2_2 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_2 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 2 3 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.2.1
    · intro cid t iter hcx ht hiter; exact eval_main_addr_2_3 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_3 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 3 0 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.2.2
    · intro cid t iter hcx ht hiter; exact eval_main_addr_3_0 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_0 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 3 1 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.2.2
    · intro cid t iter hcx ht hiter; exact eval_main_addr_3_1 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_1 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 3 2 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.2.2
    · intro cid t iter hcx ht hiter; exact eval_main_addr_3_2 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_2 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_main_read_lands F hSafe cuts 3 3 (by decide) (by decide) rfl rfl rfl rfl ?_ ?_ ?_
    · intro cid t iter hcx ht hiter; exact (eval_main_iter_splits F hSafe cuts cid t iter hcx ht hiter).2.2.2
    · intro cid t iter hcx ht hiter; exact eval_main_addr_3_3 F hSafe cuts cid t iter hcx ht hiter
    · intro cid t iter hcx ht hiter; exact eval_main_divrem_3 F hSafe cuts cid t iter hcx ht hiter
  · refine oaccum_rem_read_lands F hSafe cuts 0 (by decide) rfl rfl rfl rfl ?_ ?_
    · intro cid t iter hcx ht hiter hlt4; exact eval_rem_addr_0 F hSafe cuts cid t iter hcx ht hiter hlt4
    · intro cid t iter hcx ht hiter hlt4; exact eval_rem_divrem_0 F hSafe cuts cid t iter hcx ht hiter hlt4
  · refine oaccum_rem_read_lands F hSafe cuts 1 (by decide) rfl rfl rfl rfl ?_ ?_
    · intro cid t iter hcx ht hiter hlt4; exact eval_rem_addr_1 F hSafe cuts cid t iter hcx ht hiter hlt4
    · intro cid t iter hcx ht hiter hlt4; exact eval_rem_divrem_1 F hSafe cuts cid t iter hcx ht hiter hlt4
  · refine oaccum_rem_read_lands F hSafe cuts 2 (by decide) rfl rfl rfl rfl ?_ ?_
    · intro cid t iter hcx ht hiter hlt4; exact eval_rem_addr_2 F hSafe cuts cid t iter hcx ht hiter hlt4
    · intro cid t iter hcx ht hiter hlt4; exact eval_rem_divrem_2 F hSafe cuts cid t iter hcx ht hiter hlt4
  · refine oaccum_rem_read_lands F hSafe cuts 3 (by decide) rfl rfl rfl rfl ?_ ?_
    · intro cid t iter hcx ht hiter hlt4; exact eval_rem_addr_3 F hSafe cuts cid t iter hcx ht hiter hlt4
    · intro cid t iter hcx ht hiter hlt4; exact eval_rem_divrem_3 F hSafe cuts cid t iter hcx ht hiter hlt4

/-! ## 10. `elements_written_under_safe` (`o`, `softmax_lse`, & `AllStructuralUnder` Bundle) -/

private theorem writerAt_x {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {idx : List ℤ}
    {site bytes span : Nat} {g a wt : SymTerm} {el : ViewElem} {cx : SymTerm} {dom : List SymTerm}
    {hx ht : Nat}
    (hcx : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ cx = some (hx : ℤ))
    (hwt : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wt = some (ht : ℤ)) :
    WriteEventSummary.writerAt
      { site := site, guard := g, addr := a, bytes := bytes, span := span, elem := el,
        loop := none, atomic := false,
        writerCta := [(Var.sreg .ctaidX, cx)],
        writerThread := wt, writerInst := [], writerDomain := dom }
      L M₀ cuts idx = some (⟨hx, 0, 0⟩, ht, 0) := by
  have hxx : (Var.sreg .ctaidX == Var.sreg .ctaidX) = true := by decide
  have hyx : (Var.sreg .ctaidY == Var.sreg .ctaidX) = false := by decide
  have hzx : (Var.sreg .ctaidZ == Var.sreg .ctaidX) = false := by decide
  simp [WriteEventSummary.writerAt, List.lookup, hxx, hyx, hzx, hcx, hwt]

set_option maxHeartbeats 8000000 in
private theorem eval_o_writer {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L sz) (hSafe : SafeCombineWrites L sz) (cuts : CutVal)
    {b i h d : Nat} (hb : b < sz.B) (hi : i < sz.Lq) (hh : h < sz.H) (hd : d < 128) :
    let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (i : ℤ), (h : ℤ), (d : ℤ)])
    let g : Nat := (b * sz.H + h) * sz.Lq + i
    (g : ℤ) < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) ∧
    evalInt env M₀ t134 = some ((g / 4 : ℕ) : ℤ) ∧
    ((d / 2) % 2 = 0 → evalInt env M₀ t138 = some (((g % 4) * 32 + d / 4 : ℕ) : ℤ)) ∧
    ((d / 2) % 2 = 1 → evalInt env M₀ t141 = some (((g % 4) * 32 + d / 4 : ℕ) : ℤ)) := by
  dsimp only
  let env := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (i : ℤ), (h : ℤ), (d : ℤ)])
  let g : Nat := (b * sz.H + h) * sz.Lq + i
  have hbhlq_31 := hSafe.2.2.2
  have hg_lt : (g : ℤ) < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by
    have hb1 : (b : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast hb
    have hh1 : (h : ℤ) + 1 ≤ (sz.H : ℤ) := by exact_mod_cast hh
    have hi1 : (i : ℤ) + 1 ≤ (sz.Lq : ℤ) := by exact_mod_cast hi
    have hbh1 : (b : ℤ) * (sz.H : ℤ) + (h : ℤ) + 1 ≤ (sz.B : ℤ) * (sz.H : ℤ) := by nlinarith
    have hgz : (g : ℤ) = ((b : ℤ) * (sz.H : ℤ) + (h : ℤ)) * (sz.Lq : ℤ) + (i : ℤ) := by dsimp only [g]; push_cast; ring
    nlinarith
  have ho0 : evalInt env M₀ (.var (.outIndex 0)) = some (b : ℤ) := rfl
  have ho1 : evalInt env M₀ (.var (.outIndex 1)) = some (i : ℤ) := rfl
  have ho2 : evalInt env M₀ (.var (.outIndex 2)) = some (h : ℤ) := rfl
  have ho3 : evalInt env M₀ (.var (.outIndex 3)) = some (d : ℤ) := rfl
  have hp96 : evalInt env M₀ (.var (.param 96 .w32)) = some (sz.H : ℤ) := by
    rw [← F.h_h.1]; simp [env, withCutVal, atIndices, launchEnv, threadEnv, evalInt, SymTerm.evalVal, F.hload_96]
  have hp180 : evalInt env M₀ (.var (.param 180 .w32)) = some (sz.Lq : ℤ) := by
    rw [← F.h_lq.1]; simp [env, withCutVal, atIndices, launchEnv, threadEnv, evalInt, SymTerm.evalVal, F.hload_180]
  have hrow2 : evalInt env M₀ t133 = some ((2 * g : ℕ) : ℤ) := by
    unfold t133
    have hm1 := evalInt_mulLo64 (bas := .s) hp180 ho0
    have hm2 := evalInt_mulLo64 (bas := .s) hm1 hp96
    have hm3 := evalInt_mulLo64 (bas := .s) hm2 (evalInt_const env M₀ 2)
    have hn1 := evalInt_mulLo64 (bas := .s) hp180 ho2
    have hn2 := evalInt_mulLo64 (bas := .s) hn1 (evalInt_const env M₀ 2)
    have hk1 := evalInt_mulLo64 (bas := .s) ho1 (evalInt_const env M₀ 2)
    have ha1 := evalInt_add64 (bas := .s) hm3 hn2
    rw [evalInt_add64 (bas := .s) ha1 hk1]
    simp only [mul_emod_left, Int.emod_add_emod, Int.add_emod_emod]
    have hsum : (sz.Lq : ℤ) * (b : ℤ) * (sz.H : ℤ) * 2 + (sz.Lq : ℤ) * (h : ℤ) * 2 + (i : ℤ) * 2 = ((2 * g : ℕ) : ℤ) := by
      dsimp only [g]; push_cast; ring
    rw [hsum, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have hwcta : evalInt env M₀ t134 = some ((g / 4 : ℕ) : ℤ) := by
    unfold t134
    rw [evalInt_div_u64 8 hrow2 (Nat.cast_nonneg _) (by omega) (by decide)]
    congr 1; omega
  have hrem8 : evalInt env M₀ t136 = some ((2 * (g % 4) : ℕ) : ℤ) := by
    unfold t136
    rw [evalInt_rem_u64 8 hrow2 (Nat.cast_nonneg _) (by decide) (by decide)]
    congr 1; omega
  have hshl5 : evalInt env M₀ t137 = some (((g % 4) * 32 : ℕ) : ℤ) := by
    unfold t137
    have hshr := evalInt_shr_u64 1 1 rfl (by decide) hrem8 (Nat.cast_nonneg _) (by omega)
    rw [show ((2 * (g % 4) : ℕ) : ℤ) / 2 ^ 1 = ((g % 4 : ℕ) : ℤ) by omega] at hshr
    have hand := evalInt_and_u64 3 hshr (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 3 by decide,
      nat_and_3_eq_mod (g % 4) (Nat.mod_lt _ (by decide))] at hand
    have hshl := evalInt_shl64_lit (bas := .u) 5 5 rfl (by decide) hand
    simpa only [show ((g % 4 : ℕ) : ℤ) * 2 ^ 5 = (((g % 4) * 32 : ℕ) : ℤ) by push_cast; ring,
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega : (((g % 4) * 32 : ℕ) : ℤ) < 2 ^ 64)] using hshl
  have hoi3_mod2 : evalInt env M₀ (.app2 (.zbin .emod .int) (.var (.outIndex 3)) (.const 2)) = some ((d % 2 : ℕ) : ℤ) := by
    simpa using evalInt_zbin_emod 2 ho3 (by decide)
  have hoi3_even : evalInt env M₀ t135 = some ((4 * (d / 2) : ℕ) : ℤ) := by
    unfold t135
    have hm1 := evalInt_mulLo64 (bas := .s) hoi3_mod2 (evalInt_const env M₀ (-2))
    have hm2 := evalInt_mulLo64 (bas := .s) ho3 (evalInt_const env M₀ 2)
    rw [evalInt_add64 (bas := .s) hm1 hm2]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    have hd_eq : ((d % 2 : ℕ) : ℤ) * -2 + (d : ℤ) * 2 = ((4 * (d / 2) : ℕ) : ℤ) := by omega
    rw [hd_eq, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have mk_wth : ∀ (tx : SymTerm), evalInt env M₀ tx = some ((8 * (d / 4) : ℕ) : ℤ) →
      evalInt env M₀ (.app2 (.ibin .or ⟨.u, .w64⟩)
        (.app2 (.ibin .or ⟨.u, .w64⟩)
          (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
            (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) tx (.const 3)) (.const 31)) (.const 0)))
          t137)
        (.const 0)) = some (((g % 4) * 32 + d / 4 : ℕ) : ℤ) := by
    intro tx htx
    have hshr := evalInt_shr_u64 3 3 rfl (by decide) htx (Nat.cast_nonneg _) (by omega)
    rw [show ((8 * (d / 4) : ℕ) : ℤ) / 2 ^ 3 = ((d / 4 : ℕ) : ℤ) by omega] at hshr
    have hand := evalInt_and_u64 31 hshr (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (31 : ℤ).toNat = 31 by decide,
      nat_and_31_of_lt32 (d / 4) (by omega)] at hand
    have hshl := evalInt_shl64_lit (bas := .u) 0 0 rfl (by decide) hand
    simp only [pow_zero, mul_one, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega : ((d / 4 : ℕ) : ℤ) < 2 ^ 64)] at hshl
    have hor0 := evalInt_or_u64 (evalInt_const env M₀ 0) hshl (by decide) (by decide) (Nat.cast_nonneg _) (by omega)
    simp only [show (0 : ℤ).toNat = 0 by decide, Int.toNat_natCast, Nat.zero_or] at hor0
    have hor1 := evalInt_or_u64 hor0 hshl5 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
    simp only [Int.toNat_natCast] at hor1
    rw [Nat.or_comm, or_eq_add_of_dvd 5 ⟨g % 4, by ring⟩ (by omega : d / 4 < 2 ^ 5)] at hor1
    exact evalInt_or_zero_right hor1 (by omega)
  refine ⟨hg_lt, hwcta, ?_, ?_⟩
  · intro hev_d
    unfold t138
    apply mk_wth
    rw [hoi3_even]; congr 1; omega
  · intro hodd_d
    unfold t141
    apply mk_wth
    unfold t140
    rw [evalInt_sub64_mod (bas := .u) hoi3_even (evalInt_const env M₀ 4)]
    have hsub_eq : ((4 * (d / 2) : ℕ) : ℤ) - 4 = ((8 * (d / 4) : ℕ) : ℤ) := by omega
    rw [hsub_eq, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]

set_option maxHeartbeats 8000000 in
/-- Conditional `ElementsWrittenOn 0` (`output.o`) under `SafeCombineWrites` for general `B, H, Lq`. -/
theorem o_elements_written_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeCombineWrites L sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view, layout.outputs[0]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = 0 ∧ ∃ cid t iter,
          w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro L M₀ sz s i cuts hSafe hL _ _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hpre
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hview with hv_eq; subst hv_eq
  rcases idx with ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
  simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.Index.toInts, Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar]
  have hd128 : (d_f : ℕ) < 128 := by have := d_f.isLt; have := F.h_d; omega
  obtain ⟨hg_lt, hw_cta, hw_t2, hw_t3⟩ := eval_o_writer F hSafe cuts b_f.isLt i_f.isLt h_f.isLt hd128
  let g : Nat := ((b_f : ℕ) * sz.H + (h_f : ℕ)) * sz.Lq + (i_f : ℕ)
  let cid : Dim3 := ⟨g / 4, 0, 0⟩
  let tid : Nat := (g % 4) * 32 + (d_f : ℕ) / 4
  have hcx : cid.x < L.nctaid.x := by have := F.hgx; dsimp only [cid]; omega
  have htid_lt : tid < 128 := by dsimp only [tid]; omega
  have hgrid : InGrid L summary.ntid cid tid := by
    rw [summary_ntid]
    exact ⟨hcx, by dsimp only [cid]; rw [F.hgy]; decide, by dsimp only [cid]; rw [F.hgz]; decide, htid_lt⟩
  let env := cutIterEnv cuts L cid tid none 0
  have he : EnvAgrees L cid tid env := envAgrees_cutIterEnv cuts L cid tid none 0
  obtain ⟨hgd, hw2_b, hw2_i, hw2_h, hw2_d0, hw3_d0, _, _⟩ := eval_w2_w3_common F hSafe he hcx htid_lt
  have hgRow_eq : 4 * (cid.x : ℤ) + (tid / 32 : ℕ) = (g : ℤ) := by dsimp only [cid, tid]; omega
  have hdiv_lq : (g : ℤ) / (sz.Lq : ℤ) = (b_f : ℤ) * (sz.H : ℤ) + (h_f : ℤ) := by
    have hgz : (g : ℤ) = (i_f : ℤ) + ((b_f : ℤ) * (sz.H : ℤ) + (h_f : ℤ)) * (sz.Lq : ℤ) := by
      dsimp only [g]; push_cast; ring
    have hi_lt : (i_f : ℤ) < (sz.Lq : ℤ) := by exact_mod_cast i_f.isLt
    have hlq_ne : (sz.Lq : ℤ) ≠ 0 := by omega
    rw [hgz, Int.add_mul_ediv_right _ _ hlq_ne, Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hi_lt, zero_add]
  have hrem_lq : (g : ℤ) % (sz.Lq : ℤ) = (i_f : ℤ) := by
    have hgz : (g : ℤ) = (i_f : ℤ) + ((b_f : ℤ) * (sz.H : ℤ) + (h_f : ℤ)) * (sz.Lq : ℤ) := by
      dsimp only [g]; push_cast; ring
    have hi_lt : (i_f : ℤ) < (sz.Lq : ℤ) := by exact_mod_cast i_f.isLt
    rw [hgz, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _) hi_lt]
  have hb_val : ((g : ℤ) / (sz.Lq : ℤ)) / (sz.H : ℤ) = (b_f : ℤ) := by
    have hh_lt : (h_f : ℤ) < (sz.H : ℤ) := by exact_mod_cast h_f.isLt
    have hh_ne : (sz.H : ℤ) ≠ 0 := by omega
    rw [hdiv_lq, add_comm, Int.add_mul_ediv_right _ _ hh_ne, Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hh_lt, zero_add]
  have hh_val : ((g : ℤ) / (sz.Lq : ℤ)) % (sz.H : ℤ) = (h_f : ℤ) := by
    have hh_lt : (h_f : ℤ) < (sz.H : ℤ) := by exact_mod_cast h_f.isLt
    rw [hdiv_lq, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _) hh_lt]
  rw [hgRow_eq, hb_val] at hw2_b
  rw [hgRow_eq, hrem_lq] at hw2_i
  rw [hgRow_eq, hh_val] at hw2_h
  rcases (by omega : ((d_f : ℕ) / 2) % 2 = 0 ∨ ((d_f : ℕ) / 2) % 2 = 1) with hd_ev | hd_od
  · obtain ⟨w2, hw2_mem, hw2_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
      ⟨_, List.mem_of_getElem? (i := 2) (by rw [summary_eq]; rfl), rfl⟩
    subst hw2_eq
    have hidx := indicesAt_4_eq (v := 0) hw2_b hw2_i hw2_h hw2_d0
    refine ⟨_, hw2_mem, rfl, cid, tid, 0, writerAt_x hw_cta (hw_t2 hd_ev), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
    change (ViewElem.indicesAt _ env M₀).map _ = _
    rw [hidx]
    simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, true_and, and_true]
    have hd_match : (((tid % 32) * 4 : ℕ) : ℤ) + (((d_f : ℤ) % 2).toNat : ℤ) = (d_f : ℤ) := by
      dsimp only [tid]; omega
    exact hd_match
  · obtain ⟨w3, hw3_mem, hw3_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
      ⟨_, List.mem_of_getElem? (i := 3) (by rw [summary_eq]; rfl), rfl⟩
    subst hw3_eq
    have hidx := indicesAt_4_eq (v := 0) hw2_b hw2_i hw2_h hw3_d0
    refine ⟨_, hw3_mem, rfl, cid, tid, 0, writerAt_x hw_cta (hw_t3 hd_od), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
    change (ViewElem.indicesAt _ env M₀).map _ = _
    rw [hidx]
    simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, true_and, and_true]
    have hd_match : (((tid % 32) * 4 + 2 : ℕ) : ℤ) + (((d_f : ℤ) % 2).toNat : ℤ) = (d_f : ℤ) := by
      dsimp only [tid]; omega
    exact hd_match

set_option maxHeartbeats 8000000 in
/-- Conditional `ElementsWrittenOn 1` (`output.softmax_lse`) under `SafeCombineAll`. -/
theorem lse_elements_written_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeCombineAll L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view, layout.outputs[1]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ summary.writes, w.elem.view = 1 ∧ ∃ cid t iter,
          w.writerAt L M₀ cuts idx.toInts = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
          LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter ∧
          HoldsIn (cutIterEnv cuts L cid t w.loop iter) M₀ w.guard ∧
          runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀).map
            (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro L M₀ sz s i cuts hSafe hL _ _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hpre
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  injection hview with hv_eq; subst hv_eq
  rcases idx with ⟨b_f, h_f, i_f, ⟨⟩⟩
  simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.Index.toInts, Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar]
  have hb_eq1 : sz.B = 1 := by have := b_f.isLt; have := hSafe.2.1; omega
  have hh_eq1 : sz.H = 1 := by have := h_f.isLt; have := hSafe.2.2.1; omega
  have hb0 : (b_f : ℕ) = 0 := by have := b_f.isLt; omega
  have hh0 : (h_f : ℕ) = 0 := by have := h_f.isLt; omega
  have hlq_31 : (sz.Lq : ℤ) < 2 ^ 31 := F.h_lq.2
  have hi_lq : (i_f : ℕ) < sz.Lq := i_f.isLt
  let cid : Dim3 := ⟨(i_f : ℕ) / 4, 0, 0⟩
  let tid : Nat := ((i_f : ℕ) % 4) * 32
  have hdiv4 : (sz.Lq : ℤ) % 4 = 0 := by
    have hd := hSafe.1.2.2.1
    simpa [hb_eq1, hh_eq1] using hd
  have hcx : cid.x < L.nctaid.x := by
    have hgx := F.hgx; rw [hb_eq1, hh_eq1] at hgx; dsimp only [cid]; omega
  have htid_lt : tid < 128 := by dsimp only [tid]; omega
  have hgrid : InGrid L summary.ntid cid tid := by
    rw [summary_ntid]
    exact ⟨hcx, by dsimp only [cid]; rw [F.hgy]; decide, by dsimp only [cid]; rw [F.hgz]; decide, htid_lt⟩
  obtain ⟨w0, hw0_mem, hw0_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
    ⟨_, List.mem_of_getElem? (i := 0) (by rw [summary_eq]; rfl), rfl⟩
  subst hw0_eq
  let wenv := withCutVal cuts (atIndices (launchEnv L) [(b_f : ℤ), (h_f : ℤ), (i_f : ℤ)])
  have hw_ag : EnvAgrees L ⟨0, 0, 0⟩ 0 wenv := ⟨rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨_, _, hc_both_w⟩ := eval_t1_c_both F hSafe.1.1 hSafe.1.2.1 hw_ag M₀
  have ho2 : evalInt wenv M₀ (.var (.outIndex 2)) = some (i_f : ℤ) := rfl
  have hoi2_m4 : evalInt wenv M₀ t22 = some ((4 * (i_f : ℕ) : ℕ) : ℤ) := by
    unfold t22
    rw [evalInt_mulLo64 (bas := .s) ho2 (evalInt_const wenv M₀ 4),
        show (i_f : ℤ) * 4 = ((4 * (i_f : ℕ) : ℕ) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have hw_cta_t : evalInt wenv M₀ t23 = some (((i_f : ℕ) / 4 : ℕ) : ℤ) := by
    unfold t23
    rw [evalInt_div_u64 16 hoi2_m4 (Nat.cast_nonneg _) (by omega) (by decide)]
    congr 1; omega
  have hoi2_r16 : evalInt wenv M₀ t26 = some ((4 * ((i_f : ℕ) % 4) : ℕ) : ℤ) := by
    unfold t26
    rw [evalInt_rem_u64 16 hoi2_m4 (Nat.cast_nonneg _) (by decide) (by decide)]
    congr 1; omega
  have hw_th_t : evalInt wenv M₀ t27 = some (tid : ℤ) := by
    unfold t27
    have hshr := evalInt_shr_u64 2 2 rfl (by decide) hoi2_r16 (Nat.cast_nonneg _) (by omega)
    rw [show ((4 * ((i_f : ℕ) % 4) : ℕ) : ℤ) / 2 ^ 2 = (((i_f : ℕ) % 4 : ℕ) : ℤ) by omega] at hshr
    have hand := evalInt_and_u64 3 hshr (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 3 by decide,
      nat_and_3_eq_mod ((i_f : ℕ) % 4) (Nat.mod_lt _ (by decide))] at hand
    have hshl := evalInt_shl64_lit (bas := .u) 5 5 rfl (by decide) hand
    rw [show (((i_f : ℕ) % 4 : ℕ) : ℤ) * 2 ^ 5 = (tid : ℤ) by dsimp only [tid]; push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega : (tid : ℤ) < 2 ^ 64)] at hshl
    have hor_w0 := evalInt_or_u64 (evalInt_const wenv M₀ 0) hshl (by decide) (by decide) (Nat.cast_nonneg _) (by omega)
    simp only [show (0 : ℤ).toNat = 0 by decide, Int.toNat_natCast, Nat.zero_or] at hor_w0
    have hor_w0 := evalInt_or_zero_right hor_w0 (by omega)
    exact hor_w0
  let env := cutIterEnv cuts L cid tid none 0
  have he : EnvAgrees L cid tid env := envAgrees_cutIterEnv cuts L cid tid none 0
  obtain ⟨ht1, _, hc_both⟩ := eval_t1_c_both F hSafe.1.1 hSafe.1.2.1 he M₀
  have ht0 : evalInt env M₀ t0 = some (if tid < 128 ∧ tid % 32 = 0 then 1 else 0) :=
    evalInt_tidOnly_of_all t0 (fun u => if u < 128 ∧ u % 32 = 0 then 1 else 0) rfl (by rfl) he.htid htid_lt
  have hgd : HoldsIn env M₀ (.app2 (.pbin .and) t0 t1) := by
    have hgd_ev := evalInt_pbin_and ht0 ht1
    rw [holdsIn_iff_evalInt hgd_ev]
    have ht_ok : tid < 128 ∧ tid % 32 = 0 := by dsimp only [tid]; omega
    simp [ht_ok]
  obtain ⟨_, _, hcx4_u64, hlq_u64, hh_u64, _, _, _⟩ := eval_cta_size_terms F hSafe.1 he M₀ hcx
  have htdivR_u64 : evalInt env M₀ t10 = some ((tid / 32 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t10 (fun u => ((u / 32 : ℕ) : ℤ)) rfl (by rfl) he.htid htid_lt
  have hg_ev : evalInt env M₀ t11 = some (4 * (cid.x : ℤ) + (tid / 32 : ℕ)) := by
    have := F.hcx_lim
    unfold t11
    rw [evalInt_add64 (bas := .s) hcx4_u64 htdivR_u64, Int.emod_eq_of_lt (by omega) (by omega)]
  have hg_val : 4 * (cid.x : ℤ) + (tid / 32 : ℕ) = (i_f : ℤ) := by dsimp only [cid, tid]; omega
  rw [hg_val] at hg_ev
  have hi_63 : (i_f : ℤ) < 2 ^ 63 := by omega
  have hlq_pos : 0 < (sz.Lq : ℤ) := by omega
  have hw0_div : evalInt env M₀ t13 = some 0 := by
    unfold t13
    rw [evalInt_div_s64_var hg_ev hlq_u64 (Nat.cast_nonneg _) hi_63 hlq_pos (by omega),
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hi_lq)]
  have hw0_rem : evalInt env M₀ t21 = some (i_f : ℤ) := by
    unfold t21
    rw [evalInt_rem_s64_var hg_ev hlq_u64 (Nat.cast_nonneg _) hi_63 hlq_pos (by omega),
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hi_lq)]
  have hb_br : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t13 t14) = some (b_f : ℤ) := by
    rw [evalInt_div_s64_var hw0_div hh_u64 (by decide) (by decide) (by omega) (by omega), Int.zero_ediv, hb0]; rfl
  have hh_br : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t13 t14) = some (h_f : ℤ) := by
    rw [evalInt_rem_s64_var hw0_div hh_u64 (by decide) (by decide) (by omega) (by omega), Int.zero_emod, hh0]; rfl
  refine ⟨_, hw0_mem, rfl, cid, tid, 0,
    writerAt_x (evalInt_selp_true hc_both_w hw_cta_t _) (evalInt_selp_true hc_both_w hw_th_t _),
    hgrid, rfl, hgd, by simp [runPos], ?_⟩
  have hidx := eval_w0_indices hc_both hb_br hh_br hw0_rem
  change (ViewElem.indicesAt _ env M₀).map _ = _
  rw [hidx]
  simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero]

theorem elements_written_under_safe :
    ∀ k : Nat, summary.isAtomicAccumView k = false →
      ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
        SafeCombineAll L M₀ sz →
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
              (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts := by
  intro k _ L M₀ sz s i cuts hSafe hL hM hS hpre hcuts layout hlay view hview idx
  rcases k with _ | _ | k
  · exact o_elements_written_under_safe L M₀ sz s i cuts hSafe.1 hL hM hS hpre hcuts layout hlay view hview idx
  · exact lse_elements_written_under_safe L M₀ sz s i cuts hSafe hL hM hS hpre hcuts layout hlay view hview idx
  · dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hl'; subst hl'; nomatch hview

/-- Full Structural Correctness Bundle under `SafeCombineAll`. -/
theorem all_structural_under_safe :
    summary.AllStructuralUnder (memSpec (𝕜 := 𝕜)) SafeCombineAll where
  view_forms := view_forms
  output_places := fun L M₀ M₁ sz s i cuts _ => output_places L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => cuts_hold L M₀ sz s i cuts
  writes_land := fun L M₀ sz s i cuts hSafe => writes_land_under_safe L M₀ sz s i cuts hSafe.1
  read_events_land := read_events_land_under_safe
  one_writer := fun L M₀ sz s i cuts _ => one_writer L M₀ sz s i cuts
  elements_written := elements_written_under_safe

end StructuralProofs

/-! ## 11. Concrete Upstream Bug #3190 Disproof (`not_writes_land_issue3190`) -/

section Issue3190Counterexample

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

private def paramMem3190 : Mem ℝ :=
  (((((((((((((((Mem.empty
    |>.wr 96  (some ⟨.w32, .int 1⟩))
    |>.wr 112 (some ⟨.w64, .int 16384⟩))
    |>.wr 120 (some ⟨.w64, .int 4096⟩))
    |>.wr 128 (some ⟨.w64, .int 128⟩))
    |>.wr 136 (some ⟨.w64, .int 128⟩))
    |>.wr 144 (some ⟨.w64, .int 128⟩))
    |>.wr 160 (some ⟨.w64, .int 24576⟩))
    |>.wr 168 (some ⟨.w64, .int 8192⟩))
    |>.wr 176 (some ⟨.w32, .int 1⟩))
    |>.wr 180 (some ⟨.w32, .int 1⟩))
    |>.wr 192 (some ⟨.w32, .int 128⟩))
    |>.wr 204 (some ⟨.w32, .int 128⟩))
    |>.wr 444 (some ⟨.w32, .int 2⟩))
    |>.wr 464 (some ⟨.w8,  .int 0⟩))
    |>.wr 465 (some ⟨.w8,  .int 0⟩))

private def L3190 : Launch ℝ := {
  param := paramMem3190
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

private def M3190 : Mem ℝ :=
  writeRange Mem.empty 4096 4 ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ 2048

private def sz3190 : Sizes := {
  Nsplit := 2, B := 1, H := 1, D := 128, Lq := 1
}

private def s3190 : (memSpec (𝕜 := ℝ)).State sz3190 := ()

private def i3190 : (memSpec (𝕜 := ℝ)).In sz3190 := {
  oaccum := fun _ _ _ _ _ => 0
  softmax_lseaccum := fun _ _ _ _ => ((0 : ℝ) : WithBot ℝ)
}

private theorem param3190_rd :
    paramMem3190.rd 96  = some ⟨.w32, .int 1⟩ ∧
    paramMem3190.rd 112 = some ⟨.w64, .int 16384⟩ ∧
    paramMem3190.rd 120 = some ⟨.w64, .int 4096⟩ ∧
    paramMem3190.rd 128 = some ⟨.w64, .int 128⟩ ∧
    paramMem3190.rd 136 = some ⟨.w64, .int 128⟩ ∧
    paramMem3190.rd 144 = some ⟨.w64, .int 128⟩ ∧
    paramMem3190.rd 160 = some ⟨.w64, .int 24576⟩ ∧
    paramMem3190.rd 168 = some ⟨.w64, .int 8192⟩ ∧
    paramMem3190.rd 176 = some ⟨.w32, .int 1⟩ ∧
    paramMem3190.rd 180 = some ⟨.w32, .int 1⟩ ∧
    paramMem3190.rd 192 = some ⟨.w32, .int 128⟩ ∧
    paramMem3190.rd 204 = some ⟨.w32, .int 128⟩ ∧
    paramMem3190.rd 444 = some ⟨.w32, .int 2⟩ ∧
    paramMem3190.rd 464 = some ⟨.w8,  .int 0⟩ ∧
    paramMem3190.rd 465 = some ⟨.w8,  .int 0⟩ := by
  simp only [paramMem3190, Mem.rd_wr_ne, Mem.rd_wr_eq, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self]

private theorem memIntFits_M3190 : MemIntFits M3190 := by
  intro a w z hload
  have hrd_num : ∀ (b : Addr) (c : Cell ℝ), M3190.rd b = some c →
      c = ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ := by
    intro b c hc
    unfold M3190 at hc
    rcases rd_writeRange_cases Mem.empty 4096 4 _ 2048 b with h | h
    · rw [h] at hc; exact Option.some.inj hc.symm
    · rw [h, Mem.rd_empty] at hc; nomatch hc
  unfold MemRead.load at hload
  have hor_split : ∀ {o1 o2 : Option (Val ℝ)}, (o1 <|> o2) = some (.int z) → o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases hrd : M3190.rd a with
    | none => simp [hrd] at h1
    | some c =>
      obtain rfl := hrd_num a c hrd
      simp [hrd] at h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2; simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2; cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? M3190 a hw' <;> simp only [hlo, Option.bind_some, Option.bind_none, reduceCtorEq] at h3
          cases hhi : MemRead.cellAt? M3190 (a + hw'.bytes) hw' <;> simp [hhi] at h3
      · rcases hor_split h45 with h4 | h5
        · obtain ⟨_, ⟨d, cw⟩, _, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp h4
          have hmem_w : (d, cw) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : ∃ d', d = d' + 1 := by
            cases w <;> simp only [Width.wider, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_w <;>
              rcases hmem_w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
          obtain ⟨d', rfl⟩ := hd_pos
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn; rw [Mem.memRead_rd] at hfn
          cases hrd : M3190.rd (a - a % cw.bytes) with
          | none => simp [hrd] at hfn
          | some c =>
            obtain rfl := hrd_num _ c hrd
            by_cases hcw : Width.w32 = cw <;> simp [hrd, hcw, Val.partAt, Val.intSliceAt] at hfn
        · have h5_unfold : MemRead.loadParts M3190 4 a w =
              (do let hw' ← w.half?
                  let v1 ← MemRead.cellAt? M3190 a hw' <|> MemRead.loadParts M3190 3 a hw'
                  let v2 ← MemRead.cellAt? M3190 (a + hw'.bytes) hw' <|> MemRead.loadParts M3190 3 (a + hw'.bytes) hw'
                  pure (v1.pair v2)) := rfl
          rw [h5_unfold] at h5
          cases hw : w.half? with
          | none => simp [hw] at h5
          | some hw' =>
            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h5
            cases hp1 : (MemRead.cellAt? M3190 a hw' <|> MemRead.loadParts M3190 3 a hw') <;>
              simp only [hp1, Option.bind_some, Option.bind_none, reduceCtorEq] at h5
            cases hp2 : (MemRead.cellAt? M3190 (a + hw'.bytes) hw' <|> MemRead.loadParts M3190 3 (a + hw'.bytes) hw') <;>
              simp [hp2] at h5

private theorem launchFits_L3190 : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3190 := by
  obtain ⟨r96, r112, r120, r128, r136, r144, r160, r168, r176, r180, _, r204, r444, r464, r465⟩ := param3190_rd
  refine ⟨rfl, by rw [summary_ntid]; rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  have mkp : ∀ {off : Nat} {w : Width} {z : ℤ},
      paramMem3190.rd off = some ⟨w, .int z⟩ → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L3190 off w ∧ 0 ≤ paramInt L3190 off w ∧ paramInt L3190 off w < 2 ^ w.bits := by
    intro off w z hrd hz0 hz1
    have hi := (intAt?_of_rd_int hrd).2
    exact ⟨by simp [ParamFits, L3190, hi],
      by simp [paramInt, L3190, Mem.intAt?, hi, hz0],
      by simp [paramInt, L3190, Mem.intAt?, hi, hz1]⟩
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (mkp r444 (by decide) (by decide))
  · exact Or.inl (mkp r96  (by decide) (by decide))
  · exact Or.inl (mkp r180 (by decide) (by decide))
  · exact Or.inl (mkp r176 (by decide) (by decide))
  · exact Or.inl (mkp r168 (by decide) (by decide))
  · exact Or.inl (mkp r120 (by decide) (by decide))
  · exact Or.inl (mkp r204 (by decide) (by decide))
  · exact Or.inl (mkp r464 (by decide) (by decide))
  · exact Or.inl (mkp r160 (by decide) (by decide))
  · exact Or.inl (mkp r465 (by decide) (by decide))
  · exact Or.inl (mkp r112 (by decide) (by decide))
  · exact Or.inl (mkp r128 (by decide) (by decide))
  · exact Or.inl (mkp r144 (by decide) (by decide))
  · exact Or.inl (mkp r136 (by decide) (by decide))

set_option maxHeartbeats 8000000 in
private theorem pre_3190 :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3190) params binding L3190).pre s3190 i3190 M3190 := by
  obtain ⟨r96, r112, r120, r128, r136, r144, r160, r168, r176, r180, r192, r204, r444, r464, r465⟩ := param3190_rd
  have i96  := (intAt?_of_rd_int r96).2
  have i112 := (intAt?_of_rd_int r112).2
  have i120 := (intAt?_of_rd_int r120).2
  have i128 := (intAt?_of_rd_int r128).2
  have i136 := (intAt?_of_rd_int r136).2
  have i144 := (intAt?_of_rd_int r144).2
  have i168 := (intAt?_of_rd_int r168).2
  have i176 := (intAt?_of_rd_int r176).2
  have i180 := (intAt?_of_rd_int r180).2
  have i192 := (intAt?_of_rd_int r192).2
  have i204 := (intAt?_of_rd_int r204).2
  have i444 := (intAt?_of_rd_int r444).2
  have i464 := (intAt?_of_rd_int r464).2
  have i465 := (intAt?_of_rd_int r465).2
  have hM_load : ∀ k < 2048, MemRead.load M3190 (4096 + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) :=
    fun k hk => load_of_rd_some (rd_writeRange_hit Mem.empty 4096 4 _ (by decide) 2048 k hk)
  have deref_fp32 : ∀ {e : Layout.Expr} {p : ℤ} {k : Nat},
      eval binding params L3190 M3190 e = some (.pointer p (.float .fp32)) →
      k < 2048 →
      p = 4096 + (k : ℤ) * 4 →
      SrcValue.Same (M3190[eval binding params L3190 M3190 e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
    intro e p k hev hk hp; subst hp
    have hpos_a : ¬ (4096 + (k : ℤ) * 4 < 0) := by omega
    have haddr_eq : (4096 + (k : ℤ) * 4).toNat = 4096 + k * 4 := by omega
    change SrcValue.Same (deref M3190 (eval binding params L3190 M3190 e)) _
    rw [hev]
    simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.fp32, SrcType.decode, hpos_a, haddr_eq, hM_load k hk, SrcValue.Same]
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec,
    Spec.Lowering.lower, sz3190, s3190, i3190, L3190]
  refine ⟨⟨fun _ _ _ _ _ => by unfold sigmaRange; norm_num,
           fun _ _ _ _ x hx => by
             have hx0 : (0 : ℝ) = x := WithBot.coe_eq_coe.mp hx
             subst hx0; unfold sigmaRange; constructor <;> norm_num⟩, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- oaccum
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟨s_v, hs_lt⟩, ⟨b_v, hb_lt⟩, ⟨h_v, hh_lt⟩, ⟨i_v, hi_lt⟩, ⟨d_v, hd_lt⟩, ⟨⟩⟩
    change s_v < 2 at hs_lt; change b_v < 1 at hb_lt; change h_v < 1 at hh_lt; change i_v < 1 at hi_lt; change d_v < 128 at hd_lt
    obtain rfl : b_v = 0 := by omega
    obtain rfl : h_v = 0 := by omega
    obtain rfl : i_v = 0 := by omega
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
    exact deref_fp32 (k := s_v * 128 + d_v)
      (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3190,
            signedBits, i120, i176, i96, i180, i204])
      (by omega) (by push_cast; ring)
  · -- softmax_lseaccum
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟨s_v, hs_lt⟩, ⟨b_v, hb_lt⟩, ⟨h_v, hh_lt⟩, ⟨i_v, hi_lt⟩, ⟨⟩⟩
    change s_v < 2 at hs_lt; change b_v < 1 at hb_lt; change h_v < 1 at hh_lt; change i_v < 1 at hi_lt
    obtain rfl : b_v = 0 := by omega
    obtain rfl : h_v = 0 := by omega
    obtain rfl : i_v = 0 := by omega
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_extendedReal, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_extendedReal, Spec.Lowering.Tolerance.elemHolds_none]
    exact deref_fp32 (k := 1024 + s_v)
      (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3190,
            signedBits, i168, i176, i96, i180])
      (by omega) (by push_cast; ring)
  all_goals
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      i96, i112, i120, i128, i136, i144, i176, i180, i192, i204, i444, i464, i465]
    try decide

set_option maxHeartbeats 8000000 in
/-- Disproof of unconditional `summary.WritesLand` over `ℝ` due to upstream Issue #3190:
for `B = 1, H = 1, Lq = 1, Nsplit = 2` (`unpadded_lse = 0`), thread `tid = 32` in CTA `⟨0, 0, 0⟩`
executes `W0` (`softmax_lse` store) without an `row < B * H * Lq` bounds check, writing out of bounds
at index `[1, 0, 0]` (`1 ≮ B = 1`, `hasBuffer = false`). -/
theorem not_writes_land_issue3190 : ¬ summary.WritesLand (memSpec (𝕜 := ℝ)) := by
  intro hWL
  have hS : (memSpec (𝕜 := ℝ)).Specialized L3190 := fun _ hd => nomatch hd
  have hcuts : summary.CutValSatisfies L3190 M3190 zeroCutVal :=
    summary.cutValSatisfies_of_nil (by rw [summary_eq])
  obtain ⟨w0, hw0_mem, hw0_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
    ⟨_, List.mem_of_getElem? (i := 0) (by rw [summary_eq]; rfl), rfl⟩
  have hland0 := hWL L3190 M3190 sz3190 s3190 i3190 zeroCutVal launchFits_L3190 memIntFits_M3190 hS pre_3190 hcuts w0 hw0_mem
  rw [hw0_eq] at hland0
  have hgrid : InGrid L3190 summary.ntid ⟨0, 0, 0⟩ 32 := by
    rw [summary_ntid]; exact ⟨by decide, by decide, by decide, by decide⟩
  have F := launch_pre_facts launchFits_L3190 pre_3190
  let env := cutIterEnv zeroCutVal L3190 ⟨0, 0, 0⟩ 32 none 0
  have he : EnvAgrees L3190 ⟨0, 0, 0⟩ 32 env := envAgrees_cutIterEnv zeroCutVal L3190 ⟨0, 0, 0⟩ 32 none 0
  have h464_0 : paramInt L3190 464 .w8 = 0 := by
    have hi := (intAt?_of_rd_int param3190_rd.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2
    simp [paramInt, L3190, Mem.intAt?, hi]
  have h465_0 : paramInt L3190 465 .w8 = 0 := by
    have hi := (intAt?_of_rd_int param3190_rd.2.2.2.2.2.2.2.2.2.2.2.2.2.2).2
    simp [paramInt, L3190, Mem.intAt?, hi]
  obtain ⟨ht1, _, hc_both⟩ := eval_t1_c_both F h464_0 h465_0 he M3190
  have ht0 : evalInt env M3190 t0 = some 1 := by
    have h := evalInt_tidOnly_of_all (M₀ := M3190) t0 (fun u => if u < 128 ∧ u % 32 = 0 then 1 else 0) rfl (by rfl) he.htid (by decide : 32 < 128)
    simpa using h
  have hgd : HoldsIn env M3190 (.app2 (.pbin .and) t0 t1) := by
    have h := evalInt_pbin_and ht0 ht1
    rw [holdsIn_iff_evalInt h]; decide
  have hcx_v : evalInt env M3190 (.var (.sreg .ctaidX)) = some 0 := rfl
  have hcx4_u64 : evalInt env M3190 t9 = some 0 := by
    unfold t9; rw [evalInt_mulLo64 (bas := .s) hcx_v (evalInt_const env M3190 4)]; rfl
  have hp96 : evalInt env M3190 (.var (.param 96 .w32)) = some 1 := by
    have hl := (intAt?_of_rd_int param3190_rd.1).1; exact evalInt_env_param he M3190 hl
  have hp180 : evalInt env M3190 (.var (.param 180 .w32)) = some 1 := by
    have hl := (intAt?_of_rd_int param3190_rd.2.2.2.2.2.2.2.2.2.1).1; exact evalInt_env_param he M3190 hl
  have hlq_u64 : evalInt env M3190 t12 = some 1 := by
    unfold t12; exact evalInt_cvt_s32_64_nonneg (sd := false) hp180 (by decide) (by decide)
  have hh_u64 : evalInt env M3190 t14 = some 1 := by
    unfold t14; exact evalInt_cvt_s32_64_nonneg (sd := false) hp96 (by decide) (by decide)
  have htdivR_u64 : evalInt env M3190 t10 = some 1 := by
    have h := evalInt_tidOnly_of_all (M₀ := M3190) t10 (fun u => ((u / 32 : ℕ) : ℤ)) rfl (by rfl) he.htid (by decide : 32 < 128)
    simpa using h
  have hg_ev : evalInt env M3190 t11 = some 1 := by
    unfold t11
    rw [evalInt_add64 (bas := .s) hcx4_u64 htdivR_u64]; rfl
  have hw0_div : evalInt env M3190 t13 = some 1 := by
    unfold t13; rw [evalInt_div_s64_var hg_ev hlq_u64 (by decide) (by decide) (by decide) (by decide)]; rfl
  have hw0_rem : evalInt env M3190 t21 = some 0 := by
    unfold t21; rw [evalInt_rem_s64_var hg_ev hlq_u64 (by decide) (by decide) (by decide) (by decide)]; rfl
  have hb_br : evalInt env M3190 (.app2 (.ibin .div ⟨.s, .w64⟩) t13 t14) = some 1 := by
    rw [evalInt_div_s64_var hw0_div hh_u64 (by decide) (by decide) (by decide) (by decide)]; rfl
  have hh_br : evalInt env M3190 (.app2 (.ibin .rem ⟨.s, .w64⟩) t13 t14) = some 0 := by
    rw [evalInt_rem_s64_var hw0_div hh_u64 (by decide) (by decide) (by decide) (by decide)]; rfl
  have hidx_ev := eval_w0_indices hc_both hb_br hh_br hw0_rem
  obtain ⟨layout, hlay, _, _⟩ := view_forms (𝕜 := ℝ) sz3190
  obtain ⟨-, hstep⟩ := hland0 ⟨0, 0, 0⟩ 32 hgrid
  obtain ⟨view, hv1, _, _, idx, hidx, _, _, hsp, -, hrun⟩ := hstep 0 rfl hgd layout hlay
  rw [hidx_ev, Option.some.injEq] at hidx; subst hidx
  rcases hrun with hrun | ⟨hbuf, -⟩
  · have hin := (hrun 0 hsp).1
    obtain ⟨view', hv1', _, _, hinSh, _⟩ := eval_lse_out_view (M₀ := M3190) F h464_0 h465_0 hlay
    rw [hv1, Option.some.injEq] at hv1'; subst hv1'
    simp only [bumpLast, Nat.cast_zero, add_zero] at hin
    have hbounds := (hinSh 1 0 0).mp hin
    dsimp only [sz3190] at hbounds
    omega
  · rw [hasBuffer_false_of_output L3190 hlay hv1] at hbuf; exact Bool.noConfusion hbuf

end Issue3190Counterexample

/-! ## 12. Axiom Audit -/

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms output_places
#print axioms one_writer
#print axioms writes_land_under_safe
#print axioms lseaccum_reads_land_under_safe
#print axioms read_events_land_under_safe
#print axioms o_elements_written_under_safe
#print axioms lse_elements_written_under_safe
#print axioms elements_written_under_safe
#print axioms all_structural_under_safe
#print axioms not_writes_land_issue3190

end FA_2.flash_fwd_splitkv_combine_kernel.sm100_be367b91fd.Structural
