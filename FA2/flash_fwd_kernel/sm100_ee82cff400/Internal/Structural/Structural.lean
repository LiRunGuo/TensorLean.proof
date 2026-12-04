import FA2.flash_fwd_kernel.sm100_ee82cff400.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for `flash_fwd_kernel`
(`sm100_ee82cff400`, `Is_even_MN = true, Is_even_K = true, kBlockN = 64`). -/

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
open _ZN5flash16flash_fwd_kernelI23Flash_fwd_kernel_traitsILi128ELi128ELi64ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi128ELi64ELi4ES3_EELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_kernel_spec)

namespace FA_2.flash_fwd_kernel.sm100_ee82cff400.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)
private def t1 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (t0))
private def t2 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)) (SymTerm.const 0)))
private def t3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)) (SymTerm.const 48)
private def t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)) (SymTerm.const 7)
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t3) (t4)
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (t0)
private def t7 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))
private def t8 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 465 (Width.w8)))) (SymTerm.const 0)
private def t9 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w16 }) (t7) (SymTerm.const 0)) (t8)
private def t10 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (t7) (SymTerm.const 0)
private def t11 : SymTerm := SymTerm.app3 (Fn3.selp) (t8) (SymTerm.const 1) (SymTerm.var (Var.param 176 (Width.w32)))
private def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t9) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY))))) (SymTerm.const 0)) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t8) (SymTerm.app3 (Fn3.selp) (t10) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.var (Var.param 212 (Width.w32)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.var (Var.param 180 (Width.w32))))) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.app3 (Fn3.selp) (t9) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t8) (SymTerm.app3 (Fn3.selp) (t10) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.var (Var.param 96 (Width.w32)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 212 (Width.w32))) (SymTerm.var (Var.param 96 (Width.w32))))) (SymTerm.const 1)) (SymTerm.var (Var.sreg (SReg.ctaidY)))))))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t0) (t11)))
private def t13 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t14 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 464 (Width.w8))) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 465 (Width.w8))) (SymTerm.const 0))
private def t15 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 128)
private def t17 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t4)
private def t18 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t3)
private def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t16) (t17)) (t18)
private def t20 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 180 (Width.w32)))
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)) (SymTerm.const 4)
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4)
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 4)
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.const 512)
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.const 512)
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.const 2)) (SymTerm.const 7)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.const 6)) (SymTerm.const 3)) (SymTerm.const 5))) (SymTerm.const 0)
private def t27 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 128)
private def t28 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.const 4)) (SymTerm.const 0)
private def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.const 32)) (SymTerm.const 2)
private def t30 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t29) (SymTerm.const 0)
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.const 256)) (SymTerm.const 2)
private def t32 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.const 0)
private def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.const 8)
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 8) (t16)) (t17)) (t18)
private def t35 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t29) (SymTerm.const 1)
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t5) (SymTerm.const 64)
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t16)) (t17)) (t18)
private def t38 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.const 1)
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.const 72)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 72) (t16)) (t17)) (t18)
private def t41 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t42 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)) (SymTerm.const 56))
private def t43 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t44 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3))
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 128)) (t44)
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (t41)) (t42)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (t43))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t45) (SymTerm.var (Var.param 136 (Width.w64))))
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t46) (t46))
private def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 2)
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.const 256)
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 2)) (SymTerm.const 2)
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 2)) (SymTerm.const 2)
private def t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 4)) (SymTerm.const (-2)))
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.const 256)
private def t54 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t53) (SymTerm.const 1)) (SymTerm.const 15)) (SymTerm.const 3)
private def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t52) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t54)) (SymTerm.const 0)
private def t56 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t55) (SymTerm.const 128)
private def t57 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t53) (SymTerm.const 2)) (SymTerm.const 0)
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t53) (SymTerm.const 32)) (SymTerm.const 8)
private def t59 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 0)
private def t60 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t52) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t55) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t42)
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t52) (SymTerm.const 8)
private def t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t62) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t54)) (SymTerm.const 0)
private def t64 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t63) (SymTerm.const 128)
private def t65 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t62) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t63) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t47) (SymTerm.const 128)
private def t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t42)
private def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t52) (SymTerm.const 128)
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t54)) (SymTerm.const 0)
private def t70 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t69) (SymTerm.const 128)
private def t71 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t69) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 68) (t42)
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t52) (SymTerm.const 136)
private def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t73) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t54)) (SymTerm.const 0)
private def t75 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t74) (SymTerm.const 128)
private def t76 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t73) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t74) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t77 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (SymTerm.const 5)
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t47) (t77)
private def t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t45)
private def t80 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 1)
private def t81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t78) (SymTerm.const 128)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t78) (t77)
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t45)
private def t84 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 2)
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t82) (SymTerm.const 128)
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t82) (t77)
private def t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t45)
private def t88 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 3)
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t86) (SymTerm.const 128)
private def t90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t86) (t77)
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t45)
private def t92 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 4)
private def t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t90) (SymTerm.const 128)
private def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t90) (t77)
private def t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 80) (t45)
private def t96 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 5)
private def t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t94) (SymTerm.const 128)
private def t98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t94) (t77)
private def t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 96) (t45)
private def t100 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 6)
private def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t98) (SymTerm.const 128)
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t98) (t77)
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 112) (t45)
private def t104 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 7)
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t102) (SymTerm.const 128)
private def t106 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (SymTerm.const 0)
private def t107 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4)
private def t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (t107)
private def t109 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (SymTerm.const 0)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (t107)
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t41)) (t42)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 72 (Width.w64))) (t43))
private def t112 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t45) (SymTerm.var (Var.param 48 (Width.w64)))
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t111) (t112)
private def t114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t113) (t113))
private def t115 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.const 4)
private def t116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t112) (t115)
private def t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t111) (t116)
private def t118 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t117) (t117))
private def t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t116) (t115)
private def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t111) (t119)
private def t121 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t120) (t120))
private def t122 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t119) (t115)
private def t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t111) (t122)
private def t124 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t123) (t123))
private def t125 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t122) (t115)
private def t126 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t111) (t125)
private def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t126) (t126))
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t125) (t115)
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t111) (t128)
private def t130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t129) (t129))
private def t131 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t128) (t115)
private def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t111) (t131)
private def t133 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t132) (t132))
private def t134 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t111) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t131) (t115))
private def t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t134) (t134))
private def t136 : SymTerm := SymTerm.app3 (Fn3.selp) (t106) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t108))
private def t137 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t136)
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.var (Var.param 104 (Width.w32)))
private def t139 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t138)
private def t140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t137)) (t42)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t41))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t44))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (t139))
private def t141 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.const 6)
private def t142 : SymTerm := SymTerm.app3 (Fn3.selp) (t109) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 184 (Width.w32))) (t136)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 264 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.var (Var.param 188 (Width.w32))))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t110)) (t136))
private def t143 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t142) (SymTerm.const 63)
private def t144 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t143) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t143) (SymTerm.const 31)) (SymTerm.const 26))) (SymTerm.const 6)
private def t145 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t144) (SymTerm.const 4294967295))
private def t146 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t140) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t141) (t145))
private def t147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t146) (t146))
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 184 (Width.w32))) (SymTerm.const 63)) (SymTerm.const 64)
private def t149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t148)) (SymTerm.const 64)
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-64)) (t44)) (t149)
private def t151 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t138)
private def t152 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.const 4)
private def t153 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t146) (t152)
private def t154 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t153) (t153))
private def t155 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-48)) (t44)) (t149)
private def t156 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t153) (t152)
private def t157 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t156) (t156))
private def t158 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-32)) (t44)) (t149)
private def t159 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t156) (t152)
private def t160 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t159) (t159))
private def t161 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-16)) (t44)) (t149)
private def t162 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t41)
private def t163 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 88 (Width.w64))) (t139)
private def t164 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t145)) (SymTerm.const 6)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t137)) (t42)) (t162)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t44))) (t163))
private def t165 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t164) (t164))
private def t166 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.const 4)
private def t167 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t164) (t166)
private def t168 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t167) (t167))
private def t169 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t167) (t166)
private def t170 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t169) (t169))
private def t171 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t169) (t166)
private def t172 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t171) (t171))
private def t173 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t142) (SymTerm.const 65)))
private def t174 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t144) (SymTerm.const 4294967294)
private def t175 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t141) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t174))) (t140)
private def t176 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t175) (t175))
private def t177 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t148) (SymTerm.const 4294967294))) (SymTerm.const 64)
private def t178 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t44) (t177)
private def t179 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t175) (t152)
private def t180 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t179) (t179))
private def t181 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t44)) (t177)
private def t182 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t179) (t152)
private def t183 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t182) (t182))
private def t184 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t44)) (t177)
private def t185 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t182) (t152)
private def t186 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t185) (t185))
private def t187 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t44)) (t177)
private def t188 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t174) (SymTerm.const 64))) (t137))) (t163)) (t162)) (t42)
private def t189 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t188) (t188))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.const 7))))
private def t190 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t144) (SymTerm.const 4294967293)
private def t191 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t190) (SymTerm.const 1))
private def t192 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t191)
private def t193 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t192) (SymTerm.const 1)
private def t194 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t191) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t192))) (SymTerm.const (-2147483648))
private def t195 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const (-64))
private def t196 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t195) (t44)) (t177)
private def t197 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t189) (SymTerm.const 128)
private def t198 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.const 5)) (SymTerm.const 18446744073709551488)
private def t199 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t197) (t198)
private def t200 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t195)) (t44)) (t177)
private def t201 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t199) (SymTerm.const 128)
private def t202 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t201) (t198)
private def t203 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t195)) (t44)) (t177)
private def t204 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t202) (SymTerm.const 128)
private def t205 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t204) (t198)
private def t206 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t195)) (t44)) (t177)
private def t207 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1))
private def t208 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t190) (t207)
private def t209 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t173) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t208) (SymTerm.const 4294967295)))
private def t210 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t208))) (SymTerm.const 6)) (t140)
private def t211 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t210) (t210))
private def t212 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t148) (SymTerm.const 4294967293)) (t207))) (SymTerm.const 64)
private def t213 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t212) (t44)
private def t214 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t210) (t152)
private def t215 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t214) (t214))
private def t216 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t212)) (t44)
private def t217 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t214) (t152)
private def t218 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t217) (t217))
private def t219 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t212)) (t44)
private def t220 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t217) (t152)
private def t221 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t220) (t220))
private def t222 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t212)) (t44)

private theorem summary_eq : summary =
  { ntid := 128
    params := [(240, Width.w64), (248, Width.w64), (180, Width.w32), (0, Width.w64), (24, Width.w64), (72, Width.w64), (48, Width.w64), (8, Width.w64), (56, Width.w64), (32, Width.w64), (80, Width.w64), (104, Width.w32), (184, Width.w32), (264, Width.w64), (188, Width.w32), (16, Width.w64), (64, Width.w64), (40, Width.w64), (88, Width.w64), (160, Width.w64), (464, Width.w8), (465, Width.w8), (212, Width.w32), (176, Width.w32), (96, Width.w32), (112, Width.w64), (128, Width.w64), (144, Width.w64), (136, Width.w64), (224, Width.w64), (232, Width.w64)]
    writes := [
  { site := 2720
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t5) (t6)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t5) (t11)))) (SymTerm.const 2))
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t13, SymTerm.app3 (Fn3.selp) (t14) (t15) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t19) (t20))), SymTerm.app3 (Fn3.selp) (t14) (t19) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t19) (t20))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t21), (Var.sreg (SReg.ctaidY), t22), (Var.sreg (SReg.ctaidX), t24)]
    writerThread := t26
    writerInst := []
    writerDomain := [t27, t28, t30, t32] },
  { site := 2729
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t33) (t6)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t33) (t11)))) (SymTerm.const 2))
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t13, SymTerm.app3 (Fn3.selp) (t14) (t15) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t34) (t20))), SymTerm.app3 (Fn3.selp) (t14) (t34) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t34) (t20))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t21), (Var.sreg (SReg.ctaidY), t22), (Var.sreg (SReg.ctaidX), t24)]
    writerThread := t26
    writerInst := []
    writerDomain := [t27, t28, t35, t32] },
  { site := 2738
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t36) (t6)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t36) (t11)))) (SymTerm.const 2))
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t13, SymTerm.app3 (Fn3.selp) (t14) (t15) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t37) (t20))), SymTerm.app3 (Fn3.selp) (t14) (t37) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t37) (t20))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t21), (Var.sreg (SReg.ctaidY), t22), (Var.sreg (SReg.ctaidX), t24)]
    writerThread := t26
    writerInst := []
    writerDomain := [t27, t28, t30, t38] },
  { site := 2747
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t39) (t6)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t39) (t11)))) (SymTerm.const 2))
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t13, SymTerm.app3 (Fn3.selp) (t14) (t15) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t40) (t20))), SymTerm.app3 (Fn3.selp) (t14) (t40) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t40) (t20))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t21), (Var.sreg (SReg.ctaidY), t22), (Var.sreg (SReg.ctaidX), t24)]
    writerThread := t26
    writerInst := []
    writerDomain := [t27, t28, t35, t38] },
  { site := 2761
    guard := t1
    addr := t47
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t55
    writerInst := []
    writerDomain := [t56, t57, t59, t60] },
  { site := 2761
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t47) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t63
    writerInst := []
    writerDomain := [t64, t57, t59, t65] },
  { site := 2762
    guard := t1
    addr := t66
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t69
    writerInst := []
    writerDomain := [t70, t57, t59, t71] },
  { site := 2762
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t66) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t74
    writerInst := []
    writerDomain := [t75, t57, t59, t76] },
  { site := 2765
    guard := t1
    addr := t78
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t55
    writerInst := []
    writerDomain := [t56, t57, t80, t60] },
  { site := 2765
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t78) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t63
    writerInst := []
    writerDomain := [t64, t57, t80, t65] },
  { site := 2766
    guard := t1
    addr := t81
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t69
    writerInst := []
    writerDomain := [t70, t57, t80, t71] },
  { site := 2766
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t81) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t74
    writerInst := []
    writerDomain := [t75, t57, t80, t76] },
  { site := 2768
    guard := t1
    addr := t82
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t55
    writerInst := []
    writerDomain := [t56, t57, t84, t60] },
  { site := 2768
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t82) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t63
    writerInst := []
    writerDomain := [t64, t57, t84, t65] },
  { site := 2769
    guard := t1
    addr := t85
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t69
    writerInst := []
    writerDomain := [t70, t57, t84, t71] },
  { site := 2769
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t85) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t74
    writerInst := []
    writerDomain := [t75, t57, t84, t76] },
  { site := 2771
    guard := t1
    addr := t86
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t55
    writerInst := []
    writerDomain := [t56, t57, t88, t60] },
  { site := 2771
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t86) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t63
    writerInst := []
    writerDomain := [t64, t57, t88, t65] },
  { site := 2772
    guard := t1
    addr := t89
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t69
    writerInst := []
    writerDomain := [t70, t57, t88, t71] },
  { site := 2772
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t89) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t74
    writerInst := []
    writerDomain := [t75, t57, t88, t76] },
  { site := 2774
    guard := t1
    addr := t90
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t55
    writerInst := []
    writerDomain := [t56, t57, t92, t60] },
  { site := 2774
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t90) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t63
    writerInst := []
    writerDomain := [t64, t57, t92, t65] },
  { site := 2775
    guard := t1
    addr := t93
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t69
    writerInst := []
    writerDomain := [t70, t57, t92, t71] },
  { site := 2775
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t93) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t74
    writerInst := []
    writerDomain := [t75, t57, t92, t76] },
  { site := 2777
    guard := t1
    addr := t94
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t55
    writerInst := []
    writerDomain := [t56, t57, t96, t60] },
  { site := 2777
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t94) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t63
    writerInst := []
    writerDomain := [t64, t57, t96, t65] },
  { site := 2778
    guard := t1
    addr := t97
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t69
    writerInst := []
    writerDomain := [t70, t57, t96, t71] },
  { site := 2778
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t97) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t74
    writerInst := []
    writerDomain := [t75, t57, t96, t76] },
  { site := 2780
    guard := t1
    addr := t98
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t55
    writerInst := []
    writerDomain := [t56, t57, t100, t60] },
  { site := 2780
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t98) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t63
    writerInst := []
    writerDomain := [t64, t57, t100, t65] },
  { site := 2781
    guard := t1
    addr := t101
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t69
    writerInst := []
    writerDomain := [t70, t57, t100, t71] },
  { site := 2781
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t101) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t74
    writerInst := []
    writerDomain := [t75, t57, t100, t76] },
  { site := 2783
    guard := t1
    addr := t102
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t55
    writerInst := []
    writerDomain := [t56, t57, t104, t60] },
  { site := 2783
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t102) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t63
    writerInst := []
    writerDomain := [t64, t57, t104, t65] },
  { site := 2784
    guard := t1
    addr := t105
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t69
    writerInst := []
    writerDomain := [t70, t57, t104, t71] },
  { site := 2784
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t105) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t49), (Var.sreg (SReg.ctaidY), t50), (Var.sreg (SReg.ctaidZ), t51)]
    writerThread := t74
    writerInst := []
    writerDomain := [t75, t57, t104, t76] }
  ]
    reads := [
  { site := 11
    guard := SymTerm.app1 (Fn1.pnot) (t106)
    addr := t108
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 18
    guard := SymTerm.app1 (Fn1.pnot) (t109)
    addr := t110
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 117
    guard := t1
    addr := t114
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }) 8
    cells := [] },
  { site := 120
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t114) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 8
    cells := [] },
  { site := 127
    guard := t1
    addr := t118
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }) 8
    cells := [] },
  { site := 130
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t118) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 8
    cells := [] },
  { site := 136
    guard := t1
    addr := t121
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }) 8
    cells := [] },
  { site := 139
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t121) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 8
    cells := [] },
  { site := 145
    guard := t1
    addr := t124
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }) 8
    cells := [] },
  { site := 148
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t124) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 8
    cells := [] },
  { site := 154
    guard := t1
    addr := t127
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }) 8
    cells := [] },
  { site := 157
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t127) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 8
    cells := [] },
  { site := 163
    guard := t1
    addr := t130
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }) 8
    cells := [] },
  { site := 166
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t130) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 8
    cells := [] },
  { site := 172
    guard := t1
    addr := t133
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }) 8
    cells := [] },
  { site := 175
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t133) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 8
    cells := [] },
  { site := 181
    guard := t1
    addr := t135
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42] }) 8
    cells := [] },
  { site := 184
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t135) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 8
    cells := [] },
  { site := 192
    guard := t1
    addr := t147
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t150, t151, t42] }) 8
    cells := [] },
  { site := 195
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t147) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t150, t151, t67] }) 8
    cells := [] },
  { site := 200
    guard := t1
    addr := t154
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t155, t151, t42] }) 8
    cells := [] },
  { site := 203
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t154) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t155, t151, t67] }) 8
    cells := [] },
  { site := 208
    guard := t1
    addr := t157
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t158, t151, t42] }) 8
    cells := [] },
  { site := 211
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t157) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t158, t151, t67] }) 8
    cells := [] },
  { site := 216
    guard := t1
    addr := t160
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t161, t151, t42] }) 8
    cells := [] },
  { site := 219
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t160) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t161, t151, t67] }) 8
    cells := [] },
  { site := 229
    guard := t1
    addr := t165
    bytes := 16
    loop := none
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t150, t151, t42] }) 8
    cells := [] },
  { site := 232
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t165) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t150, t151, t67] }) 8
    cells := [] },
  { site := 237
    guard := t1
    addr := t168
    bytes := 16
    loop := none
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t155, t151, t42] }) 8
    cells := [] },
  { site := 240
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t168) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t155, t151, t67] }) 8
    cells := [] },
  { site := 245
    guard := t1
    addr := t170
    bytes := 16
    loop := none
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t158, t151, t42] }) 8
    cells := [] },
  { site := 248
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t170) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t158, t151, t67] }) 8
    cells := [] },
  { site := 253
    guard := t1
    addr := t172
    bytes := 16
    loop := none
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t161, t151, t42] }) 8
    cells := [] },
  { site := 256
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t172) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t161, t151, t67] }) 8
    cells := [] },
  { site := 502
    guard := t173
    addr := t176
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t151, t42] }) 8
    cells := [] },
  { site := 504
    guard := t173
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t176) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t151, t67] }) 8
    cells := [] },
  { site := 508
    guard := t173
    addr := t180
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t181, t151, t42] }) 8
    cells := [] },
  { site := 510
    guard := t173
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t180) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t181, t151, t67] }) 8
    cells := [] },
  { site := 514
    guard := t173
    addr := t183
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t184, t151, t42] }) 8
    cells := [] },
  { site := 516
    guard := t173
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t183) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t184, t151, t67] }) 8
    cells := [] },
  { site := 520
    guard := t173
    addr := t186
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t187, t151, t42] }) 8
    cells := [] },
  { site := 522
    guard := t173
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t186) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t187, t151, t67] }) 8
    cells := [] },
  { site := 1260
    guard := t173
    addr := t189
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t196, t151, t42] }) 8
    cells := [] },
  { site := 1262
    guard := t173
    addr := t197
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t196, t151, t67] }) 8
    cells := [] },
  { site := 1264
    guard := t173
    addr := t199
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t200, t151, t42] }) 8
    cells := [] },
  { site := 1266
    guard := t173
    addr := t201
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t200, t151, t67] }) 8
    cells := [] },
  { site := 1268
    guard := t173
    addr := t202
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t203, t151, t42] }) 8
    cells := [] },
  { site := 1270
    guard := t173
    addr := t204
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t203, t151, t67] }) 8
    cells := [] },
  { site := 1272
    guard := t173
    addr := t205
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t206, t151, t42] }) 8
    cells := [] },
  { site := 1274
    guard := t173
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t205) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t206, t151, t67] }) 8
    cells := [] },
  { site := 1483
    guard := t209
    addr := t211
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t213, t151, t42] }) 8
    cells := [] },
  { site := 1485
    guard := t209
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t211) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t213, t151, t67] }) 8
    cells := [] },
  { site := 1490
    guard := t209
    addr := t215
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t216, t151, t42] }) 8
    cells := [] },
  { site := 1492
    guard := t209
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t216, t151, t67] }) 8
    cells := [] },
  { site := 1496
    guard := t209
    addr := t218
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t219, t151, t42] }) 8
    cells := [] },
  { site := 1498
    guard := t209
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t218) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t219, t151, t67] }) 8
    cells := [] },
  { site := 1502
    guard := t209
    addr := t221
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t222, t151, t42] }) 8
    cells := [] },
  { site := 1504
    guard := t209
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t221) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t222, t151, t67] }) 8
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }
 := rfl

private theorem summary_ntid : summary.ntid = 128 := by
  rw [summary_eq]

private def kvReadLoop : LoopSummary :=
  { depth := 0, trips := t193, tripsHold := t194, site := 1163, entry := t173 }

/-! ## 2. Pure Arithmetic, Bitwise, `EvalMod64`, & `SymTerm` Combinators -/

section Helpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evalInt_tidOnly_of_all {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat}
    (u : SymTerm) (f : Nat → ℤ)
    (honly : isTidOnlyIntTerm u = true)
    (hall : ((List.range 128).all fun x => evalTidOnly x u == some (f x)) = true)
    (htid : env .tid = some (.int t)) (ht : t < 128) :
    evalInt env M₀ u = some (f t) := by
  have hev := beq_iff_eq.mp (List.all_eq_true.mp hall t (List.mem_range.mpr ht))
  simp [evalInt, evalVal_of_isTidOnly htid honly, hev]

private def isOutIdx3Only : SymTerm → Bool
  | .const _ => true
  | .var (.outIndex 3) => true
  | .app1 f a => (!f.isData) && isOutIdx3Only a
  | .app2 (.zbin _ _) a b | .app2 (.zcmp _) a b => isOutIdx3Only a && isOutIdx3Only b
  | .app2 f a b => (!f.isData) && (!isCutValueFn2 f) && isOutIdx3Only a && isOutIdx3Only b
  | .app3 .selp a b c => isOutIdx3Only a && isOutIdx3Only b && isOutIdx3Only c
  | _ => false

private def evalOutIdx3 (d : Nat) (u : SymTerm) : Option ℤ :=
  u.eval (fun v => if v == .outIndex 3 then some d else none)

private theorem evalInt_outIdx3_of_all {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {d : Nat}
    (u : SymTerm) (f : Nat → ℤ)
    (hall : ((List.range 128).all fun x => evalOutIdx3 x u == some (f x)) = true)
    (hd_env : env (.outIndex 3) = some (.int d)) (hd : d < 128) :
    evalInt env M₀ u = some (f d) := by
  have hev := beq_iff_eq.mp (List.all_eq_true.mp hall d (List.mem_range.mpr hd))
  have hv := SymTerm.evalVal_of_eval (env := fun v => if v == .outIndex 3 then some d else none)
    (envV := env) M₀
    (fun v z hvz => by
      by_cases h3 : v = .outIndex 3
      · subst h3; simp at hvz; subst hvz; exact hd_env
      · simp [beq_iff_eq, h3] at hvz)
    (fun _ _ _ hc => by simp at hc) u hev
  simp [evalInt, hv]

private theorem o_addr_mod8 {p bt sr sh r h d0 k : ℤ}
    (hp : p % 16 = 0) (hbt : 8 ∣ bt) (hsr : 8 ∣ sr) (hsh : 8 ∣ sh) (hd0 : 4 ∣ d0) :
    ((p + (bt + r * sr + h * sh + (d0 + k)) * 2) - k * 2) % 8 = 0 := by
  obtain ⟨qp, rfl⟩ : 16 ∣ p := Int.dvd_of_emod_eq_zero hp
  obtain ⟨qb, rfl⟩ := hbt; obtain ⟨qr, rfl⟩ := hsr; obtain ⟨qh, rfl⟩ := hsh; obtain ⟨qd, rfl⟩ := hd0
  have heq : (16 * qp + (8 * qb + r * (8 * qr) + h * (8 * qh) + (4 * qd + k)) * 2) - k * 2 =
      8 * (2 * qp + 2 * qb + 2 * r * qr + 2 * h * qh + qd) := by ring
  rw [heq, Int.mul_emod_right]

private theorem qkv_addr_mod16 {p bt sr sh r h d0 j : ℤ}
    (hp : p % 16 = 0) (hbt : 8 ∣ bt) (hsr : 8 ∣ sr) (hsh : 8 ∣ sh) (hd0 : 8 ∣ d0) :
    ((p + (bt + r * sr + h * sh + (d0 + j)) * 2) - j * 2) % 16 = 0 := by
  obtain ⟨qp, rfl⟩ : 16 ∣ p := Int.dvd_of_emod_eq_zero hp
  obtain ⟨qb, rfl⟩ := hbt; obtain ⟨qr, rfl⟩ := hsr; obtain ⟨qh, rfl⟩ := hsh; obtain ⟨qd, rfl⟩ := hd0
  have heq : (16 * qp + (8 * qb + r * (8 * qr) + h * (8 * qh) + (8 * qd + j)) * 2) - j * 2 =
      16 * (qp + qb + r * qr + h * qh + qd) := by ring
  rw [heq, Int.mul_emod_right]

private theorem signedBits_eq_of_nonneg {w : Width} {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ w.bits) (hy : 0 ≤ y) (heq : signedBits w x = y) :
    x < 2 ^ (w.bits - 1) ∧ x = y := by
  unfold signedBits at heq
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs at heq <;> omega

private theorem toSigned_zero_eq_zero_iff {w : Width} {x : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ w.bits) :
    (toSigned w x = toSigned w 0) ↔ x = 0 := by
  unfold toSigned
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs <;> omega

private theorem nat_and_3_eq_mod (x : Nat) : x &&& 3 = x % 4 := by
  rw [show (3 : Nat) = 2 ^ 2 - 2 ^ 0 by decide, nat_and_two_pow_sub_two_pow x 2 0 (by decide)]; simp

private theorem nat_and_7_eq_mod (x : Nat) : x &&& 7 = x % 8 := by
  rw [show (7 : Nat) = 2 ^ 3 - 2 ^ 0 by decide, nat_and_two_pow_sub_two_pow x 3 0 (by decide)]; simp

private theorem nat_and_15_eq_mod (x : Nat) : x &&& 15 = x % 16 := by
  rw [show (15 : Nat) = 2 ^ 4 - 2 ^ 0 by decide, nat_and_two_pow_sub_two_pow x 4 0 (by decide)]; simp

private theorem add_m1_mod32_eq (x : ℤ) : (x + 4294967295) % 2 ^ 32 = (x - 1) % 2 ^ 32 := by
  have h : x + 4294967295 = (x - 1) + 1 * 2 ^ 32 := by ring
  rw [h, Int.add_mul_emod_self_right]

private theorem add_m2_mod32_eq (x : ℤ) : (x + 4294967294) % 2 ^ 32 = (x - 2) % 2 ^ 32 := by
  have h : x + 4294967294 = (x - 2) + 1 * 2 ^ 32 := by ring
  rw [h, Int.add_mul_emod_self_right]

private theorem add_m1_mod32 {x : ℤ} (h0 : 1 ≤ x) (h1 : x ≤ 2 ^ 32) :
    (x + 4294967295) % 2 ^ 32 = x - 1 := by
  rw [add_m1_mod32_eq]; exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem add_m2_mod32 {x : ℤ} (h0 : 2 ≤ x) (h1 : x ≤ 2 ^ 32) :
    (x + 4294967294) % 2 ^ 32 = x - 2 := by
  rw [add_m2_mod32_eq]; exact Int.emod_eq_of_lt (by omega) (by omega)

private def isPureFn3 : Fn3 → Bool
  | .reduce .. | .familyReadOf .. | .wgElemOf .. => false
  | _ => true

private def isIterFree0 : SymTerm → Bool
  | .const _ | .unknown => true
  | .var (.iter 0) => false
  | .var _ => true
  | .app1 _ a => isIterFree0 a
  | .app2 _ a b => isIterFree0 a && isIterFree0 b
  | .app3 f a b c => isPureFn3 f && isIterFree0 a && isIterFree0 b && isIterFree0 c

private theorem tensorRef_cell_envAt {l : LoopSummary} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {iter : Nat} (t : TensorRef) (w : Width) (i j : ℤ) :
    t.cell (LoopSummary.envAt (some l) env iter) M₀ w i j = t.cell env M₀ w i j := by
  cases t with
  | tmap a => rfl
  | ptr p ss =>
    cases ss with
    | nil => rfl
    | cons s1 ss =>
      cases ss with
      | nil => rfl
      | cons s2 ss => cases ss <;> rfl

private theorem fn2_evalVal_envAt {l : LoopSummary} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {iter : Nat} (f : Fn2) (u v : Val 𝕜) :
    f.evalVal (LoopSummary.envAt (some l) env iter) M₀ u v = f.evalVal env M₀ u v := by
  unfold Fn2.evalVal
  split
  · exact tensorRef_cell_envAt _ _ _ _
  all_goals rfl

private theorem evalVal_iterFree0 {l : LoopSummary} (hl : l.depth = 0)
    (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (iter : Nat) :
    ∀ x : SymTerm, isIterFree0 x = true →
      x.evalVal (LoopSummary.envAt (some l) env iter) M₀ = x.evalVal env M₀
  | .const _, _ | .unknown, _ => rfl
  | .var v, h => by
    cases v with
    | iter d =>
      by_cases hd : d = 0
      · subst hd; simp [isIterFree0] at h
      · simp [SymTerm.evalVal, LoopSummary.envAt, hl, hd]
    | _ => simp [SymTerm.evalVal, LoopSummary.envAt]
  | .app1 f a, h => by
    simp only [isIterFree0] at h
    simp only [SymTerm.evalVal, evalVal_iterFree0 hl env M₀ iter a h]
  | .app2 f a b, h => by
    simp only [isIterFree0, Bool.and_eq_true] at h
    simp only [SymTerm.evalVal, evalVal_iterFree0 hl env M₀ iter a h.1,
      evalVal_iterFree0 hl env M₀ iter b h.2, fn2_evalVal_envAt f]
  | .app3 f a b c, h => by
    simp only [isIterFree0, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := h
    have ha' := evalVal_iterFree0 hl env M₀ iter a ha
    have hb' := evalVal_iterFree0 hl env M₀ iter b hb
    have hc' := evalVal_iterFree0 hl env M₀ iter c hc
    cases f with
    | reduce op k => simp [isPureFn3] at hf
    | familyReadOf g site fn => simp [isPureFn3] at hf
    | wgElemOf g site w => simp [isPureFn3] at hf
    | _ =>
      simp only [SymTerm.evalVal, ha', hb', hc']

private theorem evalInt_iter_eq {l : LoopSummary} (hl : l.depth = 0)
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter : Nat} {x : SymTerm} (hx : isIterFree0 x = true) :
    evalInt (LoopSummary.envAt (some l) env iter) M₀ x = evalInt env M₀ x := by
  simp [evalInt, evalVal_iterFree0 hl env M₀ iter x hx]

private theorem holdsIn_iter_eq {l : LoopSummary} (hl : l.depth = 0)
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter : Nat} {x : SymTerm} (hx : isIterFree0 x = true) :
    HoldsIn (LoopSummary.envAt (some l) env iter) M₀ x ↔ HoldsIn env M₀ x := by
  simp [HoldsIn, evalVal_iterFree0 hl env M₀ iter x hx]

private theorem scratch_pred1_false_of_ne {va vb : Val 𝕜} (h : va ≠ .int 1) :
    (Scratch.regs [va, vb]).pred 1 = false := by
  simp only [Scratch.regs, show ¬ (1 = 0) by decide, ↓reduceIte, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  exact beq_eq_false_iff_ne.mpr h

private theorem scratch_pred2_false_of_ne {va vb : Val 𝕜} (h : vb ≠ .int 1) :
    (Scratch.regs [va, vb]).pred 2 = false := by
  simp only [Scratch.regs, show ¬ (2 = 0) by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  exact beq_eq_false_iff_ne.mpr h

private theorem fn2_pbin_and_eq_one_iff {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {va vb : Val 𝕜}
    (h : Fn2.evalVal env M (.pbin .and) va vb = some (.int 1)) :
    va = .int 1 ∧ vb = .int 1 := by
  have hrun : ∀ u v : Val 𝕜,
      Scratch.run (.pbin .and ⟨0⟩ (.reg ⟨1⟩) (.reg ⟨2⟩)) .pred 0 [u, v] = some (.int 1) →
      u = .int 1 ∧ v = .int 1 := by
    intro u v hr
    refine ⟨?_, ?_⟩
    · by_contra hu
      simp [Scratch.run, Scratch.thread, exec, Thread.eval, RegFile.get, scratch_pred1_false_of_ne hu,
        Thread.set, Thread.next, RegFile.set, upd] at hr
    · by_contra hv
      simp [Scratch.run, Scratch.thread, exec, Thread.eval, RegFile.get, scratch_pred2_false_of_ne hv,
        Thread.set, Thread.next, RegFile.set, upd] at hr
  cases va with
  | int za =>
    cases vb with
    | int zb =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq, Val.int.injEq] at h
      split_ifs at h with hp
      · simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact ⟨congrArg Val.int hp.1, congrArg Val.int hp.2⟩
      · omega
    | num _ _ | pair _ _ => exact hrun _ _ h
  | num _ _ | pair _ _ =>
    cases vb <;> exact hrun _ _ h

private theorem holdsIn_and_left {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M (.app2 (.pbin .and) a b)) : HoldsIn env M a := by
  simp only [HoldsIn, SymTerm.evalVal, Option.bind_eq_bind] at h ⊢
  obtain ⟨va, ha, h'⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vb, hb, hp⟩ := Option.bind_eq_some_iff.mp h'
  rw [ha]; exact congrArg some (fn2_pbin_and_eq_one_iff hp).1

private theorem holdsIn_and_right {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M (.app2 (.pbin .and) a b)) : HoldsIn env M b := by
  simp only [HoldsIn, SymTerm.evalVal, Option.bind_eq_bind] at h ⊢
  obtain ⟨va, ha, h'⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vb, hb, hp⟩ := Option.bind_eq_some_iff.mp h'
  rw [hb]; exact congrArg some (fn2_pbin_and_eq_one_iff hp).2

private theorem evalInt_outIdx3_cond {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {d : Nat}
    (u : SymTerm) (q : Nat) (f : Nat → ℤ)
    (hall : ((List.range 128).all fun x =>
      (!(((if x < 64 then 0 else 2) + ((x % 8) / 4)) == q)) || evalOutIdx3 x u == some (f x)) = true)
    (hd_env : env (.outIndex 3) = some (.int d)) (hd : d < 128)
    (hq : (if d < 64 then 0 else 2) + ((d % 8) / 4) = q) :
    evalInt env M₀ u = some (f d) := by
  have hmem := List.all_eq_true.mp hall d (List.mem_range.mpr hd)
  simp only [hq, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hmem
  have hv := SymTerm.evalVal_of_eval (env := fun v => if v == .outIndex 3 then some d else none)
    (envV := env) M₀
    (fun v z hvz => by
      by_cases h3 : v = .outIndex 3
      · subst h3; simp at hvz; subst hvz; exact hd_env
      · simp [beq_iff_eq, h3] at hvz)
    (fun _ _ _ hc => by simp at hc) u hmem
  simp [evalInt, hv]

private theorem idx_aligned_1_of_cons {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : Nat}
    {a : SymTerm} {rest : List SymTerm} {idx : List ℤ}
    (h : (ViewElem.mk v (a :: rest)).indicesAt env M₀ = some idx) :
    idx ≠ [] ∧ (1 : ℤ) ∣ idx.getLastD 0 := by
  simp only [ViewElem.indicesAt, List.mapM_cons, Option.bind_eq_bind] at h
  rcases ha : evalInt env M₀ a with _ | va <;> simp [ha] at h
  rcases hr : rest.mapM (evalInt env M₀) with _ | vr <;> simp [hr] at h
  subst h; exact ⟨List.cons_ne_nil _ _, one_dvd _⟩

private theorem idx_aligned_4_of_4 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : Nat}
    {a b c d : SymTerm} {vd : ℤ} {idx : List ℤ}
    (hd : evalInt env M₀ d = some vd) (hdvd : (4 : ℤ) ∣ vd)
    (h : (ViewElem.mk v [a, b, c, d]).indicesAt env M₀ = some idx) :
    idx ≠ [] ∧ (4 : ℤ) ∣ idx.getLastD 0 := by
  simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind] at h
  rcases ha : evalInt env M₀ a with _ | va <;> simp [ha] at h
  rcases hb : evalInt env M₀ b with _ | vb <;> simp [hb] at h
  rcases hc : evalInt env M₀ c with _ | vc <;> simp [hc] at h
  simp only [hd, Option.bind_some, Option.some.injEq] at h
  subst h; exact ⟨List.cons_ne_nil _ _, hdvd⟩

end Helpers

/-! ## 3. Unconditional `launch_fits_of_cuda`, `view_forms`, & `output_places` -/

section StructuralProofs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private structure EnvAgrees' (L : Launch 𝕜) (cid : Dim3) (t : Nat) (env : Var → Option (Val 𝕜)) : Prop where
  htid : env .tid = some (.int t)
  hcx_v : env (.sreg .ctaidX) = some (.int cid.x)
  hcy_v : env (.sreg .ctaidY) = some (.int cid.y)
  hcz_v : env (.sreg .ctaidZ) = some (.int cid.z)
  hpar : ∀ off w, env (.param off w) = MemRead.load L.param off w

private abbrev EnvAgrees (L : Launch 𝕜) (cid : Dim3) (t : Nat) (env : Var → Option (Val 𝕜)) : Prop :=
  EnvAgrees' L cid t env

private theorem EnvAgrees'.hcx {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) {M : Mem 𝕜} :
    evalInt env M (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.hcx_v]

private theorem EnvAgrees'.hcy {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) {M : Mem 𝕜} :
    evalInt env M (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.hcy_v]

private theorem EnvAgrees'.hcz {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) {M : Mem 𝕜} :
    evalInt env M (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
  simp [evalInt, SymTerm.evalVal, he.hcz_v]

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

private theorem evalInt_setp_eq0_s16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx : x < 32768) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w16⟩) a (.const 0)) = some (if x = 0 then 1 else 0) := by
  simpa only [Cmp.eval, decide_eq_true_eq, toSigned_w16_of_lt hx, show toSigned .w16 0 = 0 by decide] using
    evalInt_setp_s16 (c := .eq) ha (evalInt_const env M 0)

private theorem mul_B_lt_of_bhq {B H Q x : ℤ}
    (hB : 0 < B) (hH : 1 ≤ H) (hx0 : 0 ≤ x) (hxQ : x ≤ Q) (hbhq : B * H * Q < 2 ^ 31) :
    B * x < 2 ^ 31 ∧ x * B < 2 ^ 31 := by
  have hQ0 : 0 ≤ Q := le_trans hx0 hxQ
  have h1 : B * x ≤ B * Q := mul_le_mul_of_nonneg_left hxQ (le_of_lt hB)
  have h2 : B * Q ≤ B * H * Q := by
    have : B * 1 ≤ B * H := mul_le_mul_of_nonneg_left hH (le_of_lt hB)
    nlinarith
  exact ⟨by linarith, by linarith⟩

private theorem lse_row_lt_of_bhq {B H Q y z : ℤ}
    (hQ : 0 ≤ Q) (hy0 : 0 ≤ y) (hyB : y + 1 ≤ B) (hz0 : 0 ≤ z) (hzH : z + 1 ≤ H)
    (hbhq : B * H * Q < 2 ^ 31) :
    Q * H < 2 ^ 31 ∧ (Q * H) * y < 2 ^ 31 ∧ Q * z + (Q * H) * y < 2 ^ 31 := by
  have hH1 : 1 ≤ H := by omega
  have hQH_nn : 0 ≤ Q * H := mul_nonneg hQ (by omega)
  have h1 : Q * H * 1 ≤ Q * H * B := mul_le_mul_of_nonneg_left (by omega) hQH_nn
  have h2 : (Q * H) * y ≤ (Q * H) * (B - 1) := mul_le_mul_of_nonneg_left (by omega) hQH_nn
  have h3 : Q * z ≤ Q * (H - 1) := mul_le_mul_of_nonneg_left (by omega) hQ
  have h4 : (Q * H) * B = B * H * Q := by ring
  have h5 : Q * (H - 1) + (Q * H) * (B - 1) = B * H * Q - Q := by ring
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem evalInt_setp_lt32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hx : x < 2147483648) (hy : y < 2147483648) :
    evalInt env M (.app2 (.setp .lt ⟨.s, .w32⟩) a b) = some (if x < y then 1 else 0) := by
  simpa only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hx, toSigned_w32_of_lt hy] using evalInt_setp_s32 (c := .lt) ha hb

private theorem evalInt_setp_ge32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hx : x < 2147483648) (hy : y < 2147483648) :
    evalInt env M (.app2 (.setp .ge ⟨.s, .w32⟩) a b) = some (if x ≥ y then 1 else 0) := by
  have h := evalInt_setp_s32 (c := .ge) ha hb
  simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hx, toSigned_w32_of_lt hy] at h
  split_ifs at h ⊢ <;> first | exact h | omega

private theorem evalInt_setp_gt32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hx : x < 2147483648) (hy : y < 2147483648) :
    evalInt env M (.app2 (.setp .gt ⟨.s, .w32⟩) a b) = some (if x > y then 1 else 0) := by
  have h := evalInt_setp_s32 (c := .gt) ha hb
  simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hx, toSigned_w32_of_lt hy] at h
  split_ifs at h ⊢ <;> first | exact h | omega

private theorem evalInt_cvt_u8_u16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 8) :
    evalInt env M (.app1 (.cvt false .w8 false .w16 .w16) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, false_and, ↓reduceIte,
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

private theorem evalInt_pnot_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {P : Prop} [Decidable P]
    (ha : evalInt env M a = some (if P then 1 else 0)) :
    evalInt env M (.app1 .pnot a) = some (if ¬ P then 1 else 0) := by
  have h := evalInt_pnot ha; split_ifs at h ⊢ <;> first | exact h | omega

private theorem evalInt_and_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : evalInt env M a = some (if P then 1 else 0)) (hb : evalInt env M b = some (if Q then 1 else 0)) :
    evalInt env M (.app2 (.pbin .and) a b) = some (if P ∧ Q then 1 else 0) := by
  have h := evalInt_pbin_and ha hb; split_ifs at h ⊢ <;> first | simpa using h | tauto

private theorem evalInt_or_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : evalInt env M a = some (if P then 1 else 0)) (hb : evalInt env M b = some (if Q then 1 else 0)) :
    evalInt env M (.app2 (.pbin .or) a b) = some (if P ∨ Q then 1 else 0) := by
  have h := evalInt_pbin_or ha hb; split_ifs at h ⊢ <;> first | simpa using h | tauto

private theorem holdsIn_of_evalInt_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {P : Prop} [Decidable P]
    (ha : evalInt env M a = some (if P then 1 else 0)) (h : HoldsIn env M a) : P := by
  rw [holdsIn_iff_evalInt ha] at h; split_ifs at h with hp; exact hp; omega

private theorem holdsIn_mk_evalInt_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {P : Prop} [Decidable P]
    (ha : evalInt env M a = some (if P then 1 else 0)) (hp : P) : HoldsIn env M a := by
  rw [holdsIn_iff_evalInt ha]; simp [hp]

private theorem evalVal_selp_true {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm}
    (hc : c.evalVal env M = some (.int 1)) :
    (SymTerm.app3 .selp c a b).evalVal env M = a.evalVal env M := by
  simp [SymTerm.evalVal, hc]

private theorem evalVal_selp_ne_one {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {z : ℤ}
    (hc : c.evalVal env M = some (.int z)) (hne : z ≠ 1) :
    (SymTerm.app3 .selp c a b).evalVal env M = b.evalVal env M := by
  simp [SymTerm.evalVal, hc, hne]

private theorem evalInt_selp_true {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a : SymTerm} {v : ℤ}
    (hc : evalInt env M c = some 1) (ha : evalInt env M a = some v) (b : SymTerm) :
    evalInt env M (.app3 .selp c a b) = some v := by
  rw [evalInt, evalVal_selp_true (evalVal_of_evalInt hc), ← evalInt]; exact ha

private theorem evalInt_selp_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {v : ℤ}
    (hc : evalInt env M c = some 0) (hb : evalInt env M b = some v) :
    evalInt env M (.app3 .selp c a b) = some v := by
  rw [evalInt, evalVal_selp_ne_one (evalVal_of_evalInt hc) (by decide), ← evalInt]; exact hb

private theorem evalInt_cvt_s32_64_nonneg {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {sd : Bool} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 sd .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1,
      Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_add32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x + y) (h1 : x + y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some (x + y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_add, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

private theorem evalInt_add32_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some ((x + y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_add, Width.bits, Option.map_some]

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

private theorem evalInt_madLo32_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z)
    (h0 : 0 ≤ x * y + z) (h1 : x * y + z < 2 ^ 32) :
    evalInt env M (.app3 (.madLo ⟨bas, .w32⟩) a b c) = some (x * y + z) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madLo, Fn3.eval, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 h1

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
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .or ⟨.u, .w64⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hy0 hyl]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_or_zero_right {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : evalInt env M a = some (x : ℤ)) (hx : (x : ℤ) < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .or ⟨.u, .w64⟩) a (.const 0)) = some (x : ℤ) := by
  have hor := evalInt_or_u64 ha (evalInt_const env M 0) (Nat.cast_nonneg _) hx (by decide) (by decide)
  simpa only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 by decide, Nat.or_zero] using hor

private theorem evalInt_max_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 63) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 63) :
    evalInt env M (.app2 (.ibin .max ⟨.s, .w64⟩) a b) = some (Max.max x y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    toSigned_w64_of_lt hx1, toSigned_w64_of_lt hy1, ↓reduceIte, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (le_max_of_le_left hx0) (max_lt (by omega) (by omega))

private theorem evalInt_initCell_w32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {p z : ℤ}
    (ha : evalInt env M a = some p) (hp0 : 0 ≤ p) (hl : MemRead.load M p.toNat .w32 = some (.int z)) :
    evalInt env M (.app1 (.initCell .w32) a) = some z := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some, fn1_evalVal_initCell, hp0, ↓reduceIte]
  have hl' : M.load p.toNat .w32 = some (.int z) := hl
  rw [hl']

private theorem evalInt_cdiv_64_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) a
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) (.const 26)))
      (.const 6)) = some (x / 64) := by
  have hs31 : evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) = some 0 := by
    have ha_v := evalVal_of_evalInt ha
    have hc31 : SymTerm.evalVal env M (.const 31) = some (.int 31) := rfl
    dsimp only [evalInt]; rw [SymTerm.evalVal]
    simp only [Option.bind_eq_bind, ha_v, hc31,
      Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
      Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1, ↓reduceIte, Option.map_some, Option.some.injEq]
    have h0 : x / 2 ^ (min (31 : ℤ).toNat 32) = 0 := Int.ediv_eq_zero_of_lt hx0 hx1
    rw [h0]; rfl
  have hu : evalInt env M (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) (.const 26)) = some 0 := by
    have hs31_v := evalVal_of_evalInt hs31
    have hc_shr : SymTerm.evalVal env M (.const 26) = some (.int 26) := rfl
    dsimp only [evalInt]; rw [SymTerm.evalVal]
    simp only [Option.bind_eq_bind, hs31_v, hc_shr,
      Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
      reduceCtorEq, ↓reduceIte, Int.zero_emod, Int.zero_ediv, Option.map_some]
  have hadd := evalInt_add32_exact (bas := .s) ha hu (by omega) (by omega)
  rw [add_zero] at hadd
  have hadd_v := evalVal_of_evalInt hadd
  have hc_sh : SymTerm.evalVal env M (.const 6) = some (.int 6) := rfl
  dsimp only [evalInt]; rw [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, hadd_v, hc_sh,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
    Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hsh : min (6 : ℤ).toNat 32 = 6 := by decide
  rw [hsh, show (2 : ℤ) ^ 6 = 64 by decide]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by decide)) (lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega))

private theorem evalInt_zcmp {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zcmp c) a b) = some (if c.eval x y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, fn2_evalVal_zcmp]

private theorem evalInt_zbin_mul {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zbin .mul .int) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds]

private theorem evalInt_zbin_sub {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zbin .sub .int) a b) = some (x - y) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds]

private def Eval64 (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (u : SymTerm) (x : ℤ) : Prop :=
  ∃ z, evalInt env M u = some z ∧ z % 2 ^ 64 = x % 2 ^ 64

private abbrev EvalMod64 (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (u : SymTerm) (x : ℤ) : Prop :=
  evalInt env M u = some (x % 2 ^ 64)

private theorem eval64_of_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {u : SymTerm} {x : ℤ}
    (h : EvalMod64 env M u x) : Eval64 env M u x :=
  ⟨x % 2 ^ 64, h, Int.emod_emod _ _⟩

private theorem eval64_of_evalInt {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {u : SymTerm} {x : ℤ}
    (h : evalInt env M u = some x) : Eval64 env M u x :=
  ⟨x, h, rfl⟩

private theorem eval64_const (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (c : ℤ) :
    Eval64 env M (.const c) c :=
  ⟨c, rfl, rfl⟩

private theorem eval64_param {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (M : Mem 𝕜) {off : Nat} {z : ℤ}
    (hl : MemRead.load L.param off .w64 = some (.int z)) :
    Eval64 env M (.var (.param off .w64)) z :=
  ⟨z, evalInt_env_param he M hl, rfl⟩

private theorem eval64_stride {L : Launch 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (M : Mem 𝕜) {off : Nat} {z : ℤ}
    (hl : MemRead.load L.param off .w64 = some (.int z)) :
    Eval64 env M (.var (.param off .w64)) (signedBits .w64 z) :=
  ⟨z, evalInt_env_param he M hl, by rw [signedBits_eq_toSigned]; exact (toSigned_emod .w64 z).symm⟩

private theorem eval64_cvt_s32_signed {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {z x : ℤ}
    (ha : evalInt env M a = some z) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hmod : z % 2 ^ 32 = x % 2 ^ 32) :
    Eval64 env M (.app1 (.cvt true .w32 true .w64 .w64) a) x := by
  refine ⟨(x % 2 ^ 64), ?_, Int.emod_emod _ _⟩
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [hmod]
  have hts : toSigned .w32 (x % 2 ^ 32) = x := by unfold toSigned; simp [Width.bits]; split_ifs <;> omega
  rw [hts, Int.emod_emod]

private theorem evalMod64_add {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : Eval64 env M a x) (hb : Eval64 env M b y) :
    EvalMod64 env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) (x + y) := by
  obtain ⟨za, hza, hma⟩ := ha; obtain ⟨zb, hzb, hmb⟩ := hb
  rw [EvalMod64, evalInt_add64 (bas := bas) hza hzb, Int.add_emod, hma, hmb, ← Int.add_emod]

private theorem evalMod64_sub {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : Eval64 env M a x) (hb : Eval64 env M b y) :
    EvalMod64 env M (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) (x - y) := by
  obtain ⟨za, hza, hma⟩ := ha; obtain ⟨zb, hzb, hmb⟩ := hb
  rw [EvalMod64, evalInt_sub64_mod (bas := bas) hza hzb, Int.sub_emod, hma, hmb, ← Int.sub_emod]

private theorem evalMod64_mulLo {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : Eval64 env M a x) (hb : Eval64 env M b y) :
    EvalMod64 env M (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) (x * y) := by
  obtain ⟨za, hza, hma⟩ := ha; obtain ⟨zb, hzb, hmb⟩ := hb
  rw [EvalMod64, evalInt_mulLo64 (bas := bas) hza hzb, Int.mul_emod, hma, hmb, ← Int.mul_emod]

private theorem evalMod64_shl {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a : SymTerm} {x : ℤ}
    (c : ℤ) (k : Nat) (hc : c = (k : ℤ)) (hk : k ≤ 64) (ha : Eval64 env M a x) :
    EvalMod64 env M (.app2 (.shl ⟨bas, .w64⟩) a (.const c)) (x * 2 ^ k) := by
  obtain ⟨za, hza, hma⟩ := ha
  rw [EvalMod64, evalInt_shl64_lit (bas := bas) c k hc hk hza, Int.mul_emod, hma, ← Int.mul_emod]

private theorem evalMod64_selp_true {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a : SymTerm} {x : ℤ}
    (hc : evalInt env M c = some 1) (ha : EvalMod64 env M a x) (b : SymTerm) :
    EvalMod64 env M (.app3 .selp c a b) x :=
  evalInt_selp_true hc ha b

private theorem evalMod64_selp_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {x : ℤ}
    (hc : evalInt env M c = some 0) (hb : EvalMod64 env M b x) :
    EvalMod64 env M (.app3 .selp c a b) x :=
  evalInt_selp_zero hc hb

private theorem evalMod64_selp_same {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {x : ℤ}
    (hc : ∃ z, evalInt env M c = some z) (ha : EvalMod64 env M a x) (hb : EvalMod64 env M b x) :
    EvalMod64 env M (.app3 .selp c a b) x := by
  obtain ⟨z, hz⟩ := hc
  by_cases h1 : z = 1
  · subst h1; exact evalInt_selp_true hz ha b
  · rw [EvalMod64, evalInt, evalVal_selp_ne_one (evalVal_of_evalInt hz) h1, ← evalInt]; exact hb

private theorem evalMod64_selp3_false3 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c1 c2 c3 x y : SymTerm} {ex : ℤ}
    (hc1 : ∃ z, evalInt env M c1 = some z) (hc2 : ∃ z, evalInt env M c2 = some z)
    (hc3 : evalInt env M c3 = some 0) (hx : EvalMod64 env M x ex) :
    EvalMod64 env M (.app3 .selp c1 x (.app3 .selp c2 x (.app3 .selp c3 y x))) ex :=
  evalMod64_selp_same hc1 hx (evalMod64_selp_same hc2 hx (evalMod64_selp_zero hc3 hx))

private theorem evalInt_of_evalMod64_eq {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {u : SymTerm} {x y : ℤ}
    (hm : EvalMod64 env M u x) (heq : x = y) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 64) :
    evalInt env M u = some y := by
  subst heq; rwa [EvalMod64, Int.emod_eq_of_lt hy0 hy1] at hm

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


private theorem evalInt_mulWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 32) :
    evalInt env M (.app2 (.mulWide ⟨.u, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) (by nlinarith)

private theorem evalInt_cvt_u64_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 hx1]

private theorem evalInt_or_b64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .or ⟨.b, .w64⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hy0 hyl]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_setp_lt_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp .lt ⟨.u, .w32⟩) a b) = some (if x < y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, reduceCtorEq, ↓reduceIte,
    Cmp.eval, decide_eq_true_eq, Option.map_some]

private theorem evalInt_setp_eq32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hx : x < 2147483648) (hy : y < 2147483648) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w32⟩) a b) = some (if x = y then 1 else 0) := by
  simpa only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hx, toSigned_w32_of_lt hy] using evalInt_setp_s32 (c := .eq) ha hb

private theorem evalInt_setp_eq_s32_m1 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w32⟩) a (.const 4294967295)) = some (if x = -1 then 1 else 0) := by
  have h := evalInt_setp_s32 (c := .eq) ha (evalInt_const env M 4294967295)
  have hts : toSigned .w32 x = x := by unfold toSigned; simp [Width.bits]; split_ifs <;> omega
  simpa only [Cmp.eval, hts, show toSigned .w32 4294967295 = -1 by decide, decide_eq_true_eq] using h

private theorem evalInt_setp_eq_s32_mod_m1 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {z x : ℤ}
    (ha : evalInt env M a = some z) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hmod : z = x % 2 ^ 32) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w32⟩) a (.const 4294967295)) = some (if x = -1 then 1 else 0) := by
  have h := evalInt_setp_s32 (c := .eq) ha (evalInt_const env M 4294967295)
  have hts : toSigned .w32 z = x := by
    subst hmod; unfold toSigned; simp [Width.bits]; split_ifs <;> omega
  simpa only [Cmp.eval, hts, show toSigned .w32 4294967295 = -1 by decide, decide_eq_true_eq] using h

private theorem evalMod64_of_evalInt_nonneg {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {u : SymTerm} {x : ℤ}
    (h : evalInt env M u = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) :
    EvalMod64 env M u x := by
  rw [EvalMod64, Int.emod_eq_of_lt hx0 hx1]; exact h

private theorem eval64_const_mod (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (c v : ℤ)
    (h : c % 2 ^ 64 = v % 2 ^ 64) :
    Eval64 env M (.const c) v := ⟨c, rfl, h⟩

private theorem add_m3_mod32_eq (x : ℤ) : (x + 4294967293) % 2 ^ 32 = (x - 3) % 2 ^ 32 := by
  have h : x + 4294967293 = (x - 3) + 2 ^ 32 * 1 := by ring
  rw [h, Int.add_mul_emod_self_left]

private theorem add_m3_mod32 {x : ℤ} (h0 : 3 ≤ x) (h1 : x ≤ 2 ^ 32) :
    (x + 4294967293) % 2 ^ 32 = x - 3 := by
  rw [add_m3_mod32_eq, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem evalMod64_selp_v_step {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c base sub1 step : SymTerm} {iter : Nat} {eb es : ℤ}
    (hc : evalInt env M c = some (if 1 ≤ iter then 1 else 0))
    (hbase : EvalMod64 env M base eb)
    (hstep : Eval64 env M step es)
    (hsub1 : 1 ≤ iter → Eval64 env M sub1 ((iter : ℤ) - 1)) :
    EvalMod64 env M
      (.app3 .selp c
        (.app2 (.ibin .sub ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩) base
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) sub1 (.app2 (.ibin .sub ⟨.s, .w64⟩) (.const 0) step)))
          step)
        base)
      (eb - (iter : ℤ) * es) := by
  by_cases hi1 : 1 ≤ iter
  · simp only [hi1, ↓reduceIte] at hc
    have hneg := evalMod64_sub (bas := .s) (eval64_const env M 0) hstep
    have hmul := evalMod64_mulLo (bas := .s) (hsub1 hi1) (eval64_of_mod hneg)
    have hadd := evalMod64_add (bas := .s) (eval64_of_mod hbase) (eval64_of_mod hmul)
    have hsub := evalMod64_sub (bas := .s) (eval64_of_mod hadd) hstep
    exact (evalMod64_selp_true hc hsub base).trans (by congr 1; congr 1; ring)
  · simp only [hi1, ↓reduceIte] at hc
    have hi0 : iter = 0 := by omega
    subst hi0
    exact (evalMod64_selp_zero hc hbase).trans (by simp)

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"params.leftpad_k", _, 240, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqused_k", _, 248, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_q", _, 180, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_ptr", _, 0, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_batch_stride", _, 24, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_head_stride", _, 72, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_row_stride", _, 48, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_ptr", _, 8, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_row_stride", _, 56, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_batch_stride", _, 32, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_head_stride", _, 80, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.h_h_k_ratio", _, 104, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_k", _, 184, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.knew_ptr", _, 264, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_knew", _, 188, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_ptr", _, 16, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_row_stride", _, 64, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_batch_stride", _, 40, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_head_stride", _, 88, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.softmax_lse_ptr", _, 160, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.unpadded_lse", _, 464, .bool, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlenq_ngroups_swapped", _, 465, .bool, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.total_q", _, 212, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.b", _, 176, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.h", _, 96, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_ptr", _, 112, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_batch_stride", _, 128, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_head_stride", _, 144, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_row_stride", _, 136, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.cu_seqlens_q", _, 224, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.cu_seqlens_k", _, 232, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

set_option maxHeartbeats 800000 in
theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, flash_fwd_kernel_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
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

private theorem hasBuffer_false_of_output (L : Launch 𝕜) {sz : Sizes} {layout}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k : Nat} {o} (ho : layout.outputs[k]? = some o) :
    o.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = false := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_kernel_spec] at hlay
  injection hlay with hl; subst hl
  rcases k with _ | _ | k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil] at ho
  · injection ho with ho'; subst ho'; rfl
  · injection ho with ho'; subst ho'; rfl
  · nomatch ho

/-- Unconditional `output_places` (`OutputPlaces`): all output views have `BufferCell = False`,
and in-shape writes are disjoint from `cellsRead` (`cu_seqlens_q`) by `OutputsApart`. -/
theorem output_places : summary.OutputPlaces (memSpec (𝕜 := 𝕜)) := by
  apply summary.outputPlaces_of_paddingApart (memSpec (𝕜 := 𝕜))
  intro w _ L _ sz _ _ _ _ _ _ _ _ layout hlay o ho _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbcell
  dsimp only [MemSpec.of, memSpec, flash_fwd_kernel_spec] at hlay
  injection hlay with hl; subst hl
  rcases hb : w.elem.view with _ | _ | k <;> rw [hb] at ho <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil] at ho
  · injection ho with ho'; subst ho'
    rcases hbcell with ⟨_, hbuf, _, _, _, _, _, hdims, _⟩ | ⟨_, _, _, halloc, _⟩
    · injection hbuf with hn; subst hn; nomatch hdims
    · nomatch halloc
  · injection ho with ho'; subst ho'
    rcases hbcell with ⟨_, hbuf, _, _, _, _, _, hdims, _⟩ | ⟨_, _, _, halloc, _⟩
    · injection hbuf with hn; subst hn; nomatch hdims
    · nomatch halloc
  · nomatch ho

/-! ## 4. Lowered Precondition Extraction, `BatchFacts`, & `Safe3162` -/

/-- Safe domain avoiding upstream Issue #3162 (32-bit signed `lse_offset` overflow on `softmax_lse`). -/
def Safe3162 (L : Launch 𝕜) (_M₀ : Mem 𝕜) (sz : Sizes) : Prop :=
  (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * paramInt L 180 .w32 < 2 ^ 31 ∧
  (paramInt L 464 .w8 ≠ 0 → paramInt L 465 .w8 = 0 →
    (sz.Hk * sz.G : ℤ) * paramInt L 212 .w32 < 2 ^ 31)

private def batchCuQ0 (L : Launch 𝕜) (M₀ : Mem 𝕜) (y : Nat) : ℤ :=
  if paramInt L 224 .w64 = 0 then 0
  else match MemRead.intAt? M₀ (paramInt L 224 .w64 + 4 * y).toNat .w32 with
    | some z => signedBits .w32 z
    | none => 0

private def batchLp (L : Launch 𝕜) (M₀ : Mem 𝕜) (y : Nat) : ℤ :=
  if paramInt L 240 .w64 = 0 then 0
  else match MemRead.intAt? M₀ (paramInt L 240 .w64 + 4 * y).toNat .w32 with
    | some z => signedBits .w32 z
    | none => 0

private def batchCuK0 (L : Launch 𝕜) (M₀ : Mem 𝕜) (y : Nat) : ℤ :=
  if paramInt L 232 .w64 = 0 then 0
  else match MemRead.intAt? M₀ (paramInt L 232 .w64 + 4 * y).toNat .w32 with
    | some z => signedBits .w32 z
    | none => 0

private structure BatchFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (b : Fin sz.B) : Prop where
  hlk_cap   : sz.seqlen_k b ≤ 131072
  hq_le     : (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32
  hq_eq     : paramInt L 224 .w64 = 0 → (sz.seqlen_q b : ℤ) = paramInt L 180 .w32
  hcu_q_mem : paramInt L 224 .w64 ≠ 0 → paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64
  hcu_q_bnd : 0 ≤ batchCuQ0 L M₀ b.1 ∧ batchCuQ0 L M₀ b.1 < 2 ^ 31
  hcu_q_cell : paramInt L 224 .w64 ≠ 0 →
    batchCuQ0 L M₀ b.1 + (sz.seqlen_q b : ℤ) ≤ paramInt L 212 .w32 ∧
    0 ≤ paramInt L 212 .w32 ∧ paramInt L 212 .w32 < 2 ^ 31 ∧
    MemRead.load M₀ (paramInt L 224 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int (batchCuQ0 L M₀ b.1))
  hcu_q     : paramInt L 224 .w64 ≠ 0 →
    ∃ cu0 cu1 : ℤ,
      (0 ≤ cu0 ∧ cu0 < 2 ^ 31) ∧ (0 ≤ cu1 ∧ cu1 < 2 ^ 31) ∧
      MemRead.load M₀ (paramInt L 224 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int cu0) ∧
      MemRead.load M₀ (paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat .w32 = some (.int cu1) ∧
      cu1 - cu0 = (sz.seqlen_q b : ℤ)
  hlp_bnd   : 0 ≤ batchLp L M₀ b.1 ∧ batchLp L M₀ b.1 < 2 ^ 31
  hlp_cell  : paramInt L 240 .w64 ≠ 0 →
    paramInt L 240 .w64 + 4 * (b.1 : ℤ) + 4 ≤ 2 ^ 64 ∧
    MemRead.load M₀ (paramInt L 240 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int (batchLp L M₀ b.1))
  hcu_k_bnd : 0 ≤ batchCuK0 L M₀ b.1 ∧ batchCuK0 L M₀ b.1 < 2 ^ 31
  hcu_k_cell0 : paramInt L 232 .w64 ≠ 0 →
    paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 ∧
    MemRead.load M₀ (paramInt L 232 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int (batchCuK0 L M₀ b.1))
  hcu_k_no_su : paramInt L 248 .w64 = 0 → paramInt L 232 .w64 ≠ 0 →
    ∃ ck0 ck1 : ℤ,
      (0 ≤ ck0 ∧ ck0 < 2 ^ 31) ∧ (0 ≤ ck1 ∧ ck1 < 2 ^ 31) ∧
      paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 ∧
      MemRead.load M₀ (paramInt L 232 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int ck0) ∧
      MemRead.load M₀ (paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat .w32 = some (.int ck1) ∧
      ck1 - ck0 = (sz.seqlen_k b : ℤ) + batchLp L M₀ b.1
  hsu_k     : paramInt L 248 .w64 ≠ 0 →
    ∃ su : ℤ, (0 ≤ su ∧ su < 2 ^ 31) ∧
      paramInt L 248 .w64 + 4 * (b.1 : ℤ) + 4 ≤ 2 ^ 64 ∧
      MemRead.load M₀ (paramInt L 248 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int su) ∧
      su - batchLp L M₀ b.1 = (sz.seqlen_k b : ℤ)
  hlk_00    : paramInt L 248 .w64 = 0 → paramInt L 232 .w64 = 0 →
    paramInt L 184 .w32 = (sz.seqlen_k b : ℤ) + batchLp L M₀ b.1
  hlk_eq_even : paramInt L 232 .w64 = 0 → paramInt L 240 .w64 = 0 → paramInt L 248 .w64 = 0 →
    (sz.seqlen_k b : ℤ) = paramInt L 184 .w32
  hlp_add_cuk_lt : batchLp L M₀ b.1 + batchCuK0 L M₀ b.1 < 2 ^ 31

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hntid     : L.ntid = some ⟨128, 1, 1⟩
  hcx_lim   : L.nctaid.x < 2 ^ 31
  hcy_lim   : L.nctaid.y < 2 ^ 16
  hcz_lim   : L.nctaid.z < 2 ^ 16
  hgx       : 0 < sz.B → (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 127) / 128
  hgy       : L.nctaid.y = sz.B
  hgz       : L.nctaid.z = sz.Hk * sz.G
  hload_0 : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hint_0  : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  hbnd_0  : 0 ≤ paramInt L 0 .w64 ∧ paramInt L 0 .w64 < 2 ^ Width.w64.bits
  hload_8 : MemRead.load L.param 8 .w64 = some (.int (paramInt L 8 .w64))
  hint_8  : MemRead.intAt? L.param 8 .w64 = some (paramInt L 8 .w64)
  hbnd_8  : 0 ≤ paramInt L 8 .w64 ∧ paramInt L 8 .w64 < 2 ^ Width.w64.bits
  hload_16 : MemRead.load L.param 16 .w64 = some (.int (paramInt L 16 .w64))
  hint_16  : MemRead.intAt? L.param 16 .w64 = some (paramInt L 16 .w64)
  hbnd_16  : 0 ≤ paramInt L 16 .w64 ∧ paramInt L 16 .w64 < 2 ^ Width.w64.bits
  hload_24 : MemRead.load L.param 24 .w64 = some (.int (paramInt L 24 .w64))
  hint_24  : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64)
  hbnd_24  : 0 ≤ paramInt L 24 .w64 ∧ paramInt L 24 .w64 < 2 ^ Width.w64.bits
  hload_32 : MemRead.load L.param 32 .w64 = some (.int (paramInt L 32 .w64))
  hint_32  : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64)
  hbnd_32  : 0 ≤ paramInt L 32 .w64 ∧ paramInt L 32 .w64 < 2 ^ Width.w64.bits
  hload_40 : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hint_40  : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  hbnd_40  : 0 ≤ paramInt L 40 .w64 ∧ paramInt L 40 .w64 < 2 ^ Width.w64.bits
  hload_48 : MemRead.load L.param 48 .w64 = some (.int (paramInt L 48 .w64))
  hint_48  : MemRead.intAt? L.param 48 .w64 = some (paramInt L 48 .w64)
  hbnd_48  : 0 ≤ paramInt L 48 .w64 ∧ paramInt L 48 .w64 < 2 ^ Width.w64.bits
  hload_56 : MemRead.load L.param 56 .w64 = some (.int (paramInt L 56 .w64))
  hint_56  : MemRead.intAt? L.param 56 .w64 = some (paramInt L 56 .w64)
  hbnd_56  : 0 ≤ paramInt L 56 .w64 ∧ paramInt L 56 .w64 < 2 ^ Width.w64.bits
  hload_64 : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hint_64  : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hbnd_64  : 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ Width.w64.bits
  hload_72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hint_72  : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  hbnd_72  : 0 ≤ paramInt L 72 .w64 ∧ paramInt L 72 .w64 < 2 ^ Width.w64.bits
  hload_80 : MemRead.load L.param 80 .w64 = some (.int (paramInt L 80 .w64))
  hint_80  : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64)
  hbnd_80  : 0 ≤ paramInt L 80 .w64 ∧ paramInt L 80 .w64 < 2 ^ Width.w64.bits
  hload_88 : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hint_88  : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hbnd_88  : 0 ≤ paramInt L 88 .w64 ∧ paramInt L 88 .w64 < 2 ^ Width.w64.bits
  hload_96 : MemRead.load L.param 96 .w32 = some (.int (paramInt L 96 .w32))
  hint_96  : MemRead.intAt? L.param 96 .w32 = some (paramInt L 96 .w32)
  hbnd_96  : 0 ≤ paramInt L 96 .w32 ∧ paramInt L 96 .w32 < 2 ^ Width.w32.bits
  hload_104 : MemRead.load L.param 104 .w32 = some (.int (paramInt L 104 .w32))
  hint_104  : MemRead.intAt? L.param 104 .w32 = some (paramInt L 104 .w32)
  hbnd_104  : 0 ≤ paramInt L 104 .w32 ∧ paramInt L 104 .w32 < 2 ^ Width.w32.bits
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  hbnd_112  : 0 ≤ paramInt L 112 .w64 ∧ paramInt L 112 .w64 < 2 ^ Width.w64.bits
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  hbnd_128  : 0 ≤ paramInt L 128 .w64 ∧ paramInt L 128 .w64 < 2 ^ Width.w64.bits
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hint_136  : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  hbnd_136  : 0 ≤ paramInt L 136 .w64 ∧ paramInt L 136 .w64 < 2 ^ Width.w64.bits
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  hbnd_144  : 0 ≤ paramInt L 144 .w64 ∧ paramInt L 144 .w64 < 2 ^ Width.w64.bits
  hload_160 : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hint_160  : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  hbnd_160  : 0 ≤ paramInt L 160 .w64 ∧ paramInt L 160 .w64 < 2 ^ Width.w64.bits
  hload_176 : MemRead.load L.param 176 .w32 = some (.int (paramInt L 176 .w32))
  hint_176  : MemRead.intAt? L.param 176 .w32 = some (paramInt L 176 .w32)
  hbnd_176  : 0 ≤ paramInt L 176 .w32 ∧ paramInt L 176 .w32 < 2 ^ Width.w32.bits
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hint_180  : MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32)
  hbnd_180  : 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ Width.w32.bits
  hload_184 : MemRead.load L.param 184 .w32 = some (.int (paramInt L 184 .w32))
  hint_184  : MemRead.intAt? L.param 184 .w32 = some (paramInt L 184 .w32)
  hbnd_184  : 0 ≤ paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 2 ^ Width.w32.bits
  hload_188 : MemRead.load L.param 188 .w32 = some (.int (paramInt L 188 .w32))
  hint_188  : MemRead.intAt? L.param 188 .w32 = some (paramInt L 188 .w32)
  hbnd_188  : 0 ≤ paramInt L 188 .w32 ∧ paramInt L 188 .w32 < 2 ^ Width.w32.bits
  hload_212 : MemRead.load L.param 212 .w32 = some (.int (paramInt L 212 .w32))
  hint_212  : MemRead.intAt? L.param 212 .w32 = some (paramInt L 212 .w32)
  hbnd_212  : 0 ≤ paramInt L 212 .w32 ∧ paramInt L 212 .w32 < 2 ^ Width.w32.bits
  hload_224 : MemRead.load L.param 224 .w64 = some (.int (paramInt L 224 .w64))
  hint_224  : MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64)
  hbnd_224  : 0 ≤ paramInt L 224 .w64 ∧ paramInt L 224 .w64 < 2 ^ Width.w64.bits
  hload_232 : MemRead.load L.param 232 .w64 = some (.int (paramInt L 232 .w64))
  hint_232  : MemRead.intAt? L.param 232 .w64 = some (paramInt L 232 .w64)
  hbnd_232  : 0 ≤ paramInt L 232 .w64 ∧ paramInt L 232 .w64 < 2 ^ Width.w64.bits
  hload_240 : MemRead.load L.param 240 .w64 = some (.int (paramInt L 240 .w64))
  hint_240  : MemRead.intAt? L.param 240 .w64 = some (paramInt L 240 .w64)
  hbnd_240  : 0 ≤ paramInt L 240 .w64 ∧ paramInt L 240 .w64 < 2 ^ Width.w64.bits
  hload_248 : MemRead.load L.param 248 .w64 = some (.int (paramInt L 248 .w64))
  hint_248  : MemRead.intAt? L.param 248 .w64 = some (paramInt L 248 .w64)
  hbnd_248  : 0 ≤ paramInt L 248 .w64 ∧ paramInt L 248 .w64 < 2 ^ Width.w64.bits
  hload_264 : MemRead.load L.param 264 .w64 = some (.int (paramInt L 264 .w64))
  hint_264  : MemRead.intAt? L.param 264 .w64 = some (paramInt L 264 .w64)
  hbnd_264  : 0 ≤ paramInt L 264 .w64 ∧ paramInt L 264 .w64 < 2 ^ Width.w64.bits
  hload_464 : MemRead.load L.param 464 .w8 = some (.int (paramInt L 464 .w8))
  hint_464  : MemRead.intAt? L.param 464 .w8 = some (paramInt L 464 .w8)
  hbnd_464  : 0 ≤ paramInt L 464 .w8 ∧ paramInt L 464 .w8 < 2 ^ Width.w8.bits
  hload_465 : MemRead.load L.param 465 .w8 = some (.int (paramInt L 465 .w8))
  hint_465  : MemRead.intAt? L.param 465 .w8 = some (paramInt L 465 .w8)
  hbnd_465  : 0 ≤ paramInt L 465 .w8 ∧ paramInt L 465 .w8 < 2 ^ Width.w8.bits
  h_b       : paramInt L 176 .w32 = (sz.B : ℤ) ∧ (sz.B : ℤ) < 2 ^ 31
  h_h       : paramInt L 96 .w32 = (sz.Hk * sz.G : ℤ) ∧ (sz.Hk * sz.G : ℤ) < 2 ^ 31
  h_g       : paramInt L 104 .w32 = (sz.G : ℤ) ∧ (sz.G : ℤ) < 2 ^ 31
  h_hk_pos  : 0 < sz.Hk
  h_d       : sz.D ≤ 128 ∧ sz.D % 8 = 0 ∧ sz.D = 128
  h_p180    : 0 < sz.B → 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31
  h_p184    : 0 < paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 2 ^ 31
  h_p264    : paramInt L 264 .w64 = 0
  h_p464_224 : paramInt L 464 .w8 ≠ 0 → paramInt L 224 .w64 ≠ 0
  h_flags   : (0 ≤ paramInt L 464 .w8 ∧ paramInt L 464 .w8 ≤ 1) ∧
              (0 ≤ paramInt L 465 .w8 ∧ paramInt L 465 .w8 ≤ 1)
  hp_align  : paramInt L 0 .w64 % 16 = 0 ∧ paramInt L 8 .w64 % 16 = 0 ∧
              paramInt L 16 .w64 % 16 = 0 ∧ paramInt L 112 .w64 % 16 = 0
  hs_q      : (8 : ℤ) ∣ signedBits .w64 (paramInt L 24 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 48 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 72 .w64)
  hs_k      : (8 : ℤ) ∣ signedBits .w64 (paramInt L 32 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 56 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 80 .w64)
  hs_v      : (8 : ℤ) ∣ signedBits .w64 (paramInt L 40 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 64 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 88 .w64)
  hs_o      : (8 : ℤ) ∣ signedBits .w64 (paramInt L 128 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 136 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 144 .w64)
  h_even_mn : paramInt L 224 .w64 = 0 ∧ paramInt L 232 .w64 = 0 ∧ paramInt L 240 .w64 = 0 ∧ paramInt L 248 .w64 = 0 ∧ paramInt L 184 .w32 % 64 = 0 ∧ paramInt L 180 .w32 % 128 = 0
  h_batch   : ∀ b : Fin sz.B, BatchFacts L M₀ sz b

set_option maxHeartbeats 16000000 in
private theorem launch_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  have p0 := hL.intParam_facts (off := 0) (w := .w64) (by decide) (by decide)
  have p8 := hL.intParam_facts (off := 8) (w := .w64) (by decide) (by decide)
  have p16 := hL.intParam_facts (off := 16) (w := .w64) (by decide) (by decide)
  have p24 := hL.intParam_facts (off := 24) (w := .w64) (by decide) (by decide)
  have p32 := hL.intParam_facts (off := 32) (w := .w64) (by decide) (by decide)
  have p40 := hL.intParam_facts (off := 40) (w := .w64) (by decide) (by decide)
  have p48 := hL.intParam_facts (off := 48) (w := .w64) (by decide) (by decide)
  have p56 := hL.intParam_facts (off := 56) (w := .w64) (by decide) (by decide)
  have p64 := hL.intParam_facts (off := 64) (w := .w64) (by decide) (by decide)
  have p72 := hL.intParam_facts (off := 72) (w := .w64) (by decide) (by decide)
  have p80 := hL.intParam_facts (off := 80) (w := .w64) (by decide) (by decide)
  have p88 := hL.intParam_facts (off := 88) (w := .w64) (by decide) (by decide)
  have p96 := hL.intParam_facts (off := 96) (w := .w32) (by decide) (by decide)
  have p104 := hL.intParam_facts (off := 104) (w := .w32) (by decide) (by decide)
  have p112 := hL.intParam_facts (off := 112) (w := .w64) (by decide) (by decide)
  have p128 := hL.intParam_facts (off := 128) (w := .w64) (by decide) (by decide)
  have p136 := hL.intParam_facts (off := 136) (w := .w64) (by decide) (by decide)
  have p144 := hL.intParam_facts (off := 144) (w := .w64) (by decide) (by decide)
  have p160 := hL.intParam_facts (off := 160) (w := .w64) (by decide) (by decide)
  have p176 := hL.intParam_facts (off := 176) (w := .w32) (by decide) (by decide)
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p184 := hL.intParam_facts (off := 184) (w := .w32) (by decide) (by decide)
  have p188 := hL.intParam_facts (off := 188) (w := .w32) (by decide) (by decide)
  have p212 := hL.intParam_facts (off := 212) (w := .w32) (by decide) (by decide)
  have p240 := hL.intParam_facts (off := 240) (w := .w64) (by decide) (by decide)
  have p248 := hL.intParam_facts (off := 248) (w := .w64) (by decide) (by decide)
  have p264 := hL.intParam_facts (off := 264) (w := .w64) (by decide) (by decide)
  have p464 := hL.intParam_facts (off := 464) (w := .w8) (by decide) (by decide)
  have p465 := hL.intParam_facts (off := 465) (w := .w8) (by decide) (by decide)
  rcases hL with ⟨hntid, _, hcx_lim, hcy_lim, hcz_lim, _⟩
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_kernel_spec, Spec.Lowering.lower] at hntid hpre
  rcases hpre with ⟨hPre, hLow⟩
  have hlk_cap_all := hPre.2.2.2.2.2.2.2
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_c0, _c1, _c2, c3, c4, _c5, _c6, _c7, _c8, _c9, _c10, _c11, _c12, _c13,
    c14, c15, c16, c17, c18, c19, c20, c21, c22, _c23, _c24, c25, c26, c27, c28, _c29,
    c30, c31, c32, c33, _c34, _c35, _c36, _c37, _c38, _c39, _c40, _c41, _c42, c43,
    _c44, _c45, c46, c47, _c48, c49, c50, c51, c52, _c53, _c54⟩
  clear hPre _c0 _c1 _c2 _c5 _c6 _c7 _c8 _c9 _c10 _c11 _c12 _c13 _c23 _c24 _c29 _c34 _c35 _c36 _c37 _c38 _c39 _c40 _c41 _c42 _c44 _c45 _c48 _c53 _c54
  have p224 : MemRead.load L.param 224 .w64 = some (.int (paramInt L 224 .w64)) ∧
      MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64) ∧
      0 ≤ paramInt L 224 .w64 ∧ paramInt L 224 .w64 < 2 ^ Width.w64.bits := by
    have hz : MemRead.intAt? L.param 224 .w64 = some 0 := by
      cases h : MemRead.intAt? L.param 224 .w64 with
      | none => exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c51
      | some z =>
        suffices z = 0 by subst this; rfl
        by_contra hne
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h, hne] at c51
    have hp : paramInt L 224 .w64 = 0 := by simp [paramInt, Mem.intAt?, hz]
    have hi : MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64) := hp ▸ hz
    exact ⟨load_of_intAt? hi, hi, by omega, by rw [hp]; decide⟩
  have p232 : MemRead.load L.param 232 .w64 = some (.int (paramInt L 232 .w64)) ∧
      MemRead.intAt? L.param 232 .w64 = some (paramInt L 232 .w64) ∧
      0 ≤ paramInt L 232 .w64 ∧ paramInt L 232 .w64 < 2 ^ Width.w64.bits := by
    have hz : MemRead.intAt? L.param 232 .w64 = some 0 := by
      cases h : MemRead.intAt? L.param 232 .w64 with
      | none => exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, h] at c51
      | some z =>
        suffices z = 0 by subst this; rfl
        by_contra hne
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, h, hne] at c51
    have hp : paramInt L 232 .w64 = 0 := by simp [paramInt, Mem.intAt?, hz]
    have hi : MemRead.intAt? L.param 232 .w64 = some (paramInt L 232 .w64) := hp ▸ hz
    exact ⟨load_of_intAt? hi, hi, by omega, by rw [hp]; decide⟩
  have h100_some : ∃ z, MemRead.intAt? L.param 100 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 100 .w32 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c16
    · exact ⟨z, rfl⟩
  obtain ⟨z100, h100⟩ := h100_some
  have h272_some : ∃ z, MemRead.intAt? L.param 272 .w64 = some z := by
    rcases h : MemRead.intAt? L.param 272 .w64 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p264.2.1, h] at c43
    · exact ⟨z, rfl⟩
  obtain ⟨z272, h272⟩ := h272_some
  have h192_some : ∃ z, MemRead.intAt? L.param 192 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 192 .w32 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c18
    · exact ⟨z, rfl⟩
  obtain ⟨z192, h192⟩ := h192_some
  have h442_some : ∃ z, MemRead.intAt? L.param 442 .w8 = some z := by
    rcases h : MemRead.intAt? L.param 442 .w8 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c46
    · exact ⟨z, rfl⟩
  obtain ⟨z442, h442⟩ := h442_some
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p0.2.1, p8.2.1, p16.2.1, p24.2.1, p32.2.1, p40.2.1, p48.2.1, p56.2.1, p64.2.1, p72.2.1, p80.2.1, p88.2.1, p96.2.1, p104.2.1, p112.2.1, p128.2.1, p136.2.1, p144.2.1, p160.2.1, p176.2.1, p180.2.1, p184.2.1, p188.2.1, p212.2.1, p240.2.1, p248.2.1, p264.2.1, p464.2.1, p465.2.1, p224.2.1, p232.2.1, h442, h192, h100, h272]
    at c14 c15 c16 c17 c18 c25 c26 c27 c28 c30 c31 c32 c33 c43 c46 c47 c49 c50 c51 c52
  have c15' : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by
    push_cast at c15 ⊢; exact c15
  obtain ⟨h_b_31, h_b_eq⟩ := signedBits_eq_of_nonneg p176.2.2.1 p176.2.2.2 (Nat.cast_nonneg sz.B) c14
  obtain ⟨h_h_31, h_h_eq⟩ := signedBits_eq_of_nonneg p96.2.2.1 p96.2.2.2 (by positivity) c15'
  obtain ⟨h_g_31, h_g_eq⟩ := signedBits_eq_of_nonneg p104.2.2.1 p104.2.2.2 (Nat.cast_nonneg sz.G) c17
  simp only [Width.bits, Nat.reduceSub] at h_b_31 h_h_31 h_g_31
  rw [h_b_eq] at h_b_31; rw [h_h_eq] at h_h_31; rw [h_g_eq] at h_g_31
  rw [c16] at c31
  have h_hk_pos : 0 < sz.Hk := by omega
  have h_d_b : sz.D ≤ 128 ∧ sz.D % 8 = 0 ∧ sz.D = 128 := by
    have hd_eq : sz.D = 128 := by omega
    exact ⟨by omega, by omega, hd_eq⟩
  have h_lk_pos_b := (signedBits_w32_pos p184.2.2.1 p184.2.2.2).mp c30
  have h_lk_sb : signedBits .w32 (paramInt L 184 .w32) = paramInt L 184 .w32 := signedBits_w32_of_lt h_lk_pos_b.2
  have h_emn : paramInt L 224 .w64 = 0 ∧ paramInt L 232 .w64 = 0 ∧ paramInt L 240 .w64 = 0 ∧
      paramInt L 248 .w64 = 0 ∧ paramInt L 184 .w32 % 64 = 0 ∧ paramInt L 180 .w32 % 128 = 0 := by
    rcases c51 with ⟨hcq, hck, hlp, hsu, hmk, hmq⟩
    rw [h_lk_sb] at hmk
    have hm_k : paramInt L 184 .w32 % 64 = 0 := Int.emod_eq_zero_of_dvd hmk
    have hm_q : paramInt L 180 .w32 % 128 = 0 := by
      have hd128 : (128 : ℤ) ∣ paramInt L 180 .w32 := (dvd_signedBits_w32 (by decide)).mp hmq
      exact Int.emod_eq_zero_of_dvd hd128
    exact ⟨hcq, hck, hlp, hsu, hm_k, hm_q⟩
  rw [c14, c15] at c52
  have hgy_eq : L.nctaid.y = sz.B := by omega
  have hgz_eq : L.nctaid.z = sz.Hk * sz.G := by omega
  -- Per-batch facts + paramInt 180 bound
  have h_batch_and_180 : ∀ b : Fin sz.B, BatchFacts L M₀ sz b ∧ (0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31) := by
    intro b
    have h3b := c3 ⟨b, ⟨⟩⟩
    have h4b := c4 ⟨b, ⟨⟩⟩
    have h19b := c19 ⟨b, ⟨⟩⟩
    have h20b := c20 ⟨b, ⟨⟩⟩
    have h21b := c21 ⟨b, ⟨⟩⟩
    have h22b := c22 ⟨b, ⟨⟩⟩
    -- 1. Extract leftpad_k[b]
    have hlp_all : (0 ≤ batchLp L M₀ b.1 ∧ batchLp L M₀ b.1 < 2 ^ 31) ∧
        (paramInt L 240 .w64 ≠ 0 → paramInt L 240 .w64 + 4 * (b.1 : ℤ) + 4 ≤ 2 ^ 64 ∧
          MemRead.load M₀ (paramInt L 240 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int (batchLp L M₀ b.1))) := by
      by_cases h240 : paramInt L 240 .w64 = 0
      · simp [batchLp, h240]
      · have c28' := c28; rw [c14] at c28'
        simp only [h240, ↓reduceIte, ne_eq, not_false_eq_true, true_and, or_false] at c28'
        have ha_nn : ¬ (paramInt L 240 .w64 + (b.1 : ℤ) * 4 < 0) := by have := p240.2.2.1; omega
        rcases h_iat : MemRead.intAt? M₀ (paramInt L 240 .w64 + (b.1 : ℤ) * 4).toNat .w32 with _ | zlp
        · exfalso
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p240.2.1, h240, ha_nn, h_iat] at h22b
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p240.2.1, h240, ha_nn, h_iat] at h22b
          have hz_fits := load_of_intAt?_fits hM h_iat
          have hz_nn : 0 ≤ signedBits .w32 zlp := by
            try simp only [reduceCtorEq, false_and, exists_false, or_false, Bool.and_eq_true, decide_eq_true_eq] at h22b
            try (split_ifs at h22b <;> try dsimp at h22b <;> simp_all)
            try simp_all
          obtain ⟨hz_31, hz_sb⟩ := (signedBits_nonneg_iff_of_fits hz_fits.2.1 hz_fits.2.2).mp hz_nn
          have heq_addr : (paramInt L 240 .w64 + 4 * (b.1 : ℤ)).toNat = (paramInt L 240 .w64 + (b.1 : ℤ) * 4).toNat := by congr 1; ring
          have hbp_eq : batchLp L M₀ b.1 = zlp := by simp [batchLp, h240, heq_addr, h_iat, hz_sb]
          have hb_z : (b.1 : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast b.2
          rw [hbp_eq]
          exact ⟨⟨hz_fits.2.1, by simp [Width.bits] at hz_31; exact hz_31⟩, fun _ => ⟨by linarith [c28', hb_z], by rw [heq_addr]; exact hz_fits.1⟩⟩
    -- 2. Extract cu_seqlens_q[b] & seqlen_q[b] & paramInt 180 bound
    have hq_all : (0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31) ∧
        (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32 ∧
        (paramInt L 224 .w64 = 0 → (sz.seqlen_q b : ℤ) = paramInt L 180 .w32) ∧
        (paramInt L 224 .w64 ≠ 0 → paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64) ∧
        (0 ≤ batchCuQ0 L M₀ b.1 ∧ batchCuQ0 L M₀ b.1 < 2 ^ 31) ∧
        (paramInt L 224 .w64 ≠ 0 →
          batchCuQ0 L M₀ b.1 + (sz.seqlen_q b : ℤ) ≤ paramInt L 212 .w32 ∧
          0 ≤ paramInt L 212 .w32 ∧ paramInt L 212 .w32 < 2 ^ 31 ∧
          MemRead.load M₀ (paramInt L 224 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int (batchCuQ0 L M₀ b.1))) ∧
        (paramInt L 224 .w64 ≠ 0 →
          ∃ cu0 cu1 : ℤ, (0 ≤ cu0 ∧ cu0 < 2 ^ 31) ∧ (0 ≤ cu1 ∧ cu1 < 2 ^ 31) ∧
            MemRead.load M₀ (paramInt L 224 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int cu0) ∧
            MemRead.load M₀ (paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat .w32 = some (.int cu1) ∧
            cu1 - cu0 = (sz.seqlen_q b : ℤ)) := by
      by_cases h224 : paramInt L 224 .w64 = 0
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, p180.2.1, h224] at h3b
        try simp only [Option.some.injEq, SrcValue.int.injEq, reduceCtorEq, false_and, exists_false, or_false] at h3b
        obtain ⟨hp180_31, hp_eq⟩ := signedBits_eq_of_nonneg p180.2.2.1 p180.2.2.2 (Nat.cast_nonneg (sz.seqlen_q b)) h3b
        simp only [Width.bits, Nat.reduceSub] at hp180_31
        exact ⟨⟨p180.2.2.1, hp180_31⟩, by omega, fun _ => hp_eq.symm, fun h => absurd h224 h,
          by simp [batchCuQ0, h224], fun h => absurd h224 h, fun h => absurd h224 h⟩
      · have c25' := c25; rw [c14] at c25'
        simp only [h224, ↓reduceIte, ne_eq, not_false_eq_true] at c25'
        have hmem_q : paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 := by have := b.2; omega
        have ha0 : ¬ (paramInt L 224 .w64 + (b.1 : ℤ) * 4 < 0) := by have := p224.2.2.1; omega
        have ha1 : ¬ (paramInt L 224 .w64 + ↑((b : ℕ) + 1) * 4 < 0) := by have := p224.2.2.1; push_cast; omega
        have heq_p1 : (paramInt L 224 .w64 + ↑((b : ℕ) + 1) * 4).toNat = (paramInt L 224 .w64 + ((b.1 : ℤ) + 1) * 4).toNat := by push_cast; rfl
        rcases hi0 : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b.1 : ℤ) * 4).toNat .w32 with _ | z0
        · exfalso
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, p180.2.1, h224, ha0, ha1, heq_p1, hi0] at h3b
          rcases hi1 : MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b.1 : ℤ) + 1) * 4).toNat .w32 with _ | z1 <;>
            simp [ha0, ha1, heq_p1, hi0, hi1] at h3b
        rcases hi1 : MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b.1 : ℤ) + 1) * 4).toNat .w32 with _ | z1
        · exfalso
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, p180.2.1, h224, ha0, ha1, heq_p1, hi0, hi1] at h3b
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, p212.2.1, p180.2.1, h224, ha0, ha1, heq_p1, hi0, hi1] at h3b h19b
        try simp only [Option.some.injEq, SrcValue.int.injEq, reduceCtorEq, false_and, exists_false, or_false] at h3b
        have hf0 := load_of_intAt?_fits hM hi0
        have hf1 := load_of_intAt?_fits hM hi1
        have hcond19 : 0 ≤ signedBits .w32 z0 ∧ signedBits .w32 z0 ≤ signedBits .w32 z1 ∧
            signedBits .w32 z1 ≤ signedBits .w32 (paramInt L 212 .w32) ∧
            signedBits .w32 z1 - signedBits .w32 z0 ≤ signedBits .w32 (paramInt L 180 .w32) := by
          try simp only [reduceCtorEq, false_and, exists_false, or_false, Bool.and_eq_true, decide_eq_true_eq] at h19b
          split_ifs at h19b <;> simp_all
        obtain ⟨hz0_31, hz0_sb⟩ := (signedBits_nonneg_iff_of_fits hf0.2.1 hf0.2.2).mp hcond19.1
        obtain ⟨hz1_31, hz1_sb⟩ := (signedBits_nonneg_iff_of_fits hf1.2.1 hf1.2.2).mp (by omega)
        obtain ⟨hp212_31, hp212_sb⟩ := (signedBits_nonneg_iff_of_fits p212.2.2.1 p212.2.2.2).mp (by omega)
        obtain ⟨hp180_31, hp180_sb⟩ := (signedBits_nonneg_iff_of_fits p180.2.2.1 p180.2.2.2).mp (by omega)
        simp only [Width.bits, Nat.reduceSub] at hz0_31 hz1_31 hp212_31 hp180_31
        have heq0 : (paramInt L 224 .w64 + 4 * (b.1 : ℤ)).toNat = (paramInt L 224 .w64 + (b.1 : ℤ) * 4).toNat := by congr 1; ring
        have heq1 : (paramInt L 224 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat = (paramInt L 224 .w64 + ((b.1 : ℤ) + 1) * 4).toNat := by congr 1; ring
        have hbq_eq : batchCuQ0 L M₀ b.1 = z0 := by simp [batchCuQ0, h224, heq0, hi0, hz0_sb]
        rw [hbq_eq]; rw [hz0_sb, hz1_sb] at h3b hcond19; rw [hp212_sb, hp180_sb] at hcond19
        exact ⟨⟨p180.2.2.1, hp180_31⟩, by omega, fun h0 => absurd h0 h224, fun _ => hmem_q, ⟨hf0.2.1, hz0_31⟩,
          fun _ => ⟨by omega, p212.2.2.1, hp212_31, by rw [heq0]; exact hf0.1⟩,
          fun _ => ⟨z0, z1, ⟨hf0.2.1, hz0_31⟩, ⟨hf1.2.1, hz1_31⟩, by rw [heq0]; exact hf0.1, by rw [heq1]; exact hf1.1, by omega⟩⟩
    -- 3. Extract cu_seqlens_k[b] (from c20, c26)
    have hck_raw : (0 ≤ batchCuK0 L M₀ b.1 ∧ batchCuK0 L M₀ b.1 < 2 ^ 31) ∧
        (paramInt L 232 .w64 ≠ 0 →
          ∃ ck0 ck1 : ℤ, (0 ≤ ck0 ∧ ck0 < 2 ^ 31) ∧ (0 ≤ ck1 ∧ ck1 < 2 ^ 31) ∧
            ck0 = batchCuK0 L M₀ b.1 ∧ ck0 ≤ ck1 ∧
            paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 ∧
            MemRead.intAt? M₀ (paramInt L 232 .w64 + (b.1 : ℤ) * 4).toNat .w32 = some ck0 ∧
            MemRead.intAt? M₀ (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat .w32 = some ck1 ∧
            MemRead.load M₀ (paramInt L 232 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int ck0) ∧
            MemRead.load M₀ (paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat .w32 = some (.int ck1)) := by
      by_cases h232 : paramInt L 232 .w64 = 0
      · simp [batchCuK0, h232]
      · have c26' := c26; rw [c14] at c26'
        simp only [h232, ↓reduceIte, ne_eq, not_false_eq_true, true_and, or_false] at c26'
        have hb_zk : (b.1 : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast b.2
        have hmem_k : paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 := by linarith [c26', hb_zk]
        have ha0 : ¬ (paramInt L 232 .w64 + (b.1 : ℤ) * 4 < 0) := by linarith [p232.2.2.1, Nat.cast_nonneg (α := ℤ) b.1]
        have ha1 : ¬ (paramInt L 232 .w64 + ↑((b : ℕ) + 1) * 4 < 0) := by push_cast; linarith [p232.2.2.1, Nat.cast_nonneg (α := ℤ) b.1]
        have heq_p1 : (paramInt L 232 .w64 + ↑((b : ℕ) + 1) * 4).toNat = (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat := by push_cast; rfl
        have h_some_k : ∃ zk0 zk1 : ℤ,
            MemRead.intAt? M₀ (paramInt L 232 .w64 + (b.1 : ℤ) * 4).toNat .w32 = some zk0 ∧
            MemRead.intAt? M₀ (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat .w32 = some zk1 := by
          cases hik0 : MemRead.intAt? M₀ (paramInt L 232 .w64 + (b.1 : ℤ) * 4).toNat .w32 with
          | none =>
            exfalso
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p232.2.1, p184.2.1, h232, ha0, ha1, heq_p1, hik0] at h20b
          | some zk0 =>
            cases hik1 : MemRead.intAt? M₀ (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat .w32 with
            | none =>
              exfalso
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p232.2.1, p184.2.1, h232, ha0, ha1, heq_p1, hik0, hik1] at h20b
              try simp only [reduceCtorEq, false_and, exists_false, or_false, Bool.and_eq_true, decide_eq_true_eq] at h20b
              try (split_ifs at h20b <;> try dsimp at h20b <;> simp_all)
              try simp_all
            | some zk1 => exact ⟨zk0, zk1, rfl, rfl⟩
        obtain ⟨zk0, zk1, hik0, hik1⟩ := h_some_k
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p232.2.1, p184.2.1, h232, ha0, ha1, heq_p1, hik0, hik1] at h20b
        have hfk0 := load_of_intAt?_fits hM hik0
        have hfk1 := load_of_intAt?_fits hM hik1
        have hcond20 : 0 ≤ signedBits .w32 zk0 ∧ signedBits .w32 zk0 ≤ signedBits .w32 zk1 := by
          try simp only [reduceCtorEq, false_and, exists_false, or_false, Bool.and_eq_true, decide_eq_true_eq] at h20b
          try (split_ifs at h20b <;> try dsimp at h20b <;> simp_all)
          try simp_all
        obtain ⟨hzk0_31, hzk0_sb⟩ := (signedBits_nonneg_iff_of_fits hfk0.2.1 hfk0.2.2).mp hcond20.1
        obtain ⟨hzk1_31, hzk1_sb⟩ := (signedBits_nonneg_iff_of_fits hfk1.2.1 hfk1.2.2).mp (by omega)
        simp only [Width.bits, Nat.reduceSub] at hzk0_31 hzk1_31
        rw [hzk0_sb, hzk1_sb] at hcond20
        have heq0 : (paramInt L 232 .w64 + 4 * (b.1 : ℤ)).toNat = (paramInt L 232 .w64 + (b.1 : ℤ) * 4).toNat := by congr 1; ring
        have heq1 : (paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat = (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat := by congr 1; ring
        have hbk_eq : batchCuK0 L M₀ b.1 = zk0 := by simp [batchCuK0, h232, heq0, hik0, hzk0_sb]
        exact ⟨⟨by rw [hbk_eq]; exact hfk0.2.1, by rw [hbk_eq]; exact hzk0_31⟩,
          fun _ => ⟨zk0, zk1, ⟨hfk0.2.1, hzk0_31⟩, ⟨hfk1.2.1, hzk1_31⟩,
            hbk_eq.symm, hcond20.2, hmem_k, hik0, hik1,
            by rw [heq0]; exact hfk0.1, by rw [heq1]; exact hfk1.1⟩⟩
    -- 4. Extract seqused_k[b] & seqlen_k[b] & batchLp + batchCuK0 < 2^31
    have hsu_and_lk :
        (paramInt L 248 .w64 ≠ 0 →
          ∃ su : ℤ, (0 ≤ su ∧ su < 2 ^ 31) ∧
            paramInt L 248 .w64 + 4 * (b.1 : ℤ) + 4 ≤ 2 ^ 64 ∧
            MemRead.load M₀ (paramInt L 248 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int su) ∧
            su - batchLp L M₀ b.1 = (sz.seqlen_k b : ℤ)) ∧
        (paramInt L 248 .w64 = 0 → paramInt L 232 .w64 ≠ 0 →
          ∃ ck0 ck1 : ℤ, (0 ≤ ck0 ∧ ck0 < 2 ^ 31) ∧ (0 ≤ ck1 ∧ ck1 < 2 ^ 31) ∧
            paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1) + 4 ≤ 2 ^ 64 ∧
            MemRead.load M₀ (paramInt L 232 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int ck0) ∧
            MemRead.load M₀ (paramInt L 232 .w64 + 4 * ((b.1 : ℤ) + 1)).toNat .w32 = some (.int ck1) ∧
            ck1 - ck0 = (sz.seqlen_k b : ℤ) + batchLp L M₀ b.1) ∧
        (paramInt L 248 .w64 = 0 → paramInt L 232 .w64 = 0 →
          paramInt L 184 .w32 = (sz.seqlen_k b : ℤ) + batchLp L M₀ b.1) ∧
        batchLp L M₀ b.1 + batchCuK0 L M₀ b.1 < 2 ^ 31 := by
      have ha_lp : ¬ (paramInt L 240 .w64 + (b.1 : ℤ) * 4 < 0) := by have := p240.2.2.1; omega
      have heq_lp : (paramInt L 240 .w64 + (b.1 : ℤ) * 4).toNat = (paramInt L 240 .w64 + 4 * (b.1 : ℤ)).toNat := by congr 1; ring
      have hsb_lp : signedBits .w32 (batchLp L M₀ b.1) = batchLp L M₀ b.1 := signedBits_w32_of_lt hlp_all.1.2
      by_cases h248 : paramInt L 248 .w64 = 0
      · by_cases h232 : paramInt L 232 .w64 = 0
        · have h184_eq : paramInt L 184 .w32 = (sz.seqlen_k b : ℤ) + batchLp L M₀ b.1 := by
            by_cases h240 : paramInt L 240 .w64 = 0
            · have hlp0 : batchLp L M₀ b.1 = 0 := by simp [batchLp, h240]
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
                p248.2.1, p232.2.1, p240.2.1, p184.2.1, h248, h232, h240, h_lk_sb] at h4b
              omega
            · have hiat_lp : MemRead.intAt? M₀ (paramInt L 240 .w64 + (b.1 : ℤ) * 4).toNat .w32 = some (batchLp L M₀ b.1) := by
                rw [heq_lp]; simp [MemRead.intAt?, (hlp_all.2 h240).2]
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
                p248.2.1, p232.2.1, p240.2.1, p184.2.1, h248, h232, h240, ha_lp, hiat_lp, hsb_lp, h_lk_sb] at h4b
              omega
          have hck0_z : batchCuK0 L M₀ b.1 = 0 := by simp [batchCuK0, h232]
          exact ⟨fun h => absurd h248 h, fun _ h => absurd h232 h, fun _ _ => h184_eq,
            by rw [hck0_z, add_zero]; exact hlp_all.1.2⟩
        · obtain ⟨ck0, ck1, hck0_b, hck1_b, hck0_eq, hck_le, hmem_k, hik0, hik1, hlk0, hlk1⟩ := hck_raw.2 h232
          have ha_k0 : ¬ (paramInt L 232 .w64 + (b.1 : ℤ) * 4 < 0) := by have := p232.2.2.1; omega
          have ha_k1 : ¬ (paramInt L 232 .w64 + ↑((b : ℕ) + 1) * 4 < 0) := by have := p232.2.2.1; push_cast; omega
          have heq_k1 : (paramInt L 232 .w64 + ↑((b : ℕ) + 1) * 4).toNat = (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat := by push_cast; rfl
          have hs0 := signedBits_w32_of_lt hck0_b.2
          have hs1 := signedBits_w32_of_lt hck1_b.2
          have hck_diff : ck1 - ck0 = (sz.seqlen_k b : ℤ) + batchLp L M₀ b.1 := by
            by_cases h240 : paramInt L 240 .w64 = 0
            · have hlp0 : batchLp L M₀ b.1 = 0 := by simp [batchLp, h240]
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
                p248.2.1, p232.2.1, p240.2.1, h248, h232, h240, ha_k0, ha_k1, heq_k1, hik0, hik1, hs0, hs1] at h4b
              omega
            · have hiat_lp : MemRead.intAt? M₀ (paramInt L 240 .w64 + (b.1 : ℤ) * 4).toNat .w32 = some (batchLp L M₀ b.1) := by
                rw [heq_lp]; simp [MemRead.intAt?, (hlp_all.2 h240).2]
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
                p248.2.1, p232.2.1, p240.2.1, h248, h232, h240, ha_k0, ha_k1, heq_k1, hik0, hik1, hs0, hs1, ha_lp, hiat_lp, hsb_lp] at h4b
              omega
          exact ⟨fun h => absurd h248 h, fun _ _ => ⟨ck0, ck1, hck0_b, hck1_b, hmem_k, hlk0, hlk1, hck_diff⟩,
            fun _ h0 => absurd h0 h232, by have := hlp_all.1.1; omega⟩
      · have c27' := c27; rw [c14] at c27'
        simp only [h248, ne_eq, not_false_eq_true, ↓reduceIte, true_and, or_false] at c27'
        have ha_su : ¬ (paramInt L 248 .w64 + (b.1 : ℤ) * 4 < 0) := by have := p248.2.2.1; omega
        rcases hisu : MemRead.intAt? M₀ (paramInt L 248 .w64 + (b.1 : ℤ) * 4).toNat .w32 with _ | zsu
        · exfalso
          by_cases h240 : paramInt L 240 .w64 = 0
          · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p248.2.1, p240.2.1, h248, h240, ha_su, hisu] at h4b
          · have hiat_lp : MemRead.intAt? M₀ (paramInt L 240 .w64 + (b.1 : ℤ) * 4).toNat .w32 = some (batchLp L M₀ b.1) := by
              rw [heq_lp]; simp [MemRead.intAt?, (hlp_all.2 h240).2]
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p248.2.1, p240.2.1, h248, h240, ha_su, hisu, ha_lp, hiat_lp] at h4b
        have hsu_diff : signedBits .w32 zsu - batchLp L M₀ b.1 = (sz.seqlen_k b : ℤ) := by
          by_cases h240 : paramInt L 240 .w64 = 0
          · have hlp0 : batchLp L M₀ b.1 = 0 := by simp [batchLp, h240]
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p248.2.1, p240.2.1, h248, h240, ha_su, hisu] at h4b
            omega
          · have hiat_lp : MemRead.intAt? M₀ (paramInt L 240 .w64 + (b.1 : ℤ) * 4).toNat .w32 = some (batchLp L M₀ b.1) := by
              rw [heq_lp]; simp [MemRead.intAt?, (hlp_all.2 h240).2]
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p248.2.1, p240.2.1, h248, h240, ha_su, hisu, ha_lp, hiat_lp, hsb_lp] at h4b
            omega
        have hfsu := load_of_intAt?_fits hM hisu
        have hsu_nn : 0 ≤ signedBits .w32 zsu := by have := hlp_all.1.1; omega
        obtain ⟨hzsu_31, hzsu_sb⟩ := (signedBits_nonneg_iff_of_fits hfsu.2.1 hfsu.2.2).mp hsu_nn
        simp only [Width.bits, Nat.reduceSub] at hzsu_31
        rw [hzsu_sb] at hsu_diff
        have hb_zsu : (b.1 : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast b.2
        have heq_su : (paramInt L 248 .w64 + 4 * (b.1 : ℤ)).toNat = (paramInt L 248 .w64 + (b.1 : ℤ) * 4).toNat := by congr 1; ring
        refine ⟨fun _ => ⟨zsu, ⟨hfsu.2.1, hzsu_31⟩, by linarith [c27', hb_zsu], by rw [heq_su]; exact hfsu.1, hsu_diff⟩,
          fun h0 _ => absurd h0 h248, fun h0 _ => absurd h0 h248, ?_⟩
        by_cases h232 : paramInt L 232 .w64 = 0
        · have hck0_z : batchCuK0 L M₀ b.1 = 0 := by simp [batchCuK0, h232]
          rw [hck0_z, add_zero]; exact hlp_all.1.2
        · obtain ⟨ck0, ck1, hck0_b, hck1_b, hck0_eq, _, _, hik0, hik1, _, _⟩ := hck_raw.2 h232
          have ha_k0 : ¬ (paramInt L 232 .w64 + (b.1 : ℤ) * 4 < 0) := by have := p232.2.2.1; omega
          have ha_k1 : ¬ (paramInt L 232 .w64 + ↑((b : ℕ) + 1) * 4 < 0) := by have := p232.2.2.1; push_cast; omega
          have heq_k1 : (paramInt L 232 .w64 + ↑((b : ℕ) + 1) * 4).toNat = (paramInt L 232 .w64 + ((b.1 : ℤ) + 1) * 4).toNat := by push_cast; rfl
          have hs0 := signedBits_w32_of_lt hck0_b.2
          have hs1 := signedBits_w32_of_lt hck1_b.2
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            p248.2.1, p232.2.1, h248, h232, ha_su, hisu, hzsu_sb, ha_k0, ha_k1, heq_k1, hik0, hik1, hs0, hs1] at h21b
          have hsu_le_ck : zsu ≤ ck1 - ck0 := by
            try simp only [reduceCtorEq, false_and, exists_false, or_false, Bool.and_eq_true, decide_eq_true_eq] at h21b
            try (split_ifs at h21b <;> try dsimp at h21b <;> simp_all)
            try simp_all
          omega
    refine ⟨{
      hlk_cap   := hlk_cap_all b
      hq_le     := hq_all.2.1
      hq_eq     := hq_all.2.2.1
      hcu_q_mem := hq_all.2.2.2.1
      hcu_q_bnd := hq_all.2.2.2.2.1
      hcu_q_cell := hq_all.2.2.2.2.2.1
      hcu_q     := hq_all.2.2.2.2.2.2
      hlp_bnd   := hlp_all.1
      hlp_cell  := hlp_all.2
      hcu_k_bnd := hck_raw.1
      hcu_k_cell0 := fun h232 => by
        obtain ⟨ck0, _, _, _, hck_eq, _, hmem_k, _, _, hlk0, _⟩ := hck_raw.2 h232
        exact ⟨hmem_k, hck_eq ▸ hlk0⟩
      hcu_k_no_su := hsu_and_lk.2.1
      hsu_k     := hsu_and_lk.1
      hlk_00    := hsu_and_lk.2.2.1
      hlk_eq_even := fun h232 h240 h248 => by
        have h00 := hsu_and_lk.2.2.1 h248 h232
        simp [batchLp, h240] at h00; exact h00.symm
      hlp_add_cuk_lt := hsu_and_lk.2.2.2
    }, hq_all.1⟩
  have hp180_fn : 0 < sz.B → 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31 :=
    fun hB => (h_batch_and_180 ⟨0, hB⟩).2
  have hgx_fn : 0 < sz.B → (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 127) / 128 := by
    intro hB
    have hb180 := hp180_fn hB
    have hsb180 := signedBits_w32_of_lt hb180.2
    have gx := c52.1
    rw [hsb180, Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ paramInt L 180 .w32 + 128 - 1)] at gx
    omega
  have hp464_224_fn : paramInt L 464 .w8 ≠ 0 → paramInt L 224 .w64 ≠ 0 := by
    intro h464
    simp only [h464, ne_eq, not_false_eq_true, ↓reduceIte] at c47
    simpa using c47
  exact {
    hntid     := hntid
    hcx_lim   := hcx_lim
    hcy_lim   := hcy_lim
    hcz_lim   := hcz_lim
    hgx       := hgx_fn
    hgy       := hgy_eq
    hgz       := hgz_eq
    hload_0 := p0.1, hint_0 := p0.2.1, hbnd_0 := p0.2.2
    hload_8 := p8.1, hint_8 := p8.2.1, hbnd_8 := p8.2.2
    hload_16 := p16.1, hint_16 := p16.2.1, hbnd_16 := p16.2.2
    hload_24 := p24.1, hint_24 := p24.2.1, hbnd_24 := p24.2.2
    hload_32 := p32.1, hint_32 := p32.2.1, hbnd_32 := p32.2.2
    hload_40 := p40.1, hint_40 := p40.2.1, hbnd_40 := p40.2.2
    hload_48 := p48.1, hint_48 := p48.2.1, hbnd_48 := p48.2.2
    hload_56 := p56.1, hint_56 := p56.2.1, hbnd_56 := p56.2.2
    hload_64 := p64.1, hint_64 := p64.2.1, hbnd_64 := p64.2.2
    hload_72 := p72.1, hint_72 := p72.2.1, hbnd_72 := p72.2.2
    hload_80 := p80.1, hint_80 := p80.2.1, hbnd_80 := p80.2.2
    hload_88 := p88.1, hint_88 := p88.2.1, hbnd_88 := p88.2.2
    hload_96 := p96.1, hint_96 := p96.2.1, hbnd_96 := p96.2.2
    hload_104 := p104.1, hint_104 := p104.2.1, hbnd_104 := p104.2.2
    hload_112 := p112.1, hint_112 := p112.2.1, hbnd_112 := p112.2.2
    hload_128 := p128.1, hint_128 := p128.2.1, hbnd_128 := p128.2.2
    hload_136 := p136.1, hint_136 := p136.2.1, hbnd_136 := p136.2.2
    hload_144 := p144.1, hint_144 := p144.2.1, hbnd_144 := p144.2.2
    hload_160 := p160.1, hint_160 := p160.2.1, hbnd_160 := p160.2.2
    hload_176 := p176.1, hint_176 := p176.2.1, hbnd_176 := p176.2.2
    hload_180 := p180.1, hint_180 := p180.2.1, hbnd_180 := p180.2.2
    hload_184 := p184.1, hint_184 := p184.2.1, hbnd_184 := p184.2.2
    hload_188 := p188.1, hint_188 := p188.2.1, hbnd_188 := p188.2.2
    hload_212 := p212.1, hint_212 := p212.2.1, hbnd_212 := p212.2.2
    hload_224 := p224.1, hint_224 := p224.2.1, hbnd_224 := p224.2.2
    hload_232 := p232.1, hint_232 := p232.2.1, hbnd_232 := p232.2.2
    hload_240 := p240.1, hint_240 := p240.2.1, hbnd_240 := p240.2.2
    hload_248 := p248.1, hint_248 := p248.2.1, hbnd_248 := p248.2.2
    hload_264 := p264.1, hint_264 := p264.2.1, hbnd_264 := p264.2.2
    hload_464 := p464.1, hint_464 := p464.2.1, hbnd_464 := p464.2.2
    hload_465 := p465.1, hint_465 := p465.2.1, hbnd_465 := p465.2.2
    h_b       := ⟨h_b_eq, h_b_31⟩
    h_h       := ⟨h_h_eq, h_h_31⟩
    h_g       := ⟨h_g_eq, h_g_31⟩
    h_hk_pos  := h_hk_pos
    h_d       := h_d_b
    h_p180    := hp180_fn
    h_p184    := h_lk_pos_b
    h_p264    := c43.1
    h_p464_224 := hp464_224_fn
    h_flags   := ⟨⟨p464.2.2.1, c46.2.1⟩, ⟨p465.2.2.1, c46.2.2⟩⟩
    hp_align  := ⟨Int.emod_eq_zero_of_dvd c32.1, Int.emod_eq_zero_of_dvd c32.2.1,
                  Int.emod_eq_zero_of_dvd c32.2.2.1, Int.emod_eq_zero_of_dvd c32.2.2.2⟩
    hs_q      := ⟨c33.1, c33.2.1, c33.2.2.1⟩
    hs_k      := ⟨c33.2.2.2.1, c33.2.2.2.2.1, c33.2.2.2.2.2.1⟩
    hs_v      := ⟨c33.2.2.2.2.2.2.1, c33.2.2.2.2.2.2.2.1, c33.2.2.2.2.2.2.2.2.1⟩
    hs_o      := ⟨c33.2.2.2.2.2.2.2.2.2.1, c33.2.2.2.2.2.2.2.2.2.2.1, c33.2.2.2.2.2.2.2.2.2.2.2⟩
    h_even_mn := h_emn
    h_batch   := fun b => (h_batch_and_180 b).1
  }

/-! ## 5. View Layout Evaluation Lemmas (`q`, `k`, `v`, `o`, `softmax_lse`) -/

set_option maxHeartbeats 8000000 in
private theorem eval_q_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : (memSpec (𝕜 := 𝕜)).State sz} {i_in : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.inputs[0]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ bi ii hi di : ℤ,
        view.shape.InShape [bi, ii, hi, di] ↔
          ∃ hb : 0 ≤ bi ∧ bi < sz.B,
            (0 ≤ ii ∧ ii < sz.seqlen_q ⟨bi.toNat, by omega⟩) ∧
            (0 ≤ hi ∧ hi < sz.Hk * sz.G) ∧ (0 ≤ di ∧ di < sz.D)) ∧
      (∀ e : Spec.Shape.Index view.shape,
        ∃ x : ExtReal 𝕜, (⌞(view.tensor (s_st, i_in))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (bi ii hi di : ℤ),
        Spec.Shape.Index.toInts e = [bi, ii, hi, di] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L 0 .w64 +
            ((if paramInt L 224 .w64 = 0 then bi * signedBits .w64 (paramInt L 24 .w64)
              else batchCuQ0 L M₀ bi.toNat * signedBits .w64 (paramInt L 48 .w64)) +
             ii * signedBits .w64 (paramInt L 48 .w64) +
             hi * signedBits .w64 (paramInt L 72 .w64) + di) * 2) (.float .bf16))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_kernel_spec] at hlay
  injection hlay with hl; subst hl
  refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
  · intro bi ii hi di
    simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
    exact ⟨fun ⟨hb, hi, hh, hd⟩ => ⟨hb, hi, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
           fun ⟨hb, hi, hh, hd⟩ => ⟨hb, hi, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
  · intro ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩
    exact ⟨((i_in.q b_f i_f h_f d_f : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩
  · intro ⟨b_f, i_f, h_f, d_f, ⟨⟩⟩ bi ii hi di he
    simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
    rcases he with ⟨rfl, rfl, rfl, rfl⟩
    simp only [Int.toNat_natCast]
    by_cases h224 : paramInt L 224 .w64 = 0
    · simp only [h224, ↓reduceIte]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_0, F.hint_224, F.hint_24, F.hint_48, F.hint_72, h224]
    · simp only [h224, ↓reduceIte]
      have bf := F.h_batch b_f
      have hp : ¬ (paramInt L 224 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_224.1; omega
      have heq_a : (paramInt L 224 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 224 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
      have hiat : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchCuQ0 L M₀ b_f.1) := by
        rw [heq_a]; simp [MemRead.intAt?, (bf.hcu_q_cell h224).2.2.2]
      have hsc := signedBits_w32_of_lt bf.hcu_q_bnd.2
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_0, F.hint_224, F.hint_48, F.hint_72, h224, hp, hiat, hsc]

set_option maxHeartbeats 8000000 in
private theorem eval_kv_in_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : (memSpec (𝕜 := 𝕜)).State sz} {i_in : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) (vw : Nat) (hvw : vw = 1 ∨ vw = 2)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let p_off := if vw = 1 then 8 else 16
    let b_off := if vw = 1 then 32 else 40
    let r_off := if vw = 1 then 56 else 64
    let h_off := if vw = 1 then 80 else 88
    ∃ view, layout.inputs[vw]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ bi ji gi di : ℤ,
        view.shape.InShape [bi, ji, gi, di] ↔
          ∃ hb : 0 ≤ bi ∧ bi < sz.B,
            (0 ≤ ji ∧ ji < sz.seqlen_k ⟨bi.toNat, by omega⟩) ∧
            (0 ≤ gi ∧ gi < sz.Hk) ∧ (0 ≤ di ∧ di < sz.D)) ∧
      (∀ e : Spec.Shape.Index view.shape,
        ∃ x : ExtReal 𝕜, (⌞(view.tensor (s_st, i_in))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (bi ji gi di : ℤ),
        Spec.Shape.Index.toInts e = [bi, ji, gi, di] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L p_off .w64 +
            (((if paramInt L 232 .w64 = 0 then bi * signedBits .w64 (paramInt L b_off .w64)
               else batchCuK0 L M₀ bi.toNat * signedBits .w64 (paramInt L r_off .w64)) +
              batchLp L M₀ bi.toNat * signedBits .w64 (paramInt L r_off .w64)) +
             ji * signedBits .w64 (paramInt L r_off .w64) +
             gi * signedBits .w64 (paramInt L h_off .w64) + di) * 2) (.float .bf16))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_kernel_spec] at hlay
  injection hlay with hl; subst hl
  rcases hvw with rfl | rfl
  · refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
    · intro bi ji gi di
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hj, hg, hd⟩ => ⟨hb, hj, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
             fun ⟨hb, hj, hg, hd⟩ => ⟨hb, hj, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
    · intro ⟨b_f, j_f, g_f, d_f, ⟨⟩⟩
      exact ⟨((i_in.k b_f j_f g_f d_f : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩
    · intro ⟨b_f, j_f, g_f, d_f, ⟨⟩⟩ bi ji gi di he
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      simp only [↓reduceIte, Int.toNat_natCast]
      have bf := F.h_batch b_f
      by_cases h232 : paramInt L 232 .w64 = 0 <;> by_cases h240 : paramInt L 240 .w64 = 0
      · have hlp0 : batchLp L M₀ b_f.1 = 0 := by simp [batchLp, h240]
        simp only [h232, ↓reduceIte, hlp0, zero_mul, add_zero]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_8, F.hint_232, F.hint_240, F.hint_32, F.hint_56, F.hint_80, h232, h240]
      · simp only [h232, ↓reduceIte]
        have hp_lp : ¬ (paramInt L 240 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_240.1; omega
        have heq_lp : (paramInt L 240 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 240 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
        have hiat_lp : MemRead.intAt? M₀ (paramInt L 240 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchLp L M₀ b_f.1) := by
          rw [heq_lp]; simp [MemRead.intAt?, (bf.hlp_cell h240).2]
        have hsc_lp := signedBits_w32_of_lt bf.hlp_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_8, F.hint_232, F.hint_240, F.hint_32, F.hint_56, F.hint_80, h232, h240, hp_lp, hiat_lp, hsc_lp]
      · have hlp0 : batchLp L M₀ b_f.1 = 0 := by simp [batchLp, h240]
        simp only [h232, ↓reduceIte, hlp0, zero_mul, add_zero]
        have hp_ck : ¬ (paramInt L 232 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_232.1; omega
        have heq_ck : (paramInt L 232 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 232 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
        have hiat_ck : MemRead.intAt? M₀ (paramInt L 232 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchCuK0 L M₀ b_f.1) := by
          rw [heq_ck]; simp [MemRead.intAt?, (bf.hcu_k_cell0 h232).2]
        have hsc_ck := signedBits_w32_of_lt bf.hcu_k_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_8, F.hint_232, F.hint_240, F.hint_56, F.hint_80, h232, h240, hp_ck, hiat_ck, hsc_ck]
      · simp only [h232, ↓reduceIte]
        have hp_ck : ¬ (paramInt L 232 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_232.1; omega
        have heq_ck : (paramInt L 232 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 232 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
        have hiat_ck : MemRead.intAt? M₀ (paramInt L 232 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchCuK0 L M₀ b_f.1) := by
          rw [heq_ck]; simp [MemRead.intAt?, (bf.hcu_k_cell0 h232).2]
        have hsc_ck := signedBits_w32_of_lt bf.hcu_k_bnd.2
        have hp_lp : ¬ (paramInt L 240 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_240.1; omega
        have heq_lp : (paramInt L 240 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 240 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
        have hiat_lp : MemRead.intAt? M₀ (paramInt L 240 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchLp L M₀ b_f.1) := by
          rw [heq_lp]; simp [MemRead.intAt?, (bf.hlp_cell h240).2]
        have hsc_lp := signedBits_w32_of_lt bf.hlp_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_8, F.hint_232, F.hint_240, F.hint_56, F.hint_80, h232, h240, hp_ck, hiat_ck, hsc_ck, hp_lp, hiat_lp, hsc_lp]
  · refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
    · intro bi ji gi di
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hj, hg, hd⟩ => ⟨hb, hj, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
             fun ⟨hb, hj, hg, hd⟩ => ⟨hb, hj, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
    · intro ⟨b_f, j_f, g_f, d_f, ⟨⟩⟩
      exact ⟨((i_in.v b_f j_f g_f d_f : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩
    · intro ⟨b_f, j_f, g_f, d_f, ⟨⟩⟩ bi ji gi di he
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      simp only [show ¬ (2 = 1) by decide, ↓reduceIte, Int.toNat_natCast]
      have bf := F.h_batch b_f
      by_cases h232 : paramInt L 232 .w64 = 0 <;> by_cases h240 : paramInt L 240 .w64 = 0
      · have hlp0 : batchLp L M₀ b_f.1 = 0 := by simp [batchLp, h240]
        simp only [h232, ↓reduceIte, hlp0, zero_mul, add_zero]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_16, F.hint_232, F.hint_240, F.hint_40, F.hint_64, F.hint_88, h232, h240]
      · simp only [h232, ↓reduceIte]
        have hp_lp : ¬ (paramInt L 240 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_240.1; omega
        have heq_lp : (paramInt L 240 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 240 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
        have hiat_lp : MemRead.intAt? M₀ (paramInt L 240 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchLp L M₀ b_f.1) := by
          rw [heq_lp]; simp [MemRead.intAt?, (bf.hlp_cell h240).2]
        have hsc_lp := signedBits_w32_of_lt bf.hlp_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_16, F.hint_232, F.hint_240, F.hint_40, F.hint_64, F.hint_88, h232, h240, hp_lp, hiat_lp, hsc_lp]
      · have hlp0 : batchLp L M₀ b_f.1 = 0 := by simp [batchLp, h240]
        simp only [h232, ↓reduceIte, hlp0, zero_mul, add_zero]
        have hp_ck : ¬ (paramInt L 232 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_232.1; omega
        have heq_ck : (paramInt L 232 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 232 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
        have hiat_ck : MemRead.intAt? M₀ (paramInt L 232 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchCuK0 L M₀ b_f.1) := by
          rw [heq_ck]; simp [MemRead.intAt?, (bf.hcu_k_cell0 h232).2]
        have hsc_ck := signedBits_w32_of_lt bf.hcu_k_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_16, F.hint_232, F.hint_240, F.hint_64, F.hint_88, h232, h240, hp_ck, hiat_ck, hsc_ck]
      · simp only [h232, ↓reduceIte]
        have hp_ck : ¬ (paramInt L 232 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_232.1; omega
        have heq_ck : (paramInt L 232 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 232 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
        have hiat_ck : MemRead.intAt? M₀ (paramInt L 232 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchCuK0 L M₀ b_f.1) := by
          rw [heq_ck]; simp [MemRead.intAt?, (bf.hcu_k_cell0 h232).2]
        have hsc_ck := signedBits_w32_of_lt bf.hcu_k_bnd.2
        have hp_lp : ¬ (paramInt L 240 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_240.1; omega
        have heq_lp : (paramInt L 240 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 240 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
        have hiat_lp : MemRead.intAt? M₀ (paramInt L 240 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchLp L M₀ b_f.1) := by
          rw [heq_lp]; simp [MemRead.intAt?, (bf.hlp_cell h240).2]
        have hsc_lp := signedBits_w32_of_lt bf.hlp_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_16, F.hint_232, F.hint_240, F.hint_64, F.hint_88, h232, h240, hp_ck, hiat_ck, hsc_ck, hp_lp, hiat_lp, hsc_lp]

set_option maxHeartbeats 8000000 in
private theorem eval_o_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.outputs[0]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ bi ii hi di : ℤ,
        view.shape.InShape [bi, ii, hi, di] ↔
          ∃ hb : 0 ≤ bi ∧ bi < sz.B,
            (0 ≤ ii ∧ ii < sz.seqlen_q ⟨bi.toNat, by omega⟩) ∧
            (0 ≤ hi ∧ hi < sz.Hk * sz.G) ∧ (0 ≤ di ∧ di < sz.D)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (bi ii hi di : ℤ),
        Spec.Shape.Index.toInts e = [bi, ii, hi, di] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L 112 .w64 +
            ((if paramInt L 224 .w64 = 0 then bi * signedBits .w64 (paramInt L 128 .w64)
              else batchCuQ0 L M₀ bi.toNat * signedBits .w64 (paramInt L 136 .w64)) +
             ii * signedBits .w64 (paramInt L 136 .w64) +
             hi * signedBits .w64 (paramInt L 144 .w64) + di) * 2) (.float .bf16))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_kernel_spec] at hlay
  injection hlay with hl; subst hl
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
    simp only [Int.toNat_natCast]
    by_cases h224 : paramInt L 224 .w64 = 0
    · simp only [h224, ↓reduceIte]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_112, F.hint_224, F.hint_128, F.hint_136, F.hint_144, h224]
    · simp only [h224, ↓reduceIte]
      have bf := F.h_batch b_f
      have hp : ¬ (paramInt L 224 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_224.1; omega
      have heq_a : (paramInt L 224 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 224 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
      have hiat : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchCuQ0 L M₀ b_f.1) := by
        rw [heq_a]; simp [MemRead.intAt?, (bf.hcu_q_cell h224).2.2.2]
      have hsc := signedBits_w32_of_lt bf.hcu_q_bnd.2
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_112, F.hint_224, F.hint_136, F.hint_144, h224, hp, hiat, hsc]

set_option maxHeartbeats 8000000 in
private theorem eval_lse_out_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.outputs[1]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ bi hi ii : ℤ,
        view.shape.InShape [bi, hi, ii] ↔
          ∃ hb : 0 ≤ bi ∧ bi < sz.B,
            (0 ≤ hi ∧ hi < sz.Hk * sz.G) ∧
            (0 ≤ ii ∧ ii < sz.seqlen_q ⟨bi.toNat, by omega⟩)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (bi hi ii : ℤ),
        Spec.Shape.Index.toInts e = [bi, hi, ii] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L 160 .w64 +
            (if paramInt L 465 .w8 ≠ 0 then ((hi * paramInt L 180 .w32 + ii) * (sz.B : ℤ) + bi)
             else if paramInt L 464 .w8 ≠ 0 then (hi * paramInt L 212 .w32 + ii + batchCuQ0 L M₀ bi.toNat)
             else ((bi * (sz.Hk * sz.G : ℤ) + hi) * paramInt L 180 .w32 + ii)) * 4) (.float .fp32))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_kernel_spec] at hlay
  injection hlay with hl; subst hl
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
    simp only [Int.toNat_natCast]
    have bf := F.h_batch b_f
    have hs176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by rw [F.h_b.1]; exact signedBits_w32_of_lt F.h_b.2
    have hs96  : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by rw [F.h_h.1]; exact signedBits_w32_of_lt F.h_h.2
    have hs180 := signedBits_w32_of_lt (F.h_p180 b_f.pos).2
    by_cases h465 : paramInt L 465 .w8 = 0
    · simp only [h465, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases h464 : paramInt L 464 .w8 = 0
      · simp only [h464, ne_eq, not_true_eq_false, ↓reduceIte]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_160, F.hint_465, F.hint_464, F.hint_96, F.hint_180, h465, h464, hs96, hs180]
      · simp only [h464, ne_eq, not_false_eq_true, ↓reduceIte]
        have h224 := F.h_p464_224 h464
        obtain ⟨_, _, hp212_31, hld_cuq⟩ := bf.hcu_q_cell h224
        have hs212 := signedBits_w32_of_lt hp212_31
        have hp : ¬ (paramInt L 224 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_224.1; omega
        have heq_a : (paramInt L 224 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 224 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
        have hiat : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchCuQ0 L M₀ b_f.1) := by
          rw [heq_a]; simp [MemRead.intAt?, hld_cuq]
        have hsc := signedBits_w32_of_lt bf.hcu_q_bnd.2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_160, F.hint_465, F.hint_464, F.hint_212, F.hint_224, h465, h464, h224, hs212, hp, hiat, hsc]
    · simp only [h465, ne_eq, not_false_eq_true, ↓reduceIte]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        F.hint_160, F.hint_465, F.hint_180, F.hint_176, h465, hs180, hs176]

/-! ## 6. `cuts_hold`, Spine, Loop, LSE, & Shared `.w64` DAG Lemmas -/

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl
  cases hcl

private structure SpineFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (cid : Dim3) (t : Nat) (b : Fin sz.B) (env : Var → Option (Val 𝕜)) : Prop where
  hq_lt     : 128 * cid.x < sz.seqlen_q b
  h_t1      : evalInt env M₀ t1 = some (if 128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ) then 1 else 0)
  h_t13 : evalInt env M₀ t13 = some (cid.y : ℤ)
  h_t41 : evalInt env M₀ t41 = some (cid.y : ℤ)
  h_t15 : evalInt env M₀ t15 = some (cid.z : ℤ)
  h_t43 : evalInt env M₀ t43 = some (cid.z : ℤ)
  h_t16 : evalInt env M₀ t16 = some (128 * (cid.x : ℤ))
  h_t45 : evalInt env M₀ t45 = some (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))
  h_t139 : evalInt env M₀ t139 = some ((cid.z / sz.G : ℕ) : ℤ)
  h_t151 : evalInt env M₀ t151 = some ((cid.z / sz.G : ℕ) : ℤ)
  h_t137 : evalInt env M₀ t137 = some 0
  h_t142 : evalInt env M₀ t142 = some (sz.seqlen_k b : ℤ)
  h_t144 : evalInt env M₀ t144 = some ((sz.seqlen_k b / 64 : ℕ) : ℤ)
  h_t148 : evalInt env M₀ t148 = some ((sz.seqlen_k b / 64 : ℕ) : ℤ)
  h_t145 : evalInt env M₀ t145 = some (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)
  h64_nb_p184_su64 : Eval64 env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t148) ((sz.seqlen_k b / 64 : ℕ) : ℤ)
  h_t6 : evalInt env M₀ t6 = some ((sz.seqlen_q b : ℤ) - 128 * (cid.x : ℤ))

private theorem eval_t1_emn {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B)
    (bf : BatchFacts L M₀ sz b) {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hcx : cid.x < L.nctaid.x) :
    evalInt env M₀ t1 = some (if 128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ) then 1 else 0) := by
  have hB_pos : 0 < sz.B := b.pos
  have hp180_b := F.h_p180 hB_pos
  have hq_eq : (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 := bf.hq_eq F.h_even_mn.1
  have ht0 : evalInt env M₀ t0 = some (128 * (cid.x : ℤ)) := by
    unfold t0
    rw [evalInt_shl32_lit (bas := .b) 7 7 rfl (by decide) he.hcx,
        show (cid.x : ℤ) * 2 ^ 7 = 128 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by have := F.hgx hB_pos; omega)]
  have hp180 := evalInt_env_param he M₀ F.hload_180
  rw [← hq_eq] at hp180
  unfold t1
  have hsp := evalInt_setp_s32 (c := .le) hp180 ht0
  simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : (sz.seqlen_q b : ℤ) < 2147483648),
    toSigned_w32_of_lt (by have := F.hgx hB_pos; omega : 128 * (cid.x : ℤ) < 2147483648)] at hsp
  rw [evalInt_pnot hsp]; congr 1; split_ifs <;> omega

set_option maxHeartbeats 8000000 in
private theorem eval_spine_emn {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1)
    (bf : BatchFacts L M₀ sz b) {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y)
    (hcz : cid.z < L.nctaid.z) (ht : t < 128) (ht1 : HoldsIn env M₀ t1) :
    SpineFacts L M₀ sz cid t b env := by
  have hB_pos : 0 < sz.B := b.pos
  have hp180_b := F.h_p180 hB_pos
  have hq_eq : (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 := bf.hq_eq F.h_even_mn.1
  have hlk_eq : (sz.seqlen_k b : ℤ) = paramInt L 184 .w32 :=
    bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1
  have ht1_ev := eval_t1_emn F b bf he hcx
  have hq_lt : 128 * cid.x < sz.seqlen_q b := by have := holdsIn_of_evalInt_ite ht1_ev ht1; omega
  have ht0 : evalInt env M₀ t0 = some (128 * (cid.x : ℤ)) := by
    unfold t0
    rw [evalInt_shl32_lit (bas := .b) 7 7 rfl (by decide) he.hcx,
        show (cid.x : ℤ) * 2 ^ 7 = 128 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by have := F.hgx hB_pos; omega)]
  have hp180 := evalInt_env_param he M₀ F.hload_180
  have hcy_su64 : evalInt env M₀ t13 = some (cid.y : ℤ) :=
    evalInt_cvt_s32_64_nonneg (sd := false) he.hcy (Nat.cast_nonneg _) (by have := F.hcy_lim; omega)
  have hcy_u64 : evalInt env M₀ t41 = some (cid.y : ℤ) :=
    evalInt_cvt_u32_u64 he.hcy (Nat.cast_nonneg _) (by have := F.hcy_lim; omega)
  have hcz_su64 : evalInt env M₀ t15 = some (cid.z : ℤ) :=
    evalInt_cvt_s32_64_nonneg (sd := false) he.hcz (Nat.cast_nonneg _) (by have := F.hcz_lim; omega)
  have hcz_u64 : evalInt env M₀ t43 = some (cid.z : ℤ) := evalInt_cvt_u32_u64 he.hcz (Nat.cast_nonneg _) (by have := F.hcz_lim; omega)
  have hcx_u64 := evalInt_cvt_s32_64_nonneg (sd := false) (he.hcx (M := M₀)) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
  have hcx128_u64 : evalInt env M₀ t16 = some (128 * (cid.x : ℤ)) := by
    unfold t16
    rw [evalInt_mulLo64 (bas := .s) hcx_u64 (evalInt_const env M₀ 128),
        show (cid.x : ℤ) * 128 = 128 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by have := F.hcx_lim; omega)]
  have ht8_tid : evalInt env M₀ t44 = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t44 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hcx128_t8 : evalInt env M₀ t45 = some (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) := by
    unfold t45
    have hmw := evalInt_mulWide_u32 he.hcx (evalInt_const env M₀ 128) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega) (by decide) (by decide)
    have hor := evalInt_or_b64 hmw ht8_tid (by positivity) (by have := F.hcx_lim; omega) (Nat.cast_nonneg _) (by omega)
    rw [show ((cid.x : ℤ) * 128).toNat = 128 * cid.x by omega, Int.toNat_natCast,
        or_eq_add_of_dvd 7 ⟨cid.x, by ring⟩ (by omega : t / 8 < 2 ^ 7)] at hor
    exact hor.trans (congrArg some (by omega))
  have hG_pos : 0 < sz.G := by have := F.hgz; nlinarith
  have hg32 : evalInt env M₀ t138 = some ((cid.z / sz.G : ℕ) : ℤ) := by
    unfold t138
    have hp104 : evalInt env M₀ (.var (.param 104 .w32)) = some (sz.G : ℤ) := by
      rw [← F.h_g.1]; exact evalInt_env_param he M₀ F.hload_104
    rw [evalInt_div_s32_var he.hcz hp104 (Nat.cast_nonneg _) (by have := F.hcz_lim; omega) (by exact_mod_cast hG_pos) F.h_g.2]
    congr 1
  have hg_s64 : evalInt env M₀ t139 = some ((cid.z / sz.G : ℕ) : ℤ) :=
    evalInt_cvt_s32_64_nonneg (sd := true) hg32 (Nat.cast_nonneg _) (by have := Nat.div_le_self cid.z sz.G; have := F.hcz_lim; omega)
  have hg_su64 : evalInt env M₀ t151 = some ((cid.z / sz.G : ℕ) : ℤ) :=
    evalInt_cvt_s32_64_nonneg (sd := false) hg32 (Nat.cast_nonneg _) (by have := Nat.div_le_self cid.z sz.G; have := F.hcz_lim; omega)
  have hp240_0 : evalInt env M₀ t106 = some 1 := by
    unfold t106; have hp := evalInt_env_param he M₀ F.hload_240; rw [F.h_even_mn.2.2.1] at hp
    simpa [Cmp.eval] using evalInt_setp_s64 (c := .eq) hp (evalInt_const env M₀ 0)
  have hlp32 : evalInt env M₀ t136 = some 0 := by
    unfold t136; exact evalInt_selp_true hp240_0 (evalInt_const env M₀ 0) _
  have hlp_s64 : evalInt env M₀ t137 = some 0 :=
    evalInt_cvt_s32_64_nonneg (sd := true) hlp32 (by decide) (by decide)
  have hp248_0 : evalInt env M₀ t109 = some 1 := by
    unfold t109; have hp := evalInt_env_param he M₀ F.hload_248; rw [F.h_even_mn.2.2.2.1] at hp
    simpa [Cmp.eval] using evalInt_setp_s64 (c := .eq) hp (evalInt_const env M₀ 0)
  have hp264_0 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 264 .w64)) (.const 0)) = some 1 := by
    have hp := evalInt_env_param he M₀ F.hload_264; rw [F.h_p264] at hp
    simpa [Cmp.eval] using evalInt_setp_s64 (c := .eq) hp (evalInt_const env M₀ 0)
  have hp184 := evalInt_env_param he M₀ F.hload_184
  have hlk32 : evalInt env M₀ t142 = some (sz.seqlen_k b : ℤ) := by
    unfold t142
    have hsub := evalInt_sub32_exact (bas := .s) hp184 hlp32 (by have := F.h_p184; omega) (by have := F.h_p184; omega)
    have hsel_kn := evalInt_selp_true hp264_0 (evalInt_const env M₀ 0) (.var (.param 188 .w32))
    have hadd := evalInt_add32_exact (bas := .s) hsub hsel_kn (by have := F.h_p184; omega) (by have := F.h_p184; omega)
    rw [sub_zero, add_zero, ← hlk_eq] at hadd
    exact evalInt_selp_true hp248_0 hadd _
  have hlk_cap := bf.hlk_cap
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; omega
  have hnb32 : evalInt env M₀ t144 = some ((sz.seqlen_k b / 64 : ℕ) : ℤ) := by
    unfold t144
    have hpl : evalInt env M₀ t143 = some ((sz.seqlen_k b : ℤ) + 63) := by
      unfold t143; exact evalInt_add32_exact (bas := .s) hlk32 (evalInt_const env M₀ 63) (by omega) (by omega)
    rw [evalInt_cdiv_64_s32 hpl (by omega) (by omega)]
    congr 1; omega
  have hnb_p184_32 : evalInt env M₀ t148 = some ((sz.seqlen_k b / 64 : ℕ) : ℤ) := by
    unfold t148
    have ha := evalInt_add32_exact (bas := .s) hp184 (evalInt_const env M₀ 63) (by omega) (by omega)
    have hd := evalInt_div_s32_var ha (evalInt_const env M₀ 64) (by omega) (by omega) (by decide) (by decide)
    exact hd.trans (by congr 1; omega)
  have hnb_pos : 1 ≤ sz.seqlen_k b / 64 := by omega
  have hnb_cap : sz.seqlen_k b / 64 ≤ 4096 := by omega
  have hnbm1_32 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t144 (.const 4294967295)) =
      some (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1) := by
    rw [evalInt_add32_mod (bas := .s) hnb32 (evalInt_const env M₀ 4294967295), add_m1_mod32 (by omega) (by omega)]
  have hnbm1_64 : evalInt env M₀ t145 = some (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1) :=
    evalInt_cvt_s32_64_nonneg (sd := true) hnbm1_32 (by omega) (by omega)
  have h64_nb_p184_su64 : Eval64 env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t148) ((sz.seqlen_k b / 64 : ℕ) : ℤ) :=
    eval64_of_evalInt (evalInt_cvt_s32_64_nonneg (sd := false) hnb_p184_32 (by omega) (by omega))
  have ht6 : evalInt env M₀ t6 = some ((sz.seqlen_q b : ℤ) - 128 * (cid.x : ℤ)) := by
    unfold t6; rw [← hq_eq] at hp180
    exact evalInt_sub32_exact (bas := .s) hp180 ht0 (by omega) (by omega)
  exact ⟨hq_lt, ht1_ev, hcy_su64, hcy_u64, hcz_su64, hcz_u64, hcx128_u64, hcx128_t8, hg_s64, hg_su64,
    hlp_s64, hlk32, hnb32, hnb_p184_32, hnbm1_64, h64_nb_p184_su64, ht6⟩

set_option maxHeartbeats 8000000 in
private theorem eval_kv_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (hgrid : InGrid L summary.ntid cid t)
    (b : Fin sz.B) (hb_eq : cid.y = b.1) (bf : BatchFacts L M₀ sz b) :
    LoopSummary.TripsCounted (some kvReadLoop) (cutThreadEnv cuts L cid t) M₀ ∧
    (HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 →
      65 ≤ sz.seqlen_k b ∧ 2 ≤ sz.seqlen_k b / 64 ∧
      evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) := by
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let env := cutThreadEnv cuts L cid t
  have he : EnvAgrees L cid t env := envAgrees_cutThreadEnv cuts L cid t
  have hcore : HoldsIn env M₀ t173 →
      65 ≤ sz.seqlen_k b ∧ 2 ≤ sz.seqlen_k b / 64 ∧
      evalInt env M₀ t193 = some (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1) ∧
      HoldsIn env M₀ t194 := by
    intro hent
    have S := eval_spine_emn F b hb_eq bf he hcx hcy hcz ht (holdsIn_and_left hent)
    have hent_r := holdsIn_and_right hent
    have hsp_lk := evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := bf.hlk_cap; omega) (by decide)
    have hlk_ge : 65 ≤ sz.seqlen_k b := by have := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp_lk) hent_r; omega
    have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
    have hnb_ge2 : 2 ≤ sz.seqlen_k b / 64 := by omega
    let nb : ℤ := ((sz.seqlen_k b / 64 : ℕ) : ℤ)
    have hlk_cap := bf.hlk_cap
    have hnb_cap : sz.seqlen_k b / 64 ≤ 4096 := by omega
    have hnbm2_64 : evalInt env M₀ t191 = some (nb - 2) := by
      unfold t191 t190
      have ha1 := evalInt_add32_mod (bas := .s) S.h_t144 (evalInt_const env M₀ 4294967293)
      have ha2 := evalInt_add32_mod (bas := .s) ha1 (evalInt_const env M₀ 1)
      rw [Int.emod_add_emod, show (nb + 4294967293) + 1 = nb + 4294967294 by ring,
          add_m2_mod32 (by dsimp only [nb]; omega) (by dsimp only [nb]; omega)] at ha2
      exact evalInt_cvt_s32_64_nonneg (sd := true) ha2 (by dsimp only [nb]; omega) (by dsimp only [nb]; omega)
    have hmax : evalInt env M₀ t192 = some (nb - 2) := by
      unfold t192
      rw [evalInt_max_s64 (evalInt_const env M₀ 0) hnbm2_64 (by decide) (by decide) (by dsimp only [nb]; omega) (by dsimp only [nb]; omega)]
      congr 1; dsimp only [nb]; omega
    have htrips : evalInt env M₀ t193 = some (nb - 1) := by
      unfold t193
      rw [evalInt_add64 (bas := .s) hmax (evalInt_const env M₀ 1),
          show (nb - 2) + 1 = nb - 1 by ring,
          Int.emod_eq_of_lt (by dsimp only [nb]; omega) (by dsimp only [nb]; omega)]
    have hthold : HoldsIn env M₀ t194 := by
      unfold t194
      have hm := evalInt_mulLo64 (bas := .s) (evalInt_const env M₀ (-1)) hmax
      have ha := evalInt_add64 (bas := .s) hnbm2_64 hm
      rw [Int.add_emod_emod, show (nb - 2) + -1 * (nb - 2) = 0 by ring] at ha
      simp only [Int.zero_emod] at ha
      have hsp := evalInt_setp_s64 (c := .ge) ha (evalInt_const env M₀ (-2147483648))
      rw [holdsIn_iff_evalInt hsp]; decide
    exact ⟨hlk_ge, hnb_ge2, htrips, hthold⟩
  exact ⟨fun hent => (hcore hent).2.2.2, fun hent => ⟨(hcore hent).1, (hcore hent).2.1, (hcore hent).2.2.1⟩⟩

private theorem eval_nbm2_terms_emn {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {cid : Dim3} {t : Nat} {b : Fin sz.B} {env : Var → Option (Val 𝕜)}
    (bf : BatchFacts L M₀ sz b) (S : SpineFacts L M₀ sz cid t b env)
    (hnb_ge2 : 2 ≤ sz.seqlen_k b / 64) :
    Eval64 env M₀ t191 (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) ∧
    Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) t174) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) ∧
    Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) t148 (.const 4294967294))) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) ∧
    Eval64 env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) t174 (.const 64)) ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64) := by
  have hlk_cap := bf.hlk_cap
  have hnb_cap : sz.seqlen_k b / 64 ≤ 4096 := by omega
  have hnbm2_32 : evalInt env M₀ t174 = some (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) := by
    unfold t174
    rw [evalInt_add32_mod (bas := .s) S.h_t144 (evalInt_const env M₀ 4294967294), add_m2_mod32 (by omega) (by omega)]
  have hnbm2_s64 : Eval64 env M₀ t191 (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) := by
    unfold t191 t190
    have ha1 := evalInt_add32_mod (bas := .s) S.h_t144 (evalInt_const env M₀ 4294967293)
    have ha2 := evalInt_add32_mod (bas := .s) ha1 (evalInt_const env M₀ 1)
    rw [Int.emod_add_emod, show (((sz.seqlen_k b / 64 : ℕ) : ℤ) + 4294967293) + 1 = ((sz.seqlen_k b / 64 : ℕ) : ℤ) + 4294967294 by ring,
        add_m2_mod32 (by omega) (by omega)] at ha2
    exact eval64_of_evalInt (evalInt_cvt_s32_64_nonneg (sd := true) ha2 (by omega) (by omega))
  have hnbm2_u64 : Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) t174) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) :=
    eval64_of_evalInt (evalInt_cvt_u32_u64 hnbm2_32 (by omega) (by omega))
  have hnbm2_p184_32 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t148 (.const 4294967294)) = some (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) := by
    rw [evalInt_add32_mod (bas := .s) S.h_t148 (evalInt_const env M₀ 4294967294), add_m2_mod32 (by omega) (by omega)]
  have hnbm2_p184_u64 := eval64_of_evalInt (evalInt_cvt_u32_u64 hnbm2_p184_32 (by omega) (by omega))
  have hmw := eval64_of_evalInt (evalInt_mulWide_u32 hnbm2_32 (evalInt_const env M₀ 64) (by omega) (by omega) (by decide) (by decide))
  exact ⟨hnbm2_s64, hnbm2_u64, hnbm2_p184_u64, hmw⟩

private theorem eval_iter_terms_emn {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat} {b : Fin sz.B}
    (bf : BatchFacts L M₀ sz b) (iter : Nat)
    (S : SpineFacts L M₀ sz cid t b (cutIterEnv cuts L cid t (some kvReadLoop) iter))
    (hnb_ge2 : 2 ≤ sz.seqlen_k b / 64) (hiter_le : iter ≤ sz.seqlen_k b / 64 - 2) :
    let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
    ∃ z_blk,
      evalInt env M₀ t208 = some z_blk ∧
      z_blk = (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) % 2 ^ 32 ∧
      Eval64 env M₀ t195 (-(64 * (iter : ℤ))) ∧
      (iter + 3 ≤ sz.seqlen_k b / 64 →
        Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) t208) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) ∧
        Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t148 (.const 4294967293)) t207)) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) := by
  intro env
  have hlk_cap := bf.hlk_cap
  have hnb_cap : sz.seqlen_k b / 64 ≤ 4096 := by omega
  have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := rfl
  have hmul_it : evalInt env M₀ t207 = some ((- (iter : ℤ)) % 2 ^ 32) := by
    unfold t207
    have hit_v : SymTerm.evalVal env M₀ (.var (.iter 0)) = some (.int iter) := rfl
    have hm1_v : SymTerm.evalVal env M₀ (.const (-1)) = some (.int (-1)) := rfl
    dsimp only [evalInt]; rw [SymTerm.evalVal]
    simp only [Option.bind_eq_bind, hit_v, hm1_v, Option.bind_some, fn2_evalVal_ibin, fn2_eval_mulLo, Width.bits, Option.map_some, Option.some.injEq]
    congr 1; ring
  have hnbm3_32 : evalInt env M₀ t190 = some ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3) % 2 ^ 32) := by
    unfold t190
    rw [evalInt_add32_mod (bas := .s) S.h_t144 (evalInt_const env M₀ 4294967293), add_m3_mod32_eq]
  have hblk_raw : evalInt env M₀ t208 = some (((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3) - (iter : ℤ)) % 2 ^ 32) := by
    unfold t208
    rw [evalInt_add32_mod (bas := .s) hnbm3_32 hmul_it, Int.emod_add_emod, Int.add_emod_emod]
    apply congrArg (fun z => some (z % 2 ^ 32)); ring
  have h64_neg : Eval64 env M₀ t195 (-(64 * (iter : ℤ))) := by
    unfold t195
    exact eval64_of_mod ((evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-64))).trans (by congr 1; congr 1; ring))
  refine ⟨_, hblk_raw, rfl, h64_neg, fun hk3 => ?_⟩
  have hblk_ex : evalInt env M₀ t208 = some (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) := by
    rw [hblk_raw, Int.emod_eq_of_lt (by omega) (by omega)]
  have hnbm3_p184 := evalInt_add32_mod (bas := .s) S.h_t148 (evalInt_const env M₀ 4294967293)
  have hblk_p184 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t148 (.const 4294967293)) t207) =
      some (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) := by
    rw [evalInt_add32_mod (bas := .s) hnbm3_p184 hmul_it, Int.emod_add_emod, Int.add_emod_emod,
        show (((sz.seqlen_k b / 64 : ℕ) : ℤ) + 4294967293) + -(iter : ℤ) = (((sz.seqlen_k b / 64 : ℕ) : ℤ) - (iter : ℤ)) + 4294967293 by ring,
        add_m3_mod32 (by omega) (by omega)]
    congr 1; omega
  exact ⟨eval64_of_evalInt (evalInt_cvt_u32_u64 hblk_ex (by omega) (by omega)),
         eval64_of_evalInt (evalInt_cvt_u32_u64 hblk_p184 (by omega) (by omega))⟩

set_option maxHeartbeats 8000000 in
private theorem eval_lse_addr_emn {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (hSafe : Safe3162 L M₀ sz)
    {cid : Dim3} {t : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1) (bf : BatchFacts L M₀ sz b)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    {r_term : SymTerm} {r_val : Nat}
    (hr : evalInt env M₀ r_term = some (r_val : ℤ))
    (hrow_lt : 128 * cid.x + r_val < sz.seqlen_q b) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 160 .w64))
      (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t12
        (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) r_term t11))) (.const 2))) =
    some ((paramInt L 160 .w64 +
      (if paramInt L 465 .w8 ≠ 0 then (((cid.z : ℤ) * paramInt L 180 .w32 + ((128 * cid.x + r_val : ℕ) : ℤ)) * (sz.B : ℤ) + (cid.y : ℤ))
       else if paramInt L 464 .w8 ≠ 0 then ((cid.z : ℤ) * paramInt L 212 .w32 + ((128 * cid.x + r_val : ℕ) : ℤ) + batchCuQ0 L M₀ cid.y)
       else (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((128 * cid.x + r_val : ℕ) : ℤ))) * 4) % 2 ^ 64) := by
  have hB_pos : 0 < sz.B := b.pos
  have hH_pos : 0 < sz.Hk * sz.G := by rw [← F.hgz]; omega
  have hp180_b := F.h_p180 hB_pos
  have hq_eq : (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 := bf.hq_eq F.h_even_mn.1
  have hp464_0 : paramInt L 464 .w8 = 0 := by
    by_contra h464; exact F.h_p464_224 h464 F.h_even_mn.1
  have ht7 : evalInt env M₀ t7 = some 0 := by
    unfold t7; have hp := evalInt_env_param he M₀ F.hload_464; rw [hp464_0] at hp
    exact evalInt_cvt_u8_u16 hp (by decide) (by decide)
  have ht8 : evalInt env M₀ t8 = some (if paramInt L 465 .w8 = 0 then 1 else 0) := by
    unfold t8
    have hc := evalInt_cvt_u8_u16 (evalInt_env_param he M₀ F.hload_465) F.hbnd_465.1 F.hbnd_465.2
    exact evalInt_setp_eq0_s16 hc (by have := F.h_flags.2; omega)
  have ht9 : evalInt env M₀ t9 = some 0 := by
    unfold t9
    have hsp := evalInt_setp_s16 (c := .ne) ht7 (evalInt_const env M₀ 0)
    simp only [Cmp.eval, show toSigned .w16 0 = 0 by decide, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hsp
    have hand := evalInt_pbin_and hsp ht8
    simpa using hand
  have ht10 : evalInt env M₀ t10 = some 1 := by
    unfold t10; simpa using evalInt_setp_eq0_s16 ht7 (by decide)
  have ht0 : evalInt env M₀ t0 = some (128 * (cid.x : ℤ)) := by
    unfold t0
    rw [evalInt_shl32_lit (bas := .b) 7 7 rfl (by decide) he.hcx,
        show (cid.x : ℤ) * 2 ^ 7 = 128 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have hbhq_31 := hSafe.1
  have hcy_lt : cid.y < sz.B := by rw [← F.hgy]; exact hcy
  have hcz_lt : cid.z < sz.Hk * sz.G := by rw [← F.hgz]; exact hcz
  have hcy_z : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast hcy_lt
  have hcz_z : (cid.z : ℤ) + 1 ≤ (sz.Hk * sz.G : ℤ) := by exact_mod_cast hcz_lt
  have hB_z : 0 < (sz.B : ℤ) := by exact_mod_cast hB_pos
  have hH_z : 1 ≤ (sz.Hk * sz.G : ℤ) := by exact_mod_cast hH_pos
  have hq1 : 1 ≤ paramInt L 180 .w32 := by omega
  by_cases h465 : paramInt L 465 .w8 = 0
  · simp only [h465, ne_eq, not_true_eq_false, ↓reduceIte, hp464_0] at ht8 ⊢
    have ht11 : evalInt env M₀ t11 = some 1 := by unfold t11; exact evalInt_selp_true ht8 (evalInt_const env M₀ 1) _
    have hp96 : evalInt env M₀ (.var (.param 96 .w32)) = some (sz.Hk * sz.G : ℤ) := by
      rw [← F.h_h.1]; exact evalInt_env_param he M₀ F.hload_96
    obtain ⟨h_qh_lt, h_qhy_lt, h_mad_lt0⟩ :=
      lse_row_lt_of_bhq hp180_b.1 (Nat.cast_nonneg _) hcy_z (Nat.cast_nonneg _) hcz_z hbhq_31
    have h_hq_32 := evalInt_mulLo32_exact (bas := .s) (evalInt_env_param he M₀ F.hload_180) hp96 (mul_nonneg hp180_b.1 (Nat.cast_nonneg _)) (by omega)
    have h_sel10_hq := evalInt_selp_true ht10 h_hq_32 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 212 .w32)) (.var (.param 96 .w32)))
    have h_sel_in := evalInt_selp_true ht8 h_sel10_hq (.const 1)
    have h_b_hq := evalInt_mulLo32_exact (bas := .s) h_sel_in he.hcy (mul_nonneg (mul_nonneg hp180_b.1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by omega)
    have h_sel_c := evalInt_selp_zero (a := .const 0) ht9 h_b_hq
    have h_sel10_a := evalInt_selp_true ht10 (evalInt_env_param he M₀ F.hload_180) (.var (.param 212 .w32))
    have h_sel_a := evalInt_selp_true ht8 h_sel10_a (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.var (.param 180 .w32)))
    have h_mad_nn0 : 0 ≤ paramInt L 180 .w32 * (cid.z : ℤ) + paramInt L 180 .w32 * (sz.Hk * sz.G : ℤ) * (cid.y : ℤ) :=
      add_nonneg (mul_nonneg hp180_b.1 (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg hp180_b.1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    have h_mad := evalInt_madLo32_exact (bas := .s) h_sel_a he.hcz h_sel_c h_mad_nn0 (by omega)
    have h_mad64 := evalInt_cvt_s32_64_nonneg (sd := true) h_mad h_mad_nn0 h_mad_lt0
    have h_cx1 := evalInt_mulLo32_exact (bas := .s) ht0 ht11 (by omega) (by omega)
    rw [mul_one] at h_cx1
    have h_cx64 := evalInt_cvt_s32_64_nonneg (sd := true) h_cx1 (by omega) (by omega)
    have h_s1 := evalInt_selp_zero (a := .app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) (.var (.sreg .ctaidY)))) ht9 (evalInt_const env M₀ 0)
    have ht12 : EvalMod64 env M₀ t12 ((cid.z : ℤ) * paramInt L 180 .w32 + paramInt L 180 .w32 * (sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + 128 * (cid.x : ℤ)) := by
      unfold t12
      have ha1 := evalMod64_add (bas := .s) (eval64_of_evalInt h_s1) (eval64_of_evalInt h_mad64)
      have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt h_cx64)
      exact ha2.trans (by congr 1; congr 1; ring)
    have h_rm := evalInt_mulLo32_exact (bas := .s) hr ht11 (by omega) (by omega)
    rw [mul_one] at h_rm
    have h_rm64 := evalInt_cvt_s32_64_nonneg (sd := true) h_rm (by omega) (by omega)
    have h_tot := evalMod64_add (bas := .s) (eval64_of_mod ht12) (eval64_of_evalInt h_rm64)
    have h_sh2 := evalMod64_shl (bas := .b) 2 2 rfl (by decide) (eval64_of_mod h_tot)
    have h_fin := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_160) (eval64_of_mod h_sh2)
    exact h_fin.trans (by congr 1; congr 1; push_cast; ring)
  · have h465_1 : paramInt L 465 .w8 = 1 := by have := F.h_flags.2; omega
    simp only [h465_1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, zero_ne_one] at ht8 ⊢
    have hp176 : evalInt env M₀ (.var (.param 176 .w32)) = some (sz.B : ℤ) := by
      rw [← F.h_b.1]; exact evalInt_env_param he M₀ F.hload_176
    have ht11 : evalInt env M₀ t11 = some (sz.B : ℤ) := by unfold t11; exact evalInt_selp_zero ht8 hp176
    have h_cx_B := mul_B_lt_of_bhq hB_z hH_z (by positivity) (by omega : 128 * (cid.x : ℤ) ≤ paramInt L 180 .w32) hbhq_31
    have h_r_B := mul_B_lt_of_bhq hB_z hH_z (Nat.cast_nonneg _) (by omega : (r_val : ℤ) ≤ paramInt L 180 .w32) hbhq_31
    have h_bq_B := mul_B_lt_of_bhq hB_z hH_z (by omega) (le_refl _) hbhq_31
    have h_bq := evalInt_mulLo32_exact (bas := .s) hp176 (evalInt_env_param he M₀ F.hload_180) (by positivity) (by linarith [h_bq_B.1])
    have h_sel_a := evalInt_selp_zero (a := .app3 .selp t10 (.var (.param 180 .w32)) (.var (.param 212 .w32))) ht8 h_bq
    have h_sel_in := evalInt_selp_zero (a := .app3 .selp t10 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) (.var (.param 96 .w32))) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 212 .w32)) (.var (.param 96 .w32)))) ht8 (evalInt_const env M₀ 1)
    have h_1y := evalInt_mulLo32_exact (bas := .s) h_sel_in he.hcy (by omega) (by have := F.h_b.2; omega)
    rw [one_mul] at h_1y
    have h_sel_c := evalInt_selp_zero (a := .const 0) ht9 h_1y
    have h_mad_lt : ((sz.B : ℤ) * paramInt L 180 .w32) * (cid.z : ℤ) + (cid.y : ℤ) < 2 ^ 31 := by
      have h1 : ((sz.B : ℤ) * paramInt L 180 .w32) * ((cid.z : ℤ) + 1) ≤ ((sz.B : ℤ) * paramInt L 180 .w32) * (sz.Hk * sz.G : ℤ) :=
        mul_le_mul_of_nonneg_left hcz_z (by positivity)
      have h2 : (sz.B : ℤ) ≤ (sz.B : ℤ) * paramInt L 180 .w32 := le_mul_of_one_le_right (by positivity) hq1
      have h3 : ((sz.B : ℤ) * paramInt L 180 .w32) * (sz.Hk * sz.G : ℤ) = (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * paramInt L 180 .w32 := by ring
      linarith
    have h_mad := evalInt_madLo32_exact (bas := .s) h_sel_a he.hcz h_sel_c (by positivity) (by omega)
    have h_mad64 := evalInt_cvt_s32_64_nonneg (sd := true) h_mad (by positivity) h_mad_lt
    have h_cxb := evalInt_mulLo32_exact (bas := .s) ht0 ht11 (by positivity) (by linarith [h_cx_B.2])
    have h_cx64 := evalInt_cvt_s32_64_nonneg (sd := true) h_cxb (by positivity) h_cx_B.2
    have h_s1 := evalInt_selp_zero (a := .app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) (.var (.sreg .ctaidY)))) ht9 (evalInt_const env M₀ 0)
    have ht12 : EvalMod64 env M₀ t12 (((sz.B : ℤ) * paramInt L 180 .w32) * (cid.z : ℤ) + (cid.y : ℤ) + 128 * (cid.x : ℤ) * (sz.B : ℤ)) := by
      unfold t12
      have ha1 := evalMod64_add (bas := .s) (eval64_of_evalInt h_s1) (eval64_of_evalInt h_mad64)
      have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt h_cx64)
      exact ha2.trans (by congr 1; congr 1; ring)
    have h_rm := evalInt_mulLo32_exact (bas := .s) hr ht11 (by positivity) (by linarith [h_r_B.2])
    have h_rm64 := evalInt_cvt_s32_64_nonneg (sd := true) h_rm (by positivity) h_r_B.2
    have h_tot := evalMod64_add (bas := .s) (eval64_of_mod ht12) (eval64_of_evalInt h_rm64)
    have h_sh2 := evalMod64_shl (bas := .b) 2 2 rfl (by decide) (eval64_of_mod h_tot)
    have h_fin := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_160) (eval64_of_mod h_sh2)
    exact h_fin.trans (by congr 1; congr 1; push_cast; ring)

private theorem eval_lse_emn_indices {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B) (bf : BatchFacts L M₀ sz b)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (S : SpineFacts L M₀ sz cid t b env)
    {t_rt t_rk : SymTerm} {r_in : Nat}
    (hrt : evalInt env M₀ t_rt = some ((128 * cid.x + r_in : ℕ) : ℤ))
    (hrk : evalInt env M₀ t_rk = some ((128 * cid.x + r_in : ℕ) : ℤ))
    (hr_lt : r_in < 128) :
    (ViewElem.mk 1 [
      t13,
      .app3 .selp t14 t15 (.app2 (.ibin .add ⟨.s, .w64⟩) t15 (.app2 (.ibin .div ⟨.s, .w64⟩) t_rk t20)),
      .app3 .selp t14 t_rt (.app2 (.ibin .rem ⟨.s, .w64⟩) t_rk t20)
    ]).indicesAt env M₀ = some [(cid.y : ℤ), (cid.z : ℤ), ((128 * cid.x + r_in : ℕ) : ℤ)] := by
  have hp180_b := F.h_p180 b.pos
  have hq_eq : (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 := bf.hq_eq F.h_even_mn.1
  have hq_mod : sz.seqlen_q b % 128 = 0 := by have := F.h_even_mn.2.2.2.2.2; omega
  have hrow_lt : 128 * cid.x + r_in < sz.seqlen_q b := by have := S.hq_lt; omega
  have ht20 : evalInt env M₀ t20 = some (sz.seqlen_q b : ℤ) := by
    unfold t20
    have hp := evalInt_env_param he M₀ F.hload_180; rw [← hq_eq] at hp
    exact evalInt_cvt_s32_64_nonneg (sd := true) hp (Nat.cast_nonneg _) (by omega)
  have ht14 : ∃ z, evalInt env M₀ t14 = some z := by
    unfold t14
    exact ⟨_, evalInt_pbin_and
      (evalInt_setp_s64 (c := .eq) (evalInt_env_param he M₀ F.hload_464) (evalInt_const env M₀ 0))
      (evalInt_setp_s64 (c := .eq) (evalInt_env_param he M₀ F.hload_465) (evalInt_const env M₀ 0))⟩
  have hdiv0 : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t_rk t20) = some 0 := by
    rw [evalInt_div_s64_var hrk ht20 (Nat.cast_nonneg _) (by omega) (by omega) (by omega),
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hrow_lt)]
  have hadd_z : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t15 (.app2 (.ibin .div ⟨.s, .w64⟩) t_rk t20)) = some (cid.z : ℤ) := by
    rw [evalInt_add64 (bas := .s) S.h_t15 hdiv0, add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := F.hcz_lim; omega)]
  have hrem_r : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t_rk t20) = some ((128 * cid.x + r_in : ℕ) : ℤ) := by
    rw [evalInt_rem_s64_var hrk ht20 (Nat.cast_nonneg _) (by omega) (by omega) (by omega),
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hrow_lt)]
  obtain ⟨z14, hz14⟩ := ht14
  have hi1 : evalInt env M₀ (.app3 .selp t14 t15 (.app2 (.ibin .add ⟨.s, .w64⟩) t15 (.app2 (.ibin .div ⟨.s, .w64⟩) t_rk t20))) = some (cid.z : ℤ) := by
    by_cases h1 : z14 = 1
    · subst h1; exact evalInt_selp_true hz14 S.h_t15 _
    · rw [evalInt, evalVal_selp_ne_one (evalVal_of_evalInt hz14) h1, ← evalInt]; exact hadd_z
  have hi2 : evalInt env M₀ (.app3 .selp t14 t_rt (.app2 (.ibin .rem ⟨.s, .w64⟩) t_rk t20)) = some ((128 * cid.x + r_in : ℕ) : ℤ) := by
    by_cases h1 : z14 = 1
    · subst h1; exact evalInt_selp_true hz14 hrt _
    · rw [evalInt, evalVal_selp_ne_one (evalVal_of_evalInt hz14) h1, ← evalInt]; exact hrem_r
  exact indicesAt_3_eq (v := 1) S.h_t13 hi1 hi2

private structure W64OQ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (cid : Dim3) (t : Nat) (b : Fin sz.B) (env : Var → Option (Val 𝕜)) : Prop where
  hm_t19 : EvalMod64 env M₀ t19 (((128 * (cid.x : ℤ)) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ))
  hm_t34 : EvalMod64 env M₀ t34 ((((8 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ))
  hm_t37 : EvalMod64 env M₀ t37 ((((64 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ))
  hm_t40 : EvalMod64 env M₀ t40 ((((72 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ))
  hm_t46 : EvalMod64 env M₀ t46 (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64))))
  hm_t47 : EvalMod64 env M₀ t47 ((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64))))))
  hm_t66 : EvalMod64 env M₀ t66 (((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + (128 : ℤ))
  hm_t79 : EvalMod64 env M₀ t79 ((16 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)))
  hm_t77 : EvalMod64 env M₀ t77 ((signedBits .w64 (paramInt L 136 .w64)) * 32)
  hm_t78 : EvalMod64 env M₀ t78 (((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32))
  hm_t81 : EvalMod64 env M₀ t81 ((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ))
  hm_t83 : EvalMod64 env M₀ t83 ((32 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)))
  hm_t82 : EvalMod64 env M₀ t82 ((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32))
  hm_t85 : EvalMod64 env M₀ t85 (((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ))
  hm_t87 : EvalMod64 env M₀ t87 ((48 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)))
  hm_t86 : EvalMod64 env M₀ t86 (((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32))
  hm_t89 : EvalMod64 env M₀ t89 ((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ))
  hm_t91 : EvalMod64 env M₀ t91 ((64 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)))
  hm_t90 : EvalMod64 env M₀ t90 ((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32))
  hm_t93 : EvalMod64 env M₀ t93 (((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ))
  hm_t95 : EvalMod64 env M₀ t95 ((80 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)))
  hm_t94 : EvalMod64 env M₀ t94 (((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32))
  hm_t97 : EvalMod64 env M₀ t97 ((((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ))
  hm_t99 : EvalMod64 env M₀ t99 ((96 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)))
  hm_t98 : EvalMod64 env M₀ t98 ((((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32))
  hm_t101 : EvalMod64 env M₀ t101 (((((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ))
  hm_t103 : EvalMod64 env M₀ t103 ((112 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)))
  hm_t102 : EvalMod64 env M₀ t102 (((((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32))
  hm_t105 : EvalMod64 env M₀ t105 ((((((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ))
  hm_t111 : EvalMod64 env M₀ t111 ((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ)))
  hm_t112 : EvalMod64 env M₀ t112 ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64)))
  hm_t113 : EvalMod64 env M₀ t113 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))))
  hm_t114 : EvalMod64 env M₀ t114 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64)))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))))))
  hm_t115 : EvalMod64 env M₀ t115 ((signedBits .w64 (paramInt L 48 .w64)) * 16)
  hm_t116 : EvalMod64 env M₀ t116 (((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))
  hm_t117 : EvalMod64 env M₀ t117 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))
  hm_t118 : EvalMod64 env M₀ t118 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))))
  hm_t119 : EvalMod64 env M₀ t119 ((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))
  hm_t120 : EvalMod64 env M₀ t120 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))
  hm_t121 : EvalMod64 env M₀ t121 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))))
  hm_t122 : EvalMod64 env M₀ t122 (((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))
  hm_t123 : EvalMod64 env M₀ t123 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))
  hm_t124 : EvalMod64 env M₀ t124 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))))
  hm_t125 : EvalMod64 env M₀ t125 ((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))
  hm_t126 : EvalMod64 env M₀ t126 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))
  hm_t127 : EvalMod64 env M₀ t127 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))))
  hm_t128 : EvalMod64 env M₀ t128 (((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))
  hm_t129 : EvalMod64 env M₀ t129 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))
  hm_t130 : EvalMod64 env M₀ t130 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))))
  hm_t131 : EvalMod64 env M₀ t131 ((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))
  hm_t132 : EvalMod64 env M₀ t132 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))
  hm_t133 : EvalMod64 env M₀ t133 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))))
  hm_t134 : EvalMod64 env M₀ t134 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))
  hm_t135 : EvalMod64 env M₀ t135 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)))))

set_option maxHeartbeats 8000000 in
private theorem eval_w64oq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (ht : t < 128)
    (S : SpineFacts L M₀ sz cid t b env) :
    W64OQ L M₀ sz cid t b env := by
  have ht_t3 : evalInt env M₀ t3 = some (((t / 32) * 16 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t3 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t4 : evalInt env M₀ t4 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t4 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t5 : evalInt env M₀ t5 = some (((t / 32) * 16 + (t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t5 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t17 : evalInt env M₀ t17 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t17 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t18 : evalInt env M₀ t18 = some (((t / 32) * 16 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t18 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t33 : evalInt env M₀ t33 = some (((t / 32) * 16 + (t % 32) / 4 + 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t33 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t36 : evalInt env M₀ t36 = some (((t / 32) * 16 + (t % 32) / 4 + 64 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t36 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t39 : evalInt env M₀ t39 = some (((t / 32) * 16 + (t % 32) / 4 + 72 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t39 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 72 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t42 : evalInt env M₀ t42 = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t44 : evalInt env M₀ t44 = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t44 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t61 : evalInt env M₀ t61 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t67 : evalInt env M₀ t67 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t72 : evalInt env M₀ t72 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hm_t19 : EvalMod64 env M₀ t19 (((128 * (cid.x : ℤ)) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) := by unfold t19; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_evalInt S.h_t16) (eval64_of_evalInt ht_t17))) (eval64_of_evalInt ht_t18))
  have hm_t34 : EvalMod64 env M₀ t34 ((((8 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) := by unfold t34; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 8) (eval64_of_evalInt S.h_t16))) (eval64_of_evalInt ht_t17))) (eval64_of_evalInt ht_t18))
  have hm_t37 : EvalMod64 env M₀ t37 ((((64 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) := by unfold t37; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 64) (eval64_of_evalInt S.h_t16))) (eval64_of_evalInt ht_t17))) (eval64_of_evalInt ht_t18))
  have hm_t40 : EvalMod64 env M₀ t40 ((((72 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) := by unfold t40; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 72) (eval64_of_evalInt S.h_t16))) (eval64_of_evalInt ht_t17))) (eval64_of_evalInt ht_t18))
  have hm_t46 : EvalMod64 env M₀ t46 (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) := by unfold t46; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_128) (eval64_of_evalInt S.h_t41))) (eval64_of_evalInt ht_t42))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_144) (eval64_of_evalInt S.h_t43))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_evalInt S.h_t45) (eval64_stride he M₀ F.hload_136))))
  have hm_t47 : EvalMod64 env M₀ t47 ((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) := by unfold t47; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_112) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t46) (eval64_of_mod hm_t46))))
  have hm_t66 : EvalMod64 env M₀ t66 (((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + (128 : ℤ)) := by unfold t66; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t47) (eval64_const env M₀ 128))
  have hm_t79 : EvalMod64 env M₀ t79 ((16 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) := by unfold t79; exact (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.h_t45))
  have hm_t77 : EvalMod64 env M₀ t77 ((signedBits .w64 (paramInt L 136 .w64)) * 32) := by unfold t77; exact (evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136))
  have hm_t78 : EvalMod64 env M₀ t78 (((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) := by unfold t78; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t47) (eval64_of_mod hm_t77))
  have hm_t81 : EvalMod64 env M₀ t81 ((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ)) := by unfold t81; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t78) (eval64_const env M₀ 128))
  have hm_t83 : EvalMod64 env M₀ t83 ((32 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) := by unfold t83; exact (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.h_t45))
  have hm_t82 : EvalMod64 env M₀ t82 ((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) := by unfold t82; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t78) (eval64_of_mod hm_t77))
  have hm_t85 : EvalMod64 env M₀ t85 (((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ)) := by unfold t85; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t82) (eval64_const env M₀ 128))
  have hm_t87 : EvalMod64 env M₀ t87 ((48 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) := by unfold t87; exact (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.h_t45))
  have hm_t86 : EvalMod64 env M₀ t86 (((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) := by unfold t86; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t82) (eval64_of_mod hm_t77))
  have hm_t89 : EvalMod64 env M₀ t89 ((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ)) := by unfold t89; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t86) (eval64_const env M₀ 128))
  have hm_t91 : EvalMod64 env M₀ t91 ((64 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) := by unfold t91; exact (evalMod64_add (bas := .s) (eval64_const env M₀ 64) (eval64_of_evalInt S.h_t45))
  have hm_t90 : EvalMod64 env M₀ t90 ((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) := by unfold t90; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t86) (eval64_of_mod hm_t77))
  have hm_t93 : EvalMod64 env M₀ t93 (((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ)) := by unfold t93; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t90) (eval64_const env M₀ 128))
  have hm_t95 : EvalMod64 env M₀ t95 ((80 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) := by unfold t95; exact (evalMod64_add (bas := .s) (eval64_const env M₀ 80) (eval64_of_evalInt S.h_t45))
  have hm_t94 : EvalMod64 env M₀ t94 (((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) := by unfold t94; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t90) (eval64_of_mod hm_t77))
  have hm_t97 : EvalMod64 env M₀ t97 ((((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ)) := by unfold t97; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t94) (eval64_const env M₀ 128))
  have hm_t99 : EvalMod64 env M₀ t99 ((96 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) := by unfold t99; exact (evalMod64_add (bas := .s) (eval64_const env M₀ 96) (eval64_of_evalInt S.h_t45))
  have hm_t98 : EvalMod64 env M₀ t98 ((((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) := by unfold t98; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t94) (eval64_of_mod hm_t77))
  have hm_t101 : EvalMod64 env M₀ t101 (((((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ)) := by unfold t101; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t98) (eval64_const env M₀ 128))
  have hm_t103 : EvalMod64 env M₀ t103 ((112 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) := by unfold t103; exact (evalMod64_add (bas := .s) (eval64_const env M₀ 112) (eval64_of_evalInt S.h_t45))
  have hm_t102 : EvalMod64 env M₀ t102 (((((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) := by unfold t102; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t98) (eval64_of_mod hm_t77))
  have hm_t105 : EvalMod64 env M₀ t105 ((((((((((paramInt L 112 .w64) + ((((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))) + (((((signedBits .w64 (paramInt L 128 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 144 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 136 .w64)))))) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + ((signedBits .w64 (paramInt L 136 .w64)) * 32)) + (128 : ℤ)) := by unfold t105; exact (evalMod64_add (bas := .b) (eval64_of_mod hm_t102) (eval64_const env M₀ 128))
  have hm_t111 : EvalMod64 env M₀ t111 ((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) := by unfold t111; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_24) (eval64_of_evalInt S.h_t41))) (eval64_of_evalInt ht_t42))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_72) (eval64_of_evalInt S.h_t43))))
  have hm_t112 : EvalMod64 env M₀ t112 ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) := by unfold t112; exact (evalMod64_mulLo (bas := .s) (eval64_of_evalInt S.h_t45) (eval64_stride he M₀ F.hload_48))
  have hm_t113 : EvalMod64 env M₀ t113 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64)))) := by unfold t113; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t111) (eval64_of_mod hm_t112))
  have hm_t114 : EvalMod64 env M₀ t114 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64)))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64)))))) := by unfold t114; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t113) (eval64_of_mod hm_t113))))
  have hm_t115 : EvalMod64 env M₀ t115 ((signedBits .w64 (paramInt L 48 .w64)) * 16) := by unfold t115; exact (evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_48))
  have hm_t116 : EvalMod64 env M₀ t116 (((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) := by unfold t116; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t112) (eval64_of_mod hm_t115))
  have hm_t117 : EvalMod64 env M₀ t117 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) := by unfold t117; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t111) (eval64_of_mod hm_t116))
  have hm_t118 : EvalMod64 env M₀ t118 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))))) := by unfold t118; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t117) (eval64_of_mod hm_t117))))
  have hm_t119 : EvalMod64 env M₀ t119 ((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) := by unfold t119; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t116) (eval64_of_mod hm_t115))
  have hm_t120 : EvalMod64 env M₀ t120 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) := by unfold t120; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t111) (eval64_of_mod hm_t119))
  have hm_t121 : EvalMod64 env M₀ t121 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))))) := by unfold t121; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t120) (eval64_of_mod hm_t120))))
  have hm_t122 : EvalMod64 env M₀ t122 (((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) := by unfold t122; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t119) (eval64_of_mod hm_t115))
  have hm_t123 : EvalMod64 env M₀ t123 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) := by unfold t123; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t111) (eval64_of_mod hm_t122))
  have hm_t124 : EvalMod64 env M₀ t124 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))))) := by unfold t124; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t123) (eval64_of_mod hm_t123))))
  have hm_t125 : EvalMod64 env M₀ t125 ((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) := by unfold t125; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t122) (eval64_of_mod hm_t115))
  have hm_t126 : EvalMod64 env M₀ t126 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) := by unfold t126; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t111) (eval64_of_mod hm_t125))
  have hm_t127 : EvalMod64 env M₀ t127 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))))) := by unfold t127; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t126) (eval64_of_mod hm_t126))))
  have hm_t128 : EvalMod64 env M₀ t128 (((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) := by unfold t128; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t125) (eval64_of_mod hm_t115))
  have hm_t129 : EvalMod64 env M₀ t129 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) := by unfold t129; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t111) (eval64_of_mod hm_t128))
  have hm_t130 : EvalMod64 env M₀ t130 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))))) := by unfold t130; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t129) (eval64_of_mod hm_t129))))
  have hm_t131 : EvalMod64 env M₀ t131 ((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) := by unfold t131; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t128) (eval64_of_mod hm_t115))
  have hm_t132 : EvalMod64 env M₀ t132 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) := by unfold t132; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t111) (eval64_of_mod hm_t131))
  have hm_t133 : EvalMod64 env M₀ t133 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + ((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))))) := by unfold t133; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t132) (eval64_of_mod hm_t132))))
  have hm_t134 : EvalMod64 env M₀ t134 (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) := by unfold t134; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t111) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t131) (eval64_of_mod hm_t115))))
  have hm_t135 : EvalMod64 env M₀ t135 ((paramInt L 0 .w64) + ((((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))) + (((((signedBits .w64 (paramInt L 24 .w64)) * (cid.y : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 72 .w64)) * (cid.z : ℤ))) + (((((((((128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ)) * (signedBits .w64 (paramInt L 48 .w64))) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16)) + ((signedBits .w64 (paramInt L 48 .w64)) * 16))))) := by unfold t135; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t134) (eval64_of_mod hm_t134))))
  exact ⟨hm_t19, hm_t34, hm_t37, hm_t40, hm_t46, hm_t47, hm_t66, hm_t79, hm_t77, hm_t78, hm_t81, hm_t83, hm_t82, hm_t85, hm_t87, hm_t86, hm_t89, hm_t91, hm_t90, hm_t93, hm_t95, hm_t94, hm_t97, hm_t99, hm_t98, hm_t101, hm_t103, hm_t102, hm_t105, hm_t111, hm_t112, hm_t113, hm_t114, hm_t115, hm_t116, hm_t117, hm_t118, hm_t119, hm_t120, hm_t121, hm_t122, hm_t123, hm_t124, hm_t125, hm_t126, hm_t127, hm_t128, hm_t129, hm_t130, hm_t131, hm_t132, hm_t133, hm_t134, hm_t135⟩

private structure W64KV1 (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (cid : Dim3) (t : Nat) (b : Fin sz.B) (env : Var → Option (Val 𝕜)) : Prop where
  hm_t149 : EvalMod64 env M₀ t149 (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))
  hm_t150 : EvalMod64 env M₀ t150 (((-64 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ)))
  hm_t140 : EvalMod64 env M₀ t140 ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))
  hm_t141 : EvalMod64 env M₀ t141 ((signedBits .w64 (paramInt L 56 .w64)) * 64)
  hm_t146 : EvalMod64 env M₀ t146 (((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)))
  hm_t147 : EvalMod64 env M₀ t147 ((paramInt L 8 .w64) + ((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)))))
  hm_t155 : EvalMod64 env M₀ t155 (((-48 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ)))
  hm_t152 : EvalMod64 env M₀ t152 ((signedBits .w64 (paramInt L 56 .w64)) * 16)
  hm_t153 : EvalMod64 env M₀ t153 ((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))
  hm_t154 : EvalMod64 env M₀ t154 ((paramInt L 8 .w64) + (((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))))
  hm_t158 : EvalMod64 env M₀ t158 (((-32 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ)))
  hm_t156 : EvalMod64 env M₀ t156 (((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))
  hm_t157 : EvalMod64 env M₀ t157 ((paramInt L 8 .w64) + ((((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + (((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))))
  hm_t161 : EvalMod64 env M₀ t161 (((-16 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ)))
  hm_t159 : EvalMod64 env M₀ t159 ((((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))
  hm_t160 : EvalMod64 env M₀ t160 ((paramInt L 8 .w64) + (((((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))))
  hm_t162 : EvalMod64 env M₀ t162 ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))
  hm_t163 : EvalMod64 env M₀ t163 ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))
  hm_t164 : EvalMod64 env M₀ t164 ((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))))
  hm_t165 : EvalMod64 env M₀ t165 ((paramInt L 16 .w64) + (((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))))))
  hm_t166 : EvalMod64 env M₀ t166 ((signedBits .w64 (paramInt L 64 .w64)) * 16)
  hm_t167 : EvalMod64 env M₀ t167 (((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16))
  hm_t168 : EvalMod64 env M₀ t168 ((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + (((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16))))
  hm_t169 : EvalMod64 env M₀ t169 ((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16))
  hm_t170 : EvalMod64 env M₀ t170 ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16))))
  hm_t171 : EvalMod64 env M₀ t171 (((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16))
  hm_t172 : EvalMod64 env M₀ t172 ((paramInt L 16 .w64) + ((((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16))))

set_option maxHeartbeats 8000000 in
private theorem eval_w64kv1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (ht : t < 128)
    (S : SpineFacts L M₀ sz cid t b env) :
    W64KV1 L M₀ sz cid t b env := by
  have ht_t3 : evalInt env M₀ t3 = some (((t / 32) * 16 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t3 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t4 : evalInt env M₀ t4 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t4 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t5 : evalInt env M₀ t5 = some (((t / 32) * 16 + (t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t5 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t17 : evalInt env M₀ t17 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t17 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t18 : evalInt env M₀ t18 = some (((t / 32) * 16 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t18 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t33 : evalInt env M₀ t33 = some (((t / 32) * 16 + (t % 32) / 4 + 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t33 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t36 : evalInt env M₀ t36 = some (((t / 32) * 16 + (t % 32) / 4 + 64 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t36 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t39 : evalInt env M₀ t39 = some (((t / 32) * 16 + (t % 32) / 4 + 72 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t39 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 72 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t42 : evalInt env M₀ t42 = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t44 : evalInt env M₀ t44 = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t44 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t61 : evalInt env M₀ t61 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t67 : evalInt env M₀ t67 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t72 : evalInt env M₀ t72 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hm_t149 : EvalMod64 env M₀ t149 (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ)) := by unfold t149; exact (evalMod64_mulLo (bas := .s) S.h64_nb_p184_su64 (eval64_const env M₀ 64))
  have hm_t150 : EvalMod64 env M₀ t150 (((-64 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) := by unfold t150; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ (-64)) (eval64_of_evalInt ht_t44))) (eval64_of_mod hm_t149))
  have hm_t140 : EvalMod64 env M₀ t140 ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) := by unfold t140; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt S.h_t137))) (eval64_of_evalInt ht_t42))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_32) (eval64_of_evalInt S.h_t41))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt ht_t44))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_80) (eval64_of_evalInt S.h_t139))))
  have hm_t141 : EvalMod64 env M₀ t141 ((signedBits .w64 (paramInt L 56 .w64)) * 64) := by unfold t141; exact (evalMod64_shl (bas := .b) 6 6 rfl (by decide) (eval64_stride he M₀ F.hload_56))
  have hm_t146 : EvalMod64 env M₀ t146 (((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) := by unfold t146; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t140) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_mod hm_t141) (eval64_of_evalInt S.h_t145))))
  have hm_t147 : EvalMod64 env M₀ t147 ((paramInt L 8 .w64) + ((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))))) := by unfold t147; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t146) (eval64_of_mod hm_t146))))
  have hm_t155 : EvalMod64 env M₀ t155 (((-48 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) := by unfold t155; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ (-48)) (eval64_of_evalInt ht_t44))) (eval64_of_mod hm_t149))
  have hm_t152 : EvalMod64 env M₀ t152 ((signedBits .w64 (paramInt L 56 .w64)) * 16) := by unfold t152; exact (evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_56))
  have hm_t153 : EvalMod64 env M₀ t153 ((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) := by unfold t153; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t146) (eval64_of_mod hm_t152))
  have hm_t154 : EvalMod64 env M₀ t154 ((paramInt L 8 .w64) + (((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)))) := by unfold t154; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t153) (eval64_of_mod hm_t153))))
  have hm_t158 : EvalMod64 env M₀ t158 (((-32 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) := by unfold t158; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ (-32)) (eval64_of_evalInt ht_t44))) (eval64_of_mod hm_t149))
  have hm_t156 : EvalMod64 env M₀ t156 (((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) := by unfold t156; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t153) (eval64_of_mod hm_t152))
  have hm_t157 : EvalMod64 env M₀ t157 ((paramInt L 8 .w64) + ((((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + (((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)))) := by unfold t157; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t156) (eval64_of_mod hm_t156))))
  have hm_t161 : EvalMod64 env M₀ t161 (((-16 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) := by unfold t161; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ (-16)) (eval64_of_evalInt ht_t44))) (eval64_of_mod hm_t149))
  have hm_t159 : EvalMod64 env M₀ t159 ((((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) := by unfold t159; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t156) (eval64_of_mod hm_t152))
  have hm_t160 : EvalMod64 env M₀ t160 ((paramInt L 8 .w64) + (((((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((((((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + (((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)))) := by unfold t160; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t159) (eval64_of_mod hm_t159))))
  have hm_t162 : EvalMod64 env M₀ t162 ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ)) := by unfold t162; exact (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_40) (eval64_of_evalInt S.h_t41))
  have hm_t163 : EvalMod64 env M₀ t163 ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)) := by unfold t163; exact (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_88) (eval64_of_evalInt S.h_t139))
  have hm_t164 : EvalMod64 env M₀ t164 ((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) := by unfold t164; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_shl (bas := .b) 6 6 rfl (by decide) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt S.h_t145))))) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt S.h_t137))) (eval64_of_evalInt ht_t42))) (eval64_of_mod hm_t162))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt ht_t44))))) (eval64_of_mod hm_t163))))
  have hm_t165 : EvalMod64 env M₀ t165 ((paramInt L 16 .w64) + (((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))))) := by unfold t165; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t164) (eval64_of_mod hm_t164))))
  have hm_t166 : EvalMod64 env M₀ t166 ((signedBits .w64 (paramInt L 64 .w64)) * 16) := by unfold t166; exact (evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_64))
  have hm_t167 : EvalMod64 env M₀ t167 (((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) := by unfold t167; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t164) (eval64_of_mod hm_t166))
  have hm_t168 : EvalMod64 env M₀ t168 ((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + (((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)))) := by unfold t168; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t167) (eval64_of_mod hm_t167))))
  have hm_t169 : EvalMod64 env M₀ t169 ((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) := by unfold t169; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t167) (eval64_of_mod hm_t166))
  have hm_t170 : EvalMod64 env M₀ t170 ((paramInt L 16 .w64) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)))) := by unfold t170; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t169) (eval64_of_mod hm_t169))))
  have hm_t171 : EvalMod64 env M₀ t171 (((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) := by unfold t171; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t169) (eval64_of_mod hm_t166))
  have hm_t172 : EvalMod64 env M₀ t172 ((paramInt L 16 .w64) + ((((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + (((((((signedBits .w64 (paramInt L 64 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 1)) * 64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 64 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)) + ((signedBits .w64 (paramInt L 64 .w64)) * 16)))) := by unfold t172; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t171) (eval64_of_mod hm_t171))))
  exact ⟨hm_t149, hm_t150, hm_t140, hm_t141, hm_t146, hm_t147, hm_t155, hm_t152, hm_t153, hm_t154, hm_t158, hm_t156, hm_t157, hm_t161, hm_t159, hm_t160, hm_t162, hm_t163, hm_t164, hm_t165, hm_t166, hm_t167, hm_t168, hm_t169, hm_t170, hm_t171, hm_t172⟩

private structure W64KV2 (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (cid : Dim3) (t : Nat) (b : Fin sz.B) (env : Var → Option (Val 𝕜)) : Prop where
  hm_t177 : EvalMod64 env M₀ t177 ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))
  hm_t178 : EvalMod64 env M₀ t178 (((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ)))
  hm_t141 : EvalMod64 env M₀ t141 ((signedBits .w64 (paramInt L 56 .w64)) * 64)
  hm_t140 : EvalMod64 env M₀ t140 ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))
  hm_t175 : EvalMod64 env M₀ t175 ((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))))
  hm_t176 : EvalMod64 env M₀ t176 ((paramInt L 8 .w64) + (((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))))))
  hm_t181 : EvalMod64 env M₀ t181 (((16 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ)))
  hm_t152 : EvalMod64 env M₀ t152 ((signedBits .w64 (paramInt L 56 .w64)) * 16)
  hm_t179 : EvalMod64 env M₀ t179 (((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))
  hm_t180 : EvalMod64 env M₀ t180 ((paramInt L 8 .w64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + (((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))))
  hm_t184 : EvalMod64 env M₀ t184 (((32 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ)))
  hm_t182 : EvalMod64 env M₀ t182 ((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))
  hm_t183 : EvalMod64 env M₀ t183 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))))
  hm_t187 : EvalMod64 env M₀ t187 (((48 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ)))
  hm_t185 : EvalMod64 env M₀ t185 (((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))
  hm_t186 : EvalMod64 env M₀ t186 ((paramInt L 8 .w64) + ((((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + (((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))))

set_option maxHeartbeats 8000000 in
private theorem eval_w64kv2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (ht : t < 128)
    (S : SpineFacts L M₀ sz cid t b env) (h64_nbm2_s64 : Eval64 env M₀ t191 (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) (h64_nbm2_u64 : Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) t174) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) (h64_nbm2_p184_u64 : Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) t148 (.const 4294967294))) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) (h64_nbm2_mulbN : Eval64 env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) t174 (.const 64)) ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) :
    W64KV2 L M₀ sz cid t b env := by
  have ht_t3 : evalInt env M₀ t3 = some (((t / 32) * 16 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t3 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t4 : evalInt env M₀ t4 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t4 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t5 : evalInt env M₀ t5 = some (((t / 32) * 16 + (t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t5 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t17 : evalInt env M₀ t17 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t17 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t18 : evalInt env M₀ t18 = some (((t / 32) * 16 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t18 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t33 : evalInt env M₀ t33 = some (((t / 32) * 16 + (t % 32) / 4 + 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t33 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t36 : evalInt env M₀ t36 = some (((t / 32) * 16 + (t % 32) / 4 + 64 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t36 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t39 : evalInt env M₀ t39 = some (((t / 32) * 16 + (t % 32) / 4 + 72 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t39 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 72 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t42 : evalInt env M₀ t42 = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t44 : evalInt env M₀ t44 = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t44 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t61 : evalInt env M₀ t61 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t67 : evalInt env M₀ t67 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t72 : evalInt env M₀ t72 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hm_t177 : EvalMod64 env M₀ t177 ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ)) := by unfold t177; exact (evalMod64_mulLo (bas := .s) h64_nbm2_p184_u64 (eval64_const env M₀ 64))
  have hm_t178 : EvalMod64 env M₀ t178 (((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) := by unfold t178; exact (evalMod64_add (bas := .s) (eval64_of_evalInt ht_t44) (eval64_of_mod hm_t177))
  have hm_t141 : EvalMod64 env M₀ t141 ((signedBits .w64 (paramInt L 56 .w64)) * 64) := by unfold t141; exact (evalMod64_shl (bas := .b) 6 6 rfl (by decide) (eval64_stride he M₀ F.hload_56))
  have hm_t140 : EvalMod64 env M₀ t140 ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) := by unfold t140; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt S.h_t137))) (eval64_of_evalInt ht_t42))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_32) (eval64_of_evalInt S.h_t41))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt ht_t44))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_80) (eval64_of_evalInt S.h_t139))))
  have hm_t175 : EvalMod64 env M₀ t175 ((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) := by unfold t175; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_mod hm_t141) h64_nbm2_u64)) (eval64_of_mod hm_t140))
  have hm_t176 : EvalMod64 env M₀ t176 ((paramInt L 8 .w64) + (((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))))) := by unfold t176; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t175) (eval64_of_mod hm_t175))))
  have hm_t181 : EvalMod64 env M₀ t181 (((16 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) := by unfold t181; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt ht_t44))) (eval64_of_mod hm_t177))
  have hm_t152 : EvalMod64 env M₀ t152 ((signedBits .w64 (paramInt L 56 .w64)) * 16) := by unfold t152; exact (evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_56))
  have hm_t179 : EvalMod64 env M₀ t179 (((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) := by unfold t179; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t175) (eval64_of_mod hm_t152))
  have hm_t180 : EvalMod64 env M₀ t180 ((paramInt L 8 .w64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + (((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)))) := by unfold t180; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t179) (eval64_of_mod hm_t179))))
  have hm_t184 : EvalMod64 env M₀ t184 (((32 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) := by unfold t184; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt ht_t44))) (eval64_of_mod hm_t177))
  have hm_t182 : EvalMod64 env M₀ t182 ((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) := by unfold t182; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t179) (eval64_of_mod hm_t152))
  have hm_t183 : EvalMod64 env M₀ t183 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)))) := by unfold t183; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t182) (eval64_of_mod hm_t182))))
  have hm_t187 : EvalMod64 env M₀ t187 (((48 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) := by unfold t187; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt ht_t44))) (eval64_of_mod hm_t177))
  have hm_t185 : EvalMod64 env M₀ t185 (((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) := by unfold t185; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t182) (eval64_of_mod hm_t152))
  have hm_t186 : EvalMod64 env M₀ t186 ((paramInt L 8 .w64) + ((((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + (((((((signedBits .w64 (paramInt L 56 .w64)) * 64) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)))) := by unfold t186; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t185) (eval64_of_mod hm_t185))))
  exact ⟨hm_t177, hm_t178, hm_t141, hm_t140, hm_t175, hm_t176, hm_t181, hm_t152, hm_t179, hm_t180, hm_t184, hm_t182, hm_t183, hm_t187, hm_t185, hm_t186⟩

private structure W64LoopV (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (cid : Dim3) (t : Nat) (b : Fin sz.B) (env : Var → Option (Val 𝕜)) (iter : Nat) : Prop where
  hm_t177 : EvalMod64 env M₀ t177 ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))
  hm_t196 : EvalMod64 env M₀ t196 (((-(64 * (iter : ℤ))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ)))
  hm_t163 : EvalMod64 env M₀ t163 ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))
  hm_t162 : EvalMod64 env M₀ t162 ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))
  hm_t188 : EvalMod64 env M₀ t188 (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ))
  hm_t189 : EvalMod64 env M₀ t189 (((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128))))
  hm_t197 : EvalMod64 env M₀ t197 ((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ))
  hm_t200 : EvalMod64 env M₀ t200 ((((16 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ)))
  hm_t198 : EvalMod64 env M₀ t198 (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))
  hm_t199 : EvalMod64 env M₀ t199 (((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ)))
  hm_t201 : EvalMod64 env M₀ t201 ((((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ))
  hm_t203 : EvalMod64 env M₀ t203 ((((32 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ)))
  hm_t202 : EvalMod64 env M₀ t202 (((((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ)))
  hm_t204 : EvalMod64 env M₀ t204 ((((((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ))
  hm_t206 : EvalMod64 env M₀ t206 ((((48 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ)))
  hm_t205 : EvalMod64 env M₀ t205 (((((((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ)))

set_option maxHeartbeats 8000000 in
private theorem eval_w64loopv {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (ht : t < 128)
    (S : SpineFacts L M₀ sz cid t b env) (h64_nbm2_s64 : Eval64 env M₀ t191 (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) (h64_nbm2_u64 : Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) t174) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) (h64_nbm2_p184_u64 : Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) t148 (.const 4294967294))) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) (h64_nbm2_mulbN : Eval64 env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) t174 (.const 64)) ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) (iter : Nat) (hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ)) (h64_iter_negbN : Eval64 env M₀ t195 (-(64 * (iter : ℤ)))) :
    W64LoopV L M₀ sz cid t b env iter := by
  have ht_t3 : evalInt env M₀ t3 = some (((t / 32) * 16 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t3 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t4 : evalInt env M₀ t4 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t4 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t5 : evalInt env M₀ t5 = some (((t / 32) * 16 + (t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t5 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t17 : evalInt env M₀ t17 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t17 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t18 : evalInt env M₀ t18 = some (((t / 32) * 16 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t18 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t33 : evalInt env M₀ t33 = some (((t / 32) * 16 + (t % 32) / 4 + 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t33 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t36 : evalInt env M₀ t36 = some (((t / 32) * 16 + (t % 32) / 4 + 64 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t36 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t39 : evalInt env M₀ t39 = some (((t / 32) * 16 + (t % 32) / 4 + 72 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t39 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 72 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t42 : evalInt env M₀ t42 = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t44 : evalInt env M₀ t44 = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t44 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t61 : evalInt env M₀ t61 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t67 : evalInt env M₀ t67 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t72 : evalInt env M₀ t72 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hm_t177 : EvalMod64 env M₀ t177 ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ)) := by unfold t177; exact (evalMod64_mulLo (bas := .s) h64_nbm2_p184_u64 (eval64_const env M₀ 64))
  have hm_t196 : EvalMod64 env M₀ t196 (((-(64 * (iter : ℤ))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) := by unfold t196; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) h64_iter_negbN (eval64_of_evalInt ht_t44))) (eval64_of_mod hm_t177))
  have hm_t163 : EvalMod64 env M₀ t163 ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)) := by unfold t163; exact (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_88) (eval64_of_evalInt S.h_t139))
  have hm_t162 : EvalMod64 env M₀ t162 ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ)) := by unfold t162; exact (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_40) (eval64_of_evalInt S.h_t41))
  have hm_t188 : EvalMod64 env M₀ t188 (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) := by unfold t188; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_evalInt ht_t44) h64_nbm2_mulbN)) (eval64_of_evalInt S.h_t137))))) (eval64_of_mod hm_t163))) (eval64_of_mod hm_t162))) (eval64_of_evalInt ht_t42))
  have hm_t189 : EvalMod64 env M₀ t189 (((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) := by unfold t189; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t188) (eval64_of_mod hm_t188))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_of_mod (evalMod64_sub (bas := .s) (eval64_const env M₀ 0) (eval64_of_mod (evalMod64_shl (bas := .b) 7 7 rfl (by decide) (eval64_stride he M₀ F.hload_64))))))))
  have hm_t197 : EvalMod64 env M₀ t197 ((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ)) := by unfold t197; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t189) (eval64_const env M₀ 128))
  have hm_t200 : EvalMod64 env M₀ t200 ((((16 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) := by unfold t200; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) h64_iter_negbN)) (eval64_of_evalInt ht_t44))) (eval64_of_mod hm_t177))
  have hm_t198 : EvalMod64 env M₀ t198 (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ)) := by unfold t198; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64))) (eval64_const_mod env M₀ 18446744073709551488 (-128) (by decide)))
  have hm_t199 : EvalMod64 env M₀ t199 (((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) := by unfold t199; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t197) (eval64_of_mod hm_t198))
  have hm_t201 : EvalMod64 env M₀ t201 ((((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ)) := by unfold t201; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t199) (eval64_const env M₀ 128))
  have hm_t203 : EvalMod64 env M₀ t203 ((((32 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) := by unfold t203; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) h64_iter_negbN)) (eval64_of_evalInt ht_t44))) (eval64_of_mod hm_t177))
  have hm_t202 : EvalMod64 env M₀ t202 (((((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) := by unfold t202; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t201) (eval64_of_mod hm_t198))
  have hm_t204 : EvalMod64 env M₀ t204 ((((((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ)) := by unfold t204; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t202) (eval64_const env M₀ 128))
  have hm_t206 : EvalMod64 env M₀ t206 ((((48 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) := by unfold t206; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) h64_iter_negbN)) (eval64_of_evalInt ht_t44))) (eval64_of_mod hm_t177))
  have hm_t205 : EvalMod64 env M₀ t205 (((((((((paramInt L 16 .w64) + ((((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)) + (((((signedBits .w64 (paramInt L 64 .w64)) * ((((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) + (0 : ℤ))) + ((signedBits .w64 (paramInt L 88 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 40 .w64)) * (cid.y : ℤ))) + (((t % 8) * 8 : ℕ) : ℤ)))) + ((iter : ℤ) * ((0 : ℤ) - ((signedBits .w64 (paramInt L 64 .w64)) * 128)))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) + (128 : ℤ)) + (((signedBits .w64 (paramInt L 64 .w64)) * 32) + (-128 : ℤ))) := by unfold t205; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t204) (eval64_of_mod hm_t198))
  exact ⟨hm_t177, hm_t196, hm_t163, hm_t162, hm_t188, hm_t189, hm_t197, hm_t200, hm_t198, hm_t199, hm_t201, hm_t203, hm_t202, hm_t204, hm_t206, hm_t205⟩

private structure W64LoopK (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (cid : Dim3) (t : Nat) (b : Fin sz.B) (env : Var → Option (Val 𝕜)) (iter : Nat) : Prop where
  hm_t212 : EvalMod64 env M₀ t212 ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))
  hm_t213 : EvalMod64 env M₀ t213 (((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ)) + ((t / 8 : ℕ) : ℤ))
  hm_t140 : EvalMod64 env M₀ t140 ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))
  hm_t210 : EvalMod64 env M₀ t210 ((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))))
  hm_t211 : EvalMod64 env M₀ t211 ((paramInt L 8 .w64) + (((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))))))
  hm_t216 : EvalMod64 env M₀ t216 (((16 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ))
  hm_t152 : EvalMod64 env M₀ t152 ((signedBits .w64 (paramInt L 56 .w64)) * 16)
  hm_t214 : EvalMod64 env M₀ t214 (((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))
  hm_t215 : EvalMod64 env M₀ t215 ((paramInt L 8 .w64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + (((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))))
  hm_t219 : EvalMod64 env M₀ t219 (((32 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ))
  hm_t217 : EvalMod64 env M₀ t217 ((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))
  hm_t218 : EvalMod64 env M₀ t218 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))))
  hm_t222 : EvalMod64 env M₀ t222 (((48 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ))
  hm_t220 : EvalMod64 env M₀ t220 (((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))
  hm_t221 : EvalMod64 env M₀ t221 ((paramInt L 8 .w64) + ((((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16))))

set_option maxHeartbeats 8000000 in
private theorem eval_w64loopk {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (ht : t < 128)
    (S : SpineFacts L M₀ sz cid t b env) (h64_nbm2_s64 : Eval64 env M₀ t191 (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) (h64_nbm2_u64 : Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) t174) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) (h64_nbm2_p184_u64 : Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) t148 (.const 4294967294))) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2)) (h64_nbm2_mulbN : Eval64 env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) t174 (.const 64)) ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * 64)) (iter : Nat) (hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ)) (h64_iter_negbN : Eval64 env M₀ t195 (-(64 * (iter : ℤ)))) (h64_iter_blkm1 : Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) t208) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) (h64_iter_blkm1_p184 : Eval64 env M₀ (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t148 (.const 4294967293)) t207)) (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) :
    W64LoopK L M₀ sz cid t b env iter := by
  have ht_t3 : evalInt env M₀ t3 = some (((t / 32) * 16 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t3 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t4 : evalInt env M₀ t4 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t4 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t5 : evalInt env M₀ t5 = some (((t / 32) * 16 + (t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t5 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t17 : evalInt env M₀ t17 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t17 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t18 : evalInt env M₀ t18 = some (((t / 32) * 16 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t18 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t33 : evalInt env M₀ t33 = some (((t / 32) * 16 + (t % 32) / 4 + 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t33 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t36 : evalInt env M₀ t36 = some (((t / 32) * 16 + (t % 32) / 4 + 64 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t36 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t39 : evalInt env M₀ t39 = some (((t / 32) * 16 + (t % 32) / 4 + 72 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t39 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 72 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t42 : evalInt env M₀ t42 = some (((t % 8) * 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t44 : evalInt env M₀ t44 = some ((t / 8 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t44 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t61 : evalInt env M₀ t61 = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t67 : evalInt env M₀ t67 = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht_t72 : evalInt env M₀ t72 = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
    evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hm_t212 : EvalMod64 env M₀ t212 ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ)) := by unfold t212; exact (evalMod64_mulLo (bas := .s) h64_iter_blkm1_p184 (eval64_const env M₀ 64))
  have hm_t213 : EvalMod64 env M₀ t213 (((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ)) + ((t / 8 : ℕ) : ℤ)) := by unfold t213; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t212) (eval64_of_evalInt ht_t44))
  have hm_t140 : EvalMod64 env M₀ t140 ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ))) := by unfold t140; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt S.h_t137))) (eval64_of_evalInt ht_t42))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_32) (eval64_of_evalInt S.h_t41))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt ht_t44))))) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_80) (eval64_of_evalInt S.h_t139))))
  have hm_t210 : EvalMod64 env M₀ t210 ((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) := by unfold t210; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_shl (bas := .b) 6 6 rfl (by decide) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) h64_iter_blkm1)))) (eval64_of_mod hm_t140))
  have hm_t211 : EvalMod64 env M₀ t211 ((paramInt L 8 .w64) + (((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))))) := by unfold t211; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t210) (eval64_of_mod hm_t210))))
  have hm_t216 : EvalMod64 env M₀ t216 (((16 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) := by unfold t216; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_mod hm_t212))) (eval64_of_evalInt ht_t44))
  have hm_t152 : EvalMod64 env M₀ t152 ((signedBits .w64 (paramInt L 56 .w64)) * 16) := by unfold t152; exact (evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_56))
  have hm_t214 : EvalMod64 env M₀ t214 (((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) := by unfold t214; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t210) (eval64_of_mod hm_t152))
  have hm_t215 : EvalMod64 env M₀ t215 ((paramInt L 8 .w64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + (((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)))) := by unfold t215; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t214) (eval64_of_mod hm_t214))))
  have hm_t219 : EvalMod64 env M₀ t219 (((32 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) := by unfold t219; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_mod hm_t212))) (eval64_of_evalInt ht_t44))
  have hm_t217 : EvalMod64 env M₀ t217 ((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) := by unfold t217; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t214) (eval64_of_mod hm_t152))
  have hm_t218 : EvalMod64 env M₀ t218 ((paramInt L 8 .w64) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)))) := by unfold t218; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t217) (eval64_of_mod hm_t217))))
  have hm_t222 : EvalMod64 env M₀ t222 (((48 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) := by unfold t222; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_mod hm_t212))) (eval64_of_evalInt ht_t44))
  have hm_t220 : EvalMod64 env M₀ t220 (((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) := by unfold t220; exact (evalMod64_add (bas := .s) (eval64_of_mod hm_t217) (eval64_of_mod hm_t152))
  have hm_t221 : EvalMod64 env M₀ t221 ((paramInt L 8 .w64) + ((((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + (((((((signedBits .w64 (paramInt L 56 .w64)) * (((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ))) * 64) + ((((((signedBits .w64 (paramInt L 56 .w64)) * (0 : ℤ)) + (((t % 8) * 8 : ℕ) : ℤ)) + ((signedBits .w64 (paramInt L 32 .w64)) * (cid.y : ℤ))) + ((signedBits .w64 (paramInt L 56 .w64)) * ((t / 8 : ℕ) : ℤ))) + ((signedBits .w64 (paramInt L 80 .w64)) * ((cid.z / sz.G : ℕ) : ℤ)))) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)) + ((signedBits .w64 (paramInt L 56 .w64)) * 16)))) := by unfold t221; exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hm_t220) (eval64_of_mod hm_t220))))
  exact ⟨hm_t212, hm_t213, hm_t140, hm_t210, hm_t211, hm_t216, hm_t152, hm_t214, hm_t215, hm_t219, hm_t217, hm_t218, hm_t222, hm_t220, hm_t221⟩

/-! ## 7. Bridge Lemmas for `WriteEventLands` & `ReadEventLands` -/

private theorem o_write_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (hmode : paramInt L 224 .w64 = 0 ∨ (False))
    {site : Nat} {gd ad wt : SymTerm} {i0 i1 i2 i3 : SymTerm} {wc : List (Var × SymTerm)} {dom : List SymTerm}
    {r_off d_off : Nat} (hd_div4 : d_off % 4 = 0 := by decide)
    (hstep : ∀ (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128),
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ gd →
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      128 * cid.x + r_off + t / 8 < sz.seqlen_q b ∧
      (t % 8) * 8 + d_off + 4 ≤ sz.D ∧
      (ViewElem.mk 0 [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.y : ℤ), ((128 * cid.x + r_off + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)] ∧
      evalInt (cutIterEnv cuts L cid t none 0) M₀ ad =
        some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) +
          ((128 * cid.x + r_off + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2) % 2 ^ 64)) :
    summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site, guard := gd, addr := ad, bytes := 8, span := 4,
        elem := ViewElem.mk 0 [i0, i1, i2, i3], loop := none, atomic := false,
        writerCta := wc, writerThread := wt, writerInst := [], writerDomain := dom } := by
  intro cid t hgrid
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  refine ⟨trivial, ?_⟩
  intro iter hiter hgd layout hlay
  subst hiter
  obtain ⟨hrow_lt, hcol_le, hidx, had⟩ := hstep cid t hcx hcy hcz ht hgd
  obtain ⟨view, hv0, f_layout, hfl, hinSh, heval_e⟩ := eval_o_view F hlay
  refine ⟨view, hv0, f_layout, hfl, _, hidx, _, had, show 0 < 4 by decide, rfl, Or.inl ?_⟩
  intro k hk
  have hk4 : k < 4 := hk
  have hb_lt : cid.y < sz.B := by rw [← F.hgy]; exact hcy
  have hh_lt : cid.z < sz.Hk * sz.G := by rw [← F.hgz]; exact hcz
  refine ⟨(hinSh _ _ _ _).mpr ⟨⟨Nat.cast_nonneg _, by exact_mod_cast hb_lt⟩,
    ⟨Nat.cast_nonneg _, by simpa only [Int.toNat_natCast] using Nat.cast_lt.mpr hrow_lt⟩,
    ⟨Nat.cast_nonneg _, by exact_mod_cast hh_lt⟩, ⟨by positivity, by omega⟩⟩, ?_⟩
  intro e he_idx
  simp only [bumpLast] at he_idx
  have hev := heval_e e _ _ _ _ he_idx
  simp only [Int.toNat_natCast] at hev
  have hbt_dvd : (8 : ℤ) ∣ (if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L 136 .w64)) := by
    split_ifs <;> [exact dvd_mul_of_dvd_right F.hs_o.1 _; exact dvd_mul_of_dvd_right F.hs_o.2.1 _]
  refine ⟨_, .float .bf16, .w16, hev, rfl, rfl, ?_, Or.inr ?_⟩
  · rcases hmode with h224 | hrest
    · simp only [h224, ↓reduceIte]; apply congrArg (· % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
    · nomatch hrest
  · exact o_addr_mod8 F.hp_align.2.2.2 hbt_dvd F.hs_o.2.1 F.hs_o.2.2 ⟨(t % 8) * 2 + d_off / 4, by omega⟩

private theorem lse_write_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    {site : Nat} {gd ad wt : SymTerm} {i0 i1 i2 : SymTerm} {wc : List (Var × SymTerm)} {dom : List SymTerm}
    {r_in : Nat → Nat}
    (hstep : ∀ (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128),
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ gd →
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      128 * cid.x + r_in t < sz.seqlen_q b ∧
      (ViewElem.mk 1 [i0, i1, i2]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.y : ℤ), (cid.z : ℤ), ((128 * cid.x + r_in t : ℕ) : ℤ)] ∧
      evalInt (cutIterEnv cuts L cid t none 0) M₀ ad =
        some ((paramInt L 160 .w64 +
          (if paramInt L 465 .w8 ≠ 0 then (((cid.z : ℤ) * paramInt L 180 .w32 + ((128 * cid.x + r_in t : ℕ) : ℤ)) * (sz.B : ℤ) + (cid.y : ℤ))
           else if paramInt L 464 .w8 ≠ 0 then ((cid.z : ℤ) * paramInt L 212 .w32 + ((128 * cid.x + r_in t : ℕ) : ℤ) + batchCuQ0 L M₀ cid.y)
           else (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((128 * cid.x + r_in t : ℕ) : ℤ))) * 4) % 2 ^ 64)) :
    summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site, guard := gd, addr := ad, bytes := 4, span := 1,
        elem := ViewElem.mk 1 [i0, i1, i2], loop := none, atomic := false,
        writerCta := wc, writerThread := wt, writerInst := [], writerDomain := dom } := by
  intro cid t hgrid
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  refine ⟨trivial, ?_⟩
  intro iter hiter hgd layout hlay
  subst hiter
  obtain ⟨hrow_lt, hidx, had⟩ := hstep cid t hcx hcy hcz ht hgd
  obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lse_out_view F hlay
  refine ⟨view, hv1, f_layout, hfl, _, hidx, _, had, Nat.zero_lt_one, rfl, Or.inl ?_⟩
  intro k hk
  have hk1 : k < 1 := hk
  obtain rfl : k = 0 := by omega
  simp only [bumpLast, Nat.cast_zero, add_zero]
  have hb_lt : cid.y < sz.B := by rw [← F.hgy]; exact hcy
  have hh_lt : cid.z < sz.Hk * sz.G := by rw [← F.hgz]; exact hcz
  refine ⟨(hinSh _ _ _).mpr ⟨⟨Nat.cast_nonneg _, by exact_mod_cast hb_lt⟩,
    ⟨Nat.cast_nonneg _, by exact_mod_cast hh_lt⟩,
    ⟨Nat.cast_nonneg _, by simpa only [Int.toNat_natCast] using Nat.cast_lt.mpr hrow_lt⟩⟩, ?_⟩
  intro e he_idx
  have hev := heval_e e _ _ _ he_idx
  simp only [Int.toNat_natCast] at hev
  exact ⟨_, .float .fp32, .w32, hev, rfl, rfl, by simp [Width.bytes], Or.inl (by decide)⟩

private theorem q_read_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (hmode : paramInt L 224 .w64 = 0 ∨ (False))
    {site : Nat} {gd ad : SymTerm} {i0 i1 i2 i3 : SymTerm} {cells : List ViewCellSummary}
    {r_off d_off : Nat} (hd_div8 : d_off % 8 = 0 := by decide)
    (hstep : ∀ (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128),
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ gd →
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      128 * cid.x + r_off + t / 8 < sz.seqlen_q b ∧
      (t % 8) * 8 + d_off + 8 ≤ sz.D ∧
      (ViewElem.mk 0 [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.y : ℤ), ((128 * cid.x + r_off + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)] ∧
      evalInt (cutIterEnv cuts L cid t none 0) M₀ ad =
        some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) +
          ((128 * cid.x + r_off + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) +
          (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2) % 2 ^ 64)) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site, guard := gd, addr := ad, bytes := 16, loop := none,
        lift := .elems (ViewElem.mk 0 [i0, i1, i2, i3]) 8, cells := cells } := by
  intro cid t hgrid
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  refine ⟨trivial, ?_⟩
  intro iter hiter hgd layout hlay
  subst hiter
  obtain ⟨hrow_lt, hcol_le, hidx, had⟩ := hstep cid t hcx hcy hcz ht hgd
  obtain ⟨view, hv0, f_layout, hfl, hinSh, hval_e, heval_e⟩ := eval_q_view (s_st := s) (i_in := i) F hlay
  refine ⟨view, hv0, f_layout, hfl, _, hidx, _, had, show 0 < 8 by decide, ?_⟩
  intro j hj
  have hb_lt : cid.y < sz.B := by rw [← F.hgy]; exact hcy
  have hh_lt : cid.z < sz.Hk * sz.G := by rw [← F.hgz]; exact hcz
  refine ⟨Or.inr ((hinSh _ _ _ _).mpr ⟨⟨Nat.cast_nonneg _, by exact_mod_cast hb_lt⟩,
    ⟨Nat.cast_nonneg _, by simpa only [Int.toNat_natCast] using Nat.cast_lt.mpr hrow_lt⟩,
    ⟨Nat.cast_nonneg _, by exact_mod_cast hh_lt⟩, ⟨by positivity, by omega⟩⟩), ?_⟩
  intro e he_idx
  simp only [bumpLast] at he_idx
  have hev := heval_e e _ _ _ _ he_idx
  simp only [Int.toNat_natCast] at hev
  have hbt_dvd : (8 : ℤ) ∣ (if paramInt L 224 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) else batchCuQ0 L M₀ cid.y * signedBits .w64 (paramInt L 48 .w64)) := by
    split_ifs <;> [exact dvd_mul_of_dvd_right F.hs_q.1 _; exact dvd_mul_of_dvd_right F.hs_q.2.1 _]
  refine ⟨_, .float .bf16, .w16, hev, rfl, rfl, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, hval_e e⟩⟩
  · rcases hmode with h224 | hrest
    · simp only [h224, ↓reduceIte]; apply congrArg (· % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
    · nomatch hrest
  · exact qkv_addr_mod16 F.hp_align.1 hbt_dvd F.hs_q.2.1 F.hs_q.2.2 ⟨(t % 8) + d_off / 8, by omega⟩

private theorem kv_read_lands_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) (vw : Nat) (hvw : vw = 1 ∨ vw = 2)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {cid : Dim3} {t row_val d_off : Nat} {env : Var → Option (Val 𝕜)}
    {ad i0 i1 i2 i3 : SymTerm}
    (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (hd_div8 : d_off % 8 = 0)
    (hmode : (paramInt L 232 .w64 = 0 ∧ paramInt L 240 .w64 = 0) ∨ (False))
    (hrow_lt : row_val < sz.seqlen_k ⟨cid.y, by rw [← F.hgy]; exact hcy⟩)
    (hcol_le : (t % 8) * 8 + d_off + 8 ≤ sz.D)
    (hidx : (ViewElem.mk vw [i0, i1, i2, i3]).indicesAt env M₀ =
      some [(cid.y : ℤ), (row_val : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)])
    (had : evalInt env M₀ ad =
      some ((paramInt L (if vw = 1 then 8 else 16) .w64 +
        ((((cid.y : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 32 else 40) .w64))) +
         (row_val : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 56 else 64) .w64) +
         ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 80 else 88) .w64) +
         (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2) % 2 ^ 64)) :
    ∃ view, layout.inputs[vw]? = some view ∧ ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, (ViewElem.mk vw [i0, i1, i2, i3]).indicesAt env M₀ = some idx ∧
      ∃ start, evalInt env M₀ ad = some start ∧ (0 : Nat) < 8 ∧
        ∀ (j : Nat), j < 8 → ((view.hasBuffer binding params L ∧
            ∃ p w_t, view.BufferCell params binding L p w_t ∧ 8 * w_t.bytes = 16 ∧
              start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 8 * w_t.bytes = 16 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
            (8 = 1 ∨ (p - j * w_t.bytes) % 16 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  obtain ⟨view, hvw_o, f_layout, hfl, hinSh, hval_e, heval_e⟩ := eval_kv_in_view (s_st := s) (i_in := i) F vw hvw hlay
  refine ⟨view, hvw_o, f_layout, hfl, _, hidx, _, had, show 0 < 8 by decide, ?_⟩
  intro j hj
  have hb_lt : cid.y < sz.B := by rw [← F.hgy]; exact hcy
  have hg_lt : cid.z / sz.G < sz.Hk := by
    have hcz' : cid.z < sz.Hk * sz.G := by rw [← F.hgz]; exact hcz
    have hG_pos : 0 < sz.G := by nlinarith
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  refine ⟨Or.inr ((hinSh _ _ _ _).mpr ⟨⟨Nat.cast_nonneg _, by exact_mod_cast hb_lt⟩,
    ⟨Nat.cast_nonneg _, by simpa only [Int.toNat_natCast] using Nat.cast_lt.mpr hrow_lt⟩,
    ⟨Nat.cast_nonneg _, by exact_mod_cast hg_lt⟩, ⟨by positivity, by omega⟩⟩), ?_⟩
  intro e he_idx
  simp only [bumpLast] at he_idx
  have hev := heval_e e _ _ _ _ he_idx
  simp only [Int.toNat_natCast] at hev
  have hp_al : paramInt L (if vw = 1 then 8 else 16) .w64 % 16 = 0 := by
    rcases hvw with rfl | rfl <;> [exact F.hp_align.2.1; exact F.hp_align.2.2.1]
  have hs_b : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 1 then 32 else 40) .w64) := by
    rcases hvw with rfl | rfl <;> [exact F.hs_k.1; exact F.hs_v.1]
  have hs_r : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 1 then 56 else 64) .w64) := by
    rcases hvw with rfl | rfl <;> [exact F.hs_k.2.1; exact F.hs_v.2.1]
  have hs_h : (8 : ℤ) ∣ signedBits .w64 (paramInt L (if vw = 1 then 80 else 88) .w64) := by
    rcases hvw with rfl | rfl <;> [exact F.hs_k.2.2; exact F.hs_v.2.2]
  have hbt_dvd : (8 : ℤ) ∣ ((if paramInt L 232 .w64 = 0 then (cid.y : ℤ) * signedBits .w64 (paramInt L (if vw = 1 then 32 else 40) .w64)
      else batchCuK0 L M₀ cid.y * signedBits .w64 (paramInt L (if vw = 1 then 56 else 64) .w64)) +
      batchLp L M₀ cid.y * signedBits .w64 (paramInt L (if vw = 1 then 56 else 64) .w64)) := by
    refine dvd_add ?_ (dvd_mul_of_dvd_right hs_r _)
    by_cases h232 : paramInt L 232 .w64 = 0 <;> simp only [h232, ↓reduceIte] <;>
      [exact dvd_mul_of_dvd_right hs_b _; exact dvd_mul_of_dvd_right hs_r _]
  refine ⟨_, .float .bf16, .w16, hev, rfl, rfl, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, hval_e e⟩⟩
  · rcases hmode with ⟨h232, h240⟩ | hrest
    · have hlp0 : batchLp L M₀ cid.y = 0 := by simp [batchLp, h240]
      simp only [h232, ↓reduceIte, hlp0, zero_mul, add_zero]
      apply congrArg (· % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
    · nomatch hrest
  · exact qkv_addr_mod16 hp_al hbt_dvd hs_r hs_h ⟨((t % 8 + d_off / 8 : ℕ) : ℤ), by omega⟩

private theorem k_read_lands_noloop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (hmode : (paramInt L 232 .w64 = 0 ∧ paramInt L 240 .w64 = 0) ∨ (False))
    {site : Nat} {gd ad : SymTerm} {i0 i1 i2 i3 : SymTerm} {cells : List ViewCellSummary}
    {row_fn : Fin sz.B → Nat → Nat} {d_off : Nat} (hd_div8 : d_off % 8 = 0 := by decide)
    (hstep : ∀ (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128),
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ gd →
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      row_fn b t < sz.seqlen_k b ∧ (t % 8) * 8 + d_off + 8 ≤ sz.D ∧
      (ViewElem.mk 1 [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.y : ℤ), (row_fn b t : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)] ∧
      evalInt (cutIterEnv cuts L cid t none 0) M₀ ad =
        some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) +
          (row_fn b t : ℤ) * signedBits .w64 (paramInt L 56 .w64) +
          ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2) % 2 ^ 64)) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site, guard := gd, addr := ad, bytes := 16, loop := none,
        lift := .elems (ViewElem.mk 1 [i0, i1, i2, i3]) 8, cells := cells } := by
  intro cid t hgrid; rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩; subst hiter
  obtain ⟨hr, hc, hi, ha⟩ := hstep cid t hcx hcy hcz ht hgd
  exact kv_read_lands_core F 1 (Or.inl rfl) hlay hcy hcz hd_div8 hmode hr hc hi ha

private theorem v_read_lands_noloop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (hmode : (paramInt L 232 .w64 = 0 ∧ paramInt L 240 .w64 = 0) ∨ (False))
    {site : Nat} {gd ad : SymTerm} {i0 i1 i2 i3 : SymTerm} {cells : List ViewCellSummary}
    {row_fn : Fin sz.B → Nat → Nat} {d_off : Nat} (hd_div8 : d_off % 8 = 0 := by decide)
    (hstep : ∀ (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128),
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ gd →
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      row_fn b t < sz.seqlen_k b ∧ (t % 8) * 8 + d_off + 8 ≤ sz.D ∧
      (ViewElem.mk 2 [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
        some [(cid.y : ℤ), (row_fn b t : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)] ∧
      evalInt (cutIterEnv cuts L cid t none 0) M₀ ad =
        some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) +
          (row_fn b t : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
          ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2) % 2 ^ 64)) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site, guard := gd, addr := ad, bytes := 16, loop := none,
        lift := .elems (ViewElem.mk 2 [i0, i1, i2, i3]) 8, cells := cells } := by
  intro cid t hgrid; rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩; subst hiter
  obtain ⟨hr, hc, hi, ha⟩ := hstep cid t hcx hcy hcz ht hgd
  exact kv_read_lands_core F 2 (Or.inr rfl) hlay hcy hcz hd_div8 hmode hr hc hi ha

private theorem k_read_lands_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (hmode : (paramInt L 232 .w64 = 0 ∧ paramInt L 240 .w64 = 0) ∨ (False))
    {site : Nat} {gd ad : SymTerm} {i0 i1 i2 i3 : SymTerm} {cells : List ViewCellSummary}
    {row_fn : Fin sz.B → Nat → Nat → Nat} {d_off : Nat} (hd_div8 : d_off % 8 = 0 := by decide)
    (htc : ∀ cid t, InGrid L summary.ntid cid t → LoopSummary.TripsCounted (some kvReadLoop) (cutThreadEnv cuts L cid t) M₀)
    (hstep : ∀ (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128),
      evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr → (iter : ℤ) < n_tr →
      HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ gd →
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      row_fn b t iter < sz.seqlen_k b ∧ (t % 8) * 8 + d_off + 8 ≤ sz.D ∧
      (ViewElem.mk 1 [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
        some [(cid.y : ℤ), (row_fn b t iter : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)] ∧
      evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ ad =
        some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) +
          (row_fn b t iter : ℤ) * signedBits .w64 (paramInt L 56 .w64) +
          ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2) % 2 ^ 64)) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site, guard := gd, addr := ad, bytes := 16, loop := some kvReadLoop,
        lift := .elems (ViewElem.mk 1 [i0, i1, i2, i3]) 8, cells := cells } := by
  intro cid t hgrid
  refine ⟨htc cid t hgrid, fun iter ⟨n_tr, htr_ev, hiter_n⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  obtain ⟨hr, hc, hi, ha⟩ := hstep cid t iter n_tr hcx hcy hcz ht htr_ev hiter_n hgd
  exact kv_read_lands_core F 1 (Or.inl rfl) hlay hcy hcz hd_div8 hmode hr hc hi ha

private theorem v_read_lands_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (hmode : (paramInt L 232 .w64 = 0 ∧ paramInt L 240 .w64 = 0) ∨ (False))
    {site : Nat} {gd ad : SymTerm} {i0 i1 i2 i3 : SymTerm} {cells : List ViewCellSummary}
    {row_fn : Fin sz.B → Nat → Nat → Nat} {d_off : Nat} (hd_div8 : d_off % 8 = 0 := by decide)
    (htc : ∀ cid t, InGrid L summary.ntid cid t → LoopSummary.TripsCounted (some kvReadLoop) (cutThreadEnv cuts L cid t) M₀)
    (hstep : ∀ (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128),
      evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr → (iter : ℤ) < n_tr →
      HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ gd →
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      row_fn b t iter < sz.seqlen_k b ∧ (t % 8) * 8 + d_off + 8 ≤ sz.D ∧
      (ViewElem.mk 2 [i0, i1, i2, i3]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
        some [(cid.y : ℤ), (row_fn b t iter : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)] ∧
      evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ ad =
        some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) +
          (row_fn b t iter : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
          ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2) % 2 ^ 64)) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site, guard := gd, addr := ad, bytes := 16, loop := some kvReadLoop,
        lift := .elems (ViewElem.mk 2 [i0, i1, i2, i3]) 8, cells := cells } := by
  intro cid t hgrid
  refine ⟨htc cid t hgrid, fun iter ⟨n_tr, htr_ev, hiter_n⟩ hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  obtain ⟨hr, hc, hi, ha⟩ := hstep cid t iter n_tr hcx hcy hcz ht htr_ev hiter_n hgd
  exact kv_read_lands_core F 2 (Or.inr rfl) hlay hcy hcz hd_div8 hmode hr hc hi ha

/-! ## 8. Parallel Per-Site Step Lemmas & Unconditional `read_events_land` -/

private theorem w_step_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hSafe : Safe3162 L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t5) (t6))))) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + ((t / 32) * 16 + (t % 32) / 4) < sz.seqlen_q b ∧
    (ViewElem.mk 1 [t13, SymTerm.app3 (Fn3.selp) (t14) (t15) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t19) (t20))), SymTerm.app3 (Fn3.selp) (t14) (t19) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t19) (t20))]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (cid.z : ℤ), ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t5) (t11)))) (SymTerm.const 2))) =
      some ((paramInt L 160 .w64 +
        (if paramInt L 465 .w8 ≠ 0 then (((cid.z : ℤ) * paramInt L 180 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ)) * (sz.B : ℤ) + (cid.y : ℤ))
         else if paramInt L 464 .w8 ≠ 0 then ((cid.z : ℤ) * paramInt L 212 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ) + batchCuQ0 L M₀ cid.y)
         else (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ))) * 4) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left (holdsIn_and_left hgd))
  have W := eval_w64oq F b he ht S
  have hgp := holdsIn_of_evalInt_ite (evalInt_and_ite (show evalInt env M₀ t2 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (t % 4 = 0)) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_tidOnly_of_all (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (SymTerm.var Var.tid) (SymTerm.const 3)) (SymTerm.const 0))) (fun u => (if u % 4 = 0 then (1 : ℤ) else 0)) rfl (by rfl) he.htid ht))) (evalInt_pnot_ite (evalInt_setp_ge32 (evalInt_tidOnly_of_all t5 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.h_t6 (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega)))) hgd
  have hrow_lt : 128 * cid.x + ((t / 32) * 16 + (t % 32) / 4) < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hidx := eval_lse_emn_indices F b bf he hcz ht S (evalInt_of_evalMod64_eq W.hm_t19 (by omega : (((128 * (cid.x : ℤ)) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ)) (by omega) (by omega)) (evalInt_of_evalMod64_eq W.hm_t19 (by omega : (((128 * (cid.x : ℤ)) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ)) (by omega) (by omega)) (by omega : ((t / 32) * 16 + (t % 32) / 4) < 128)
  have had := eval_lse_addr_emn F hSafe b rfl bf he hcx hcy hcz (r_term := t5) (r_val := ((t / 32) * 16 + (t % 32) / 4)) (evalInt_tidOnly_of_all t5 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) hrow_lt
  exact ⟨hrow_lt, hidx, had⟩

private theorem w_step_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hSafe : Safe3162 L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t33) (t6))))) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) < sz.seqlen_q b ∧
    (ViewElem.mk 1 [t13, SymTerm.app3 (Fn3.selp) (t14) (t15) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t34) (t20))), SymTerm.app3 (Fn3.selp) (t14) (t34) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t34) (t20))]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (cid.z : ℤ), ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t33) (t11)))) (SymTerm.const 2))) =
      some ((paramInt L 160 .w64 +
        (if paramInt L 465 .w8 ≠ 0 then (((cid.z : ℤ) * paramInt L 180 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ)) * (sz.B : ℤ) + (cid.y : ℤ))
         else if paramInt L 464 .w8 ≠ 0 then ((cid.z : ℤ) * paramInt L 212 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ) + batchCuQ0 L M₀ cid.y)
         else (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ))) * 4) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left (holdsIn_and_left hgd))
  have W := eval_w64oq F b he ht S
  have hgp := holdsIn_of_evalInt_ite (evalInt_and_ite (show evalInt env M₀ t2 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (t % 4 = 0)) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_tidOnly_of_all (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (SymTerm.var Var.tid) (SymTerm.const 3)) (SymTerm.const 0))) (fun u => (if u % 4 = 0 then (1 : ℤ) else 0)) rfl (by rfl) he.htid ht))) (evalInt_pnot_ite (evalInt_setp_ge32 (evalInt_tidOnly_of_all t33 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.h_t6 (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega)))) hgd
  have hrow_lt : 128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hidx := eval_lse_emn_indices F b bf he hcz ht S (evalInt_of_evalMod64_eq W.hm_t34 (by omega : ((((8 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ)) (by omega) (by omega)) (evalInt_of_evalMod64_eq W.hm_t34 (by omega : ((((8 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ)) (by omega) (by omega)) (by omega : ((t / 32) * 16 + (t % 32) / 4 + 8) < 128)
  have had := eval_lse_addr_emn F hSafe b rfl bf he hcx hcy hcz (r_term := t33) (r_val := ((t / 32) * 16 + (t % 32) / 4 + 8)) (evalInt_tidOnly_of_all t33 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) hrow_lt
  exact ⟨hrow_lt, hidx, had⟩

private theorem w_step_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hSafe : Safe3162 L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t36) (t6))))) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 64) < sz.seqlen_q b ∧
    (ViewElem.mk 1 [t13, SymTerm.app3 (Fn3.selp) (t14) (t15) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t37) (t20))), SymTerm.app3 (Fn3.selp) (t14) (t37) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t37) (t20))]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (cid.z : ℤ), ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 64) : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t36) (t11)))) (SymTerm.const 2))) =
      some ((paramInt L 160 .w64 +
        (if paramInt L 465 .w8 ≠ 0 then (((cid.z : ℤ) * paramInt L 180 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 64) : ℕ) : ℤ)) * (sz.B : ℤ) + (cid.y : ℤ))
         else if paramInt L 464 .w8 ≠ 0 then ((cid.z : ℤ) * paramInt L 212 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 64) : ℕ) : ℤ) + batchCuQ0 L M₀ cid.y)
         else (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 64) : ℕ) : ℤ))) * 4) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left (holdsIn_and_left hgd))
  have W := eval_w64oq F b he ht S
  have hgp := holdsIn_of_evalInt_ite (evalInt_and_ite (show evalInt env M₀ t2 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (t % 4 = 0)) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_tidOnly_of_all (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (SymTerm.var Var.tid) (SymTerm.const 3)) (SymTerm.const 0))) (fun u => (if u % 4 = 0 then (1 : ℤ) else 0)) rfl (by rfl) he.htid ht))) (evalInt_pnot_ite (evalInt_setp_ge32 (evalInt_tidOnly_of_all t36 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.h_t6 (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega)))) hgd
  have hrow_lt : 128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 64) < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hidx := eval_lse_emn_indices F b bf he hcz ht S (evalInt_of_evalMod64_eq W.hm_t37 (by omega : ((((64 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 64) : ℕ) : ℤ)) (by omega) (by omega)) (evalInt_of_evalMod64_eq W.hm_t37 (by omega : ((((64 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 64) : ℕ) : ℤ)) (by omega) (by omega)) (by omega : ((t / 32) * 16 + (t % 32) / 4 + 64) < 128)
  have had := eval_lse_addr_emn F hSafe b rfl bf he hcx hcy hcz (r_term := t36) (r_val := ((t / 32) * 16 + (t % 32) / 4 + 64)) (evalInt_tidOnly_of_all t36 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) hrow_lt
  exact ⟨hrow_lt, hidx, had⟩

private theorem w_step_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hSafe : Safe3162 L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t39) (t6))))) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 72) < sz.seqlen_q b ∧
    (ViewElem.mk 1 [t13, SymTerm.app3 (Fn3.selp) (t14) (t15) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t40) (t20))), SymTerm.app3 (Fn3.selp) (t14) (t40) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t40) (t20))]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (cid.z : ℤ), ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 72) : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t39) (t11)))) (SymTerm.const 2))) =
      some ((paramInt L 160 .w64 +
        (if paramInt L 465 .w8 ≠ 0 then (((cid.z : ℤ) * paramInt L 180 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 72) : ℕ) : ℤ)) * (sz.B : ℤ) + (cid.y : ℤ))
         else if paramInt L 464 .w8 ≠ 0 then ((cid.z : ℤ) * paramInt L 212 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 72) : ℕ) : ℤ) + batchCuQ0 L M₀ cid.y)
         else (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 72) : ℕ) : ℤ))) * 4) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left (holdsIn_and_left hgd))
  have W := eval_w64oq F b he ht S
  have hgp := holdsIn_of_evalInt_ite (evalInt_and_ite (show evalInt env M₀ t2 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (t % 4 = 0)) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_tidOnly_of_all (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (SymTerm.var Var.tid) (SymTerm.const 3)) (SymTerm.const 0))) (fun u => (if u % 4 = 0 then (1 : ℤ) else 0)) rfl (by rfl) he.htid ht))) (evalInt_pnot_ite (evalInt_setp_ge32 (evalInt_tidOnly_of_all t39 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 72 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.h_t6 (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega)))) hgd
  have hrow_lt : 128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 72) < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hidx := eval_lse_emn_indices F b bf he hcz ht S (evalInt_of_evalMod64_eq W.hm_t40 (by omega : ((((72 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 72) : ℕ) : ℤ)) (by omega) (by omega)) (evalInt_of_evalMod64_eq W.hm_t40 (by omega : ((((72 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 72) : ℕ) : ℤ)) (by omega) (by omega)) (by omega : ((t / 32) * 16 + (t % 32) / 4 + 72) < 128)
  have had := eval_lse_addr_emn F hSafe b rfl bf he hcx hcy hcz (r_term := t39) (r_val := ((t / 32) * 16 + (t % 32) / 4 + 72)) (evalInt_tidOnly_of_all t39 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 72 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) hrow_lt
  exact ⟨hrow_lt, hidx, had⟩

private theorem w_step_4 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 0 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t47) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 0 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (S.h_t45.trans (congrArg some (by omega : 128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ) = ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ)))) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t47) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t47.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_5 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 0 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t47) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 0 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (S.h_t45.trans (congrArg some (by omega : 128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ) = ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ)))) he.hcz ((evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t47) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t47) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_6 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 0 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t66) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 0 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (S.h_t45.trans (congrArg some (by omega : 128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ) = ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ)))) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t66) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t66.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_7 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 0 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t66) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 0 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (S.h_t45.trans (congrArg some (by omega : 128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ) = ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ)))) he.hcz ((evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t66) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t66) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_8 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 16 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t78) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 16 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t79 (by omega : ((16 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t78) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t78.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_9 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 16 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t78) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 16 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t79 (by omega : ((16 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t78) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t78) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_10 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 16 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t81) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 16 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t79 (by omega : ((16 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t81) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t81.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_11 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 16 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t81) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 16 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t79 (by omega : ((16 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t81) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t81) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_12 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 32 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t82) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 32 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t83 (by omega : ((32 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t82) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t82.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_13 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 32 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t82) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 32 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t83 (by omega : ((32 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t82) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t82) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_14 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 32 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t85) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 32 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t83 (by omega : ((32 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t85) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t85.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_15 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 32 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t85) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 32 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t83 (by omega : ((32 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t85) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t85) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_16 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 48 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t86) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 48 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t87 (by omega : ((48 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t86) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t86.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_17 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 48 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t86) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 48 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t87 (by omega : ((48 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t86) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t86) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_18 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 48 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t89) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 48 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t87 (by omega : ((48 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t89) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t89.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_19 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 48 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t89) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 48 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t87 (by omega : ((48 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t89) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t89) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_20 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 64 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t90) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 64 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t91 (by omega : ((64 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t90) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t90.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_21 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 64 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t90) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 64 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t91 (by omega : ((64 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t90) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t90) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_22 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 64 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t93) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 64 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t91 (by omega : ((64 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t93) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t93.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_23 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 64 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t93) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 64 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t91 (by omega : ((64 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t93) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t93) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_24 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 80 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t94) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 80 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t95 (by omega : ((80 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t94) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t94.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_25 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 80 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t94) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 80 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t95 (by omega : ((80 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t94) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t94) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_26 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 80 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t97) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 80 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t95 (by omega : ((80 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t97) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t97.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_27 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 80 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t97) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 80 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t95 (by omega : ((80 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t97) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t97) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_28 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 96 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t98) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 96 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t99 (by omega : ((96 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t98) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t98.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_29 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 96 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t98) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 96 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t99 (by omega : ((96 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t98) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t98) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_30 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 96 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t101) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 96 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t99 (by omega : ((96 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t101) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t101.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_31 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 96 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t101) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 96 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t99 (by omega : ((96 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t101) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t101) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 112 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t102) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 112 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t103 (by omega : ((112 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t102) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t102.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_33 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 112 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 4 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 4 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t102) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 112 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 4 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t103 (by omega : ((112 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t61 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 4 : ℕ) : ℤ) = (((t % 8) * 8 + 4 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t102) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 4 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t102) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_34 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 112 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t105) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 112 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t103 (by omega : ((112 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t105) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t105.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem w_step_35 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 112 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 68 + 4 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t72]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 68 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t105) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have W := eval_w64oq F b he ht S
  have hrow_lt : 128 * cid.x + 112 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 68 + 4 ≤ sz.D := by have := F.h_d.2.2; omega
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t103 (by omega : ((112 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t72 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 68 : ℕ) : ℤ) = (((t % 8) * 8 + 68 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t105) (SymTerm.const 8)) = some ((paramInt L 112 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (((t % 8) * 8 + 68 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .b) (eval64_of_mod W.hm_t105) (eval64_const env M₀ 8)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 0 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t114) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 0 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (S.h_t45.trans (congrArg some (by omega : 128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ) = ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ)))) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t114) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t114.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 0 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t45, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t114) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 0 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (S.h_t45.trans (congrArg some (by omega : 128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ) = ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ)))) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t114) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 0 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t114) (eval64_const env M₀ 128)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_4 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 16 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t118) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 16 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t79 (by omega : ((16 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t118) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t118.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_5 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 16 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t79, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t118) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 16 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t79 (by omega : ((16 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t118) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 16 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t118) (eval64_const env M₀ 128)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_6 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 32 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t121) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 32 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t83 (by omega : ((32 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t121) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t121.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_7 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 32 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t83, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t121) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 32 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t83 (by omega : ((32 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t121) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 32 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t121) (eval64_const env M₀ 128)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_8 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 48 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t124) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 48 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t87 (by omega : ((48 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t124) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t124.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_9 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 48 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t87, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t124) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 48 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t87 (by omega : ((48 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t124) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 48 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t124) (eval64_const env M₀ 128)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_10 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 64 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t127) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 64 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t91 (by omega : ((64 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t127) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t127.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_11 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 64 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t91, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t127) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 64 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t91 (by omega : ((64 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t127) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 64 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t127) (eval64_const env M₀ 128)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_12 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 80 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t130) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 80 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t95 (by omega : ((80 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t130) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t130.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_13 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 80 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t95, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t130) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 80 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t95 (by omega : ((80 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t130) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 80 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t130) (eval64_const env M₀ 128)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_14 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 96 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t133) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 96 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t99 (by omega : ((96 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t133) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t133.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_15 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 96 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t99, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t133) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 96 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t99 (by omega : ((96 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t133) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 96 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t133) (eval64_const env M₀ 128)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_16 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 112 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t135) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 112 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t103 (by omega : ((112 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t135) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t135.trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_17 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    128 * cid.x + 112 + t / 8 < sz.seqlen_q b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 0 [SymTerm.var (Var.sreg (SReg.ctaidY)), t103, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t135) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hrow_lt : 128 * cid.x + 112 + t / 8 < sz.seqlen_q b := by have := S.hq_lt; have := F.h_even_mn.2.2.2.2.2; have := bf.hq_eq F.h_even_mn.1; omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64oq F b he ht S
  have hidx := indicesAt_4_eq (v := 0) he.hcy (evalInt_of_evalMod64_eq W.hm_t103 (by omega : ((112 : ℤ) + (128 * (cid.x : ℤ) + ((t / 8 : ℕ) : ℤ))) = ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ)) (by omega) (by omega)) he.hcz ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t135) (SymTerm.const 128)) = some ((paramInt L 0 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64)) + ((128 * cid.x + 112 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t135) (eval64_const env M₀ 128)).trans (by congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_18 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t150, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t147) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t150 (by omega : (((-64 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t150) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t147) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t147.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_19 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t150, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t147) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t150 (by omega : (((-64 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t150) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t147) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t147) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_20 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t155, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t154) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t155 (by omega : (((-48 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t155) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t154) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t154.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_21 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t155, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t154) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t155 (by omega : (((-48 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t155) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t154) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t154) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_22 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t158, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t157) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t158 (by omega : (((-32 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t158) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t157) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t157.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_23 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t158, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t157) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t158 (by omega : (((-32 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t158) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t157) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t157) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_24 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t161, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t160) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t161 (by omega : (((-16 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t161) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t160) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t160.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_25 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t161, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t160) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t161 (by omega : (((-16 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t161) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t160) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t160) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_26 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t150, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t165) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t150 (by omega : (((-64 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t150) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t165) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t165.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_27 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t150, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t165) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t150 (by omega : (((-64 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t150) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t165) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t165) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_28 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t155, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t168) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t155 (by omega : (((-48 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t155) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t168) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t168.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_29 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t155, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t168) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t155 (by omega : (((-48 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t155) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t168) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t168) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_30 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t158, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t170) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t158 (by omega : (((-32 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t158) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t170) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t170.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_31 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t158, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t170) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t158 (by omega : (((-32 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t158) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t170) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t170) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t161, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t172) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t161 (by omega : (((-16 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t161) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t172) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t172.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_33 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t1)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t161, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t172) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64kv1 F b he ht S
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t161 (by omega : (((-16 : ℤ) + ((t / 8 : ℕ) : ℤ)) + (((sz.seqlen_k b / 64 : ℕ) : ℤ) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t161) = some (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t172) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t172) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_34 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t176) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hgd)
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hnb_ge2 : 2 ≤ sz.seqlen_k b / 64 := by omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  have W := eval_w64kv2 F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t178 (by omega : (((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t178) = some (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t176) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t176.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_35 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t178, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t176) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hgd)
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hnb_ge2 : 2 ≤ sz.seqlen_k b / 64 := by omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  have W := eval_w64kv2 F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t178 (by omega : (((t / 8 : ℕ) : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t178) = some (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t176) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t176) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_36 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t181, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t180) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hgd)
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hnb_ge2 : 2 ≤ sz.seqlen_k b / 64 := by omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  have W := eval_w64kv2 F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t181 (by omega : (((16 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t181) = some (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t180) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t180.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_37 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t181, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t180) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hgd)
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hnb_ge2 : 2 ≤ sz.seqlen_k b / 64 := by omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  have W := eval_w64kv2 F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t181 (by omega : (((16 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t181) = some (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t180) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t180) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_38 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t184, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t183) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hgd)
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hnb_ge2 : 2 ≤ sz.seqlen_k b / 64 := by omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  have W := eval_w64kv2 F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t184 (by omega : (((32 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t184) = some (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t183) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t183.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_39 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t184, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t183) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hgd)
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hnb_ge2 : 2 ≤ sz.seqlen_k b / 64 := by omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  have W := eval_w64kv2 F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t184 (by omega : (((32 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t184) = some (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t183) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t183) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_40 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t187, t151, t42]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (t186) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hgd)
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hnb_ge2 : 2 ≤ sz.seqlen_k b / 64 := by omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  have W := eval_w64kv2 F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t187 (by omega : (((48 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t187) = some (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t186) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t186.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_41 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t : Nat) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (hgd : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t187, t151, t67]).indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t none 0) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t186) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hgd)
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hlk_pos : 0 < sz.seqlen_k b := by have := F.h_p184; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hnb_ge2 : 2 ≤ sz.seqlen_k b / 64 := by omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  have W := eval_w64kv2 F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t187 (by omega : (((48 : ℤ) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t187) = some (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t186) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t186) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_42 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t196, t151, t42]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t189) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := hgd
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopv F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t196 (by omega : (((-(64 * (iter : ℤ))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t196) = some (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t189) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t189.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_43 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t196, t151, t67]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t197) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := hgd
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopv F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t196 (by omega : (((-(64 * (iter : ℤ))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t196) = some (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t197) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t197.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_44 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t200, t151, t42]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t199) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := hgd
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopv F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t200 (by omega : ((((16 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t200) = some (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t199) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t199.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_45 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t200, t151, t67]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t201) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := hgd
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopv F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t200 (by omega : ((((16 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t200) = some (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t201) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t201.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_46 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t203, t151, t42]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t202) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := hgd
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopv F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t203 (by omega : ((((32 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t203) = some (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t202) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t202.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_47 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t203, t151, t67]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t204) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := hgd
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopv F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t203 (by omega : ((((32 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t203) = some (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t204) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t204.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_48 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t206, t151, t42]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t205) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := hgd
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopv F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t206 (by omega : ((((48 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t206) = some (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t205) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t205.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_49 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t173)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 2 [SymTerm.var (Var.sreg (SReg.ctaidY)), t206, t151, t67]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t205) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := hgd
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) hgd
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopv F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t206 (by omega : ((((48 : ℤ) + (-(64 * (iter : ℤ)))) + ((t / 8 : ℕ) : ℤ)) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 2) * (64 : ℤ))) = ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t206) = some (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 2) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t205) (SymTerm.const 128)) = some ((paramInt L 16 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 40 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t205) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_50 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t209)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t213, t151, t42]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t211) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := (holdsIn_and_left hgd)
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t209 = some (if (((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) ∧ (¬ ((((sz.seqlen_k b / 64) : ℤ) - 3 - (iter : ℤ)) = -1))) then 1 else 0) from (evalInt_and_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) (evalInt_pnot_ite (evalInt_setp_eq_s32_mod_m1 hblk_ev (by have := bf.hlk_cap; omega) (by have := bf.hlk_cap; omega) hblk_mod)))) hgd
  obtain ⟨h64_blkm1, h64_blkm1_p184⟩ := hmk_k (by omega)
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopk F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg h64_blkm1 h64_blkm1_p184
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t213 (by omega : (((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ)) + ((t / 8 : ℕ) : ℤ)) = ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t213) = some (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t211) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t211.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_51 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t209)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t213, t151, t67]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t211) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := (holdsIn_and_left hgd)
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t209 = some (if (((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) ∧ (¬ ((((sz.seqlen_k b / 64) : ℤ) - 3 - (iter : ℤ)) = -1))) then 1 else 0) from (evalInt_and_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) (evalInt_pnot_ite (evalInt_setp_eq_s32_mod_m1 hblk_ev (by have := bf.hlk_cap; omega) (by have := bf.hlk_cap; omega) hblk_mod)))) hgd
  obtain ⟨h64_blkm1, h64_blkm1_p184⟩ := hmk_k (by omega)
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopk F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg h64_blkm1 h64_blkm1_p184
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t213 (by omega : (((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ)) + ((t / 8 : ℕ) : ℤ)) = ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t213) = some (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t211) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t211) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_52 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t209)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t216, t151, t42]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t215) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := (holdsIn_and_left hgd)
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t209 = some (if (((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) ∧ (¬ ((((sz.seqlen_k b / 64) : ℤ) - 3 - (iter : ℤ)) = -1))) then 1 else 0) from (evalInt_and_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) (evalInt_pnot_ite (evalInt_setp_eq_s32_mod_m1 hblk_ev (by have := bf.hlk_cap; omega) (by have := bf.hlk_cap; omega) hblk_mod)))) hgd
  obtain ⟨h64_blkm1, h64_blkm1_p184⟩ := hmk_k (by omega)
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopk F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg h64_blkm1 h64_blkm1_p184
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t216 (by omega : (((16 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t216) = some (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t215) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t215.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_53 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t209)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t216, t151, t67]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := (holdsIn_and_left hgd)
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t209 = some (if (((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) ∧ (¬ ((((sz.seqlen_k b / 64) : ℤ) - 3 - (iter : ℤ)) = -1))) then 1 else 0) from (evalInt_and_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) (evalInt_pnot_ite (evalInt_setp_eq_s32_mod_m1 hblk_ev (by have := bf.hlk_cap; omega) (by have := bf.hlk_cap; omega) hblk_mod)))) hgd
  obtain ⟨h64_blkm1, h64_blkm1_p184⟩ := hmk_k (by omega)
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopk F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg h64_blkm1 h64_blkm1_p184
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t216 (by omega : (((16 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t216) = some (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t215) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t215) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_54 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t209)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t219, t151, t42]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t218) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := (holdsIn_and_left hgd)
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t209 = some (if (((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) ∧ (¬ ((((sz.seqlen_k b / 64) : ℤ) - 3 - (iter : ℤ)) = -1))) then 1 else 0) from (evalInt_and_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) (evalInt_pnot_ite (evalInt_setp_eq_s32_mod_m1 hblk_ev (by have := bf.hlk_cap; omega) (by have := bf.hlk_cap; omega) hblk_mod)))) hgd
  obtain ⟨h64_blkm1, h64_blkm1_p184⟩ := hmk_k (by omega)
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopk F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg h64_blkm1 h64_blkm1_p184
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t219 (by omega : (((32 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t219) = some (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t218) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t218.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_55 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t209)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t219, t151, t67]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t218) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := (holdsIn_and_left hgd)
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t209 = some (if (((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) ∧ (¬ ((((sz.seqlen_k b / 64) : ℤ) - 3 - (iter : ℤ)) = -1))) then 1 else 0) from (evalInt_and_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) (evalInt_pnot_ite (evalInt_setp_eq_s32_mod_m1 hblk_ev (by have := bf.hlk_cap; omega) (by have := bf.hlk_cap; omega) hblk_mod)))) hgd
  obtain ⟨h64_blkm1, h64_blkm1_p184⟩ := hmk_k (by omega)
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopk F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg h64_blkm1 h64_blkm1_p184
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t219 (by omega : (((32 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t219) = some (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t218) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t218) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_56 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t209)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 0 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t222, t151, t42]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 0 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t221) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := (holdsIn_and_left hgd)
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t209 = some (if (((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) ∧ (¬ ((((sz.seqlen_k b / 64) : ℤ) - 3 - (iter : ℤ)) = -1))) then 1 else 0) from (evalInt_and_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) (evalInt_pnot_ite (evalInt_setp_eq_s32_mod_m1 hblk_ev (by have := bf.hlk_cap; omega) (by have := bf.hlk_cap; omega) hblk_mod)))) hgd
  obtain ⟨h64_blkm1, h64_blkm1_p184⟩ := hmk_k (by omega)
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 0 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopk F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg h64_blkm1 h64_blkm1_p184
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t222 (by omega : (((48 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t222) = some (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t42 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 : ℕ) : ℤ) = (((t % 8) * 8 + 0 : ℕ) : ℤ))))
  have had : evalInt env M₀ (t221) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 0 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    W.hm_t221.trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

private theorem r_step_57 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) (hcuts : summary.CutValSatisfies L M₀ cuts)
    (cid : Dim3) (t iter : Nat) (n_tr : ℤ) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) (ht : t < 128)
    (htr_ev : evalInt (cutThreadEnv cuts L cid t) M₀ t193 = some n_tr) (hiter_n : (iter : ℤ) < n_tr)
    (hgd : HoldsIn (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (t209)) :
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) < sz.seqlen_k b ∧
    (t % 8) * 8 + 64 + 8 ≤ sz.D ∧
    (ViewElem.mk 1 [SymTerm.var (Var.sreg (SReg.ctaidY)), t222, t151, t67]).indicesAt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ =
      some [(cid.y : ℤ), (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + 64 : ℕ) : ℤ)] ∧
    evalInt (cutIterEnv cuts L cid t (some kvReadLoop) iter) M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t221) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have bf := F.h_batch b
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
  have hent_it : HoldsIn env M₀ t173 := (holdsIn_and_left hgd)
  have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t173 :=
    (holdsIn_iter_eq (l := kvReadLoop) rfl (by rfl)).mp hent_it
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_and_left hent_it)
  obtain ⟨hlk_ge, hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) (by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩) b rfl bf).2 hent_th
  rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
  have hiter_le : iter ≤ sz.seqlen_k b / 64 - 2 := by omega
  obtain ⟨h64_nbm2_s64, h64_nbm2_u64, h64_nbm2_p184_u64, h64_nbm2_mulbN⟩ := eval_nbm2_terms_emn bf S hnb_ge2
  obtain ⟨z_blk, hblk_ev, hblk_mod, h64_neg, hmk_k⟩ := eval_iter_terms_emn bf iter S hnb_ge2 hiter_le
  have hgp := holdsIn_of_evalInt_ite (show evalInt env M₀ t209 = some (if (((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) ∧ (¬ ((((sz.seqlen_k b / 64) : ℤ) - 3 - (iter : ℤ)) = -1))) then 1 else 0) from (evalInt_and_ite (show evalInt env M₀ t173 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (¬ ((sz.seqlen_k b : ℤ) < (65 : ℤ)))) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_pnot_ite (evalInt_setp_lt32 S.h_t142 (evalInt_const env M₀ 65) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega))))) (evalInt_pnot_ite (evalInt_setp_eq_s32_mod_m1 hblk_ev (by have := bf.hlk_cap; omega) (by have := bf.hlk_cap; omega) hblk_mod)))) hgd
  obtain ⟨h64_blkm1, h64_blkm1_p184⟩ := hmk_k (by omega)
  have hlk_mod : sz.seqlen_k b % 64 = 0 := by have := F.h_even_mn.2.2.2.2.1; have := bf.hlk_eq_even F.h_even_mn.2.1 F.h_even_mn.2.2.1 F.h_even_mn.2.2.2.1; omega
  have hrow_lt : (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) < sz.seqlen_k b := by omega
  have hcol_le : (t % 8) * 8 + 64 + 8 ≤ sz.D := by have := F.h_d.2.2; omega
  have W := eval_w64loopk F b he ht S h64_nbm2_s64 h64_nbm2_u64 h64_nbm2_p184_u64 h64_nbm2_mulbN iter rfl h64_neg h64_blkm1 h64_blkm1_p184
  have hp1 := (evalInt_of_evalMod64_eq W.hm_t222 (by omega : (((48 : ℤ) + ((((sz.seqlen_k b / 64 : ℕ) : ℤ) - 3 - (iter : ℤ)) * (64 : ℤ))) + ((t / 8 : ℕ) : ℤ)) = ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℤ)) (by omega) (by omega))
  have hrow_cast : ((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℤ) = (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) := by omega
  have hp1' : evalInt env M₀ (t222) = some (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) := by rwa [hrow_cast] at hp1
  have hidx := indicesAt_4_eq (v := 1) he.hcy hp1' S.h_t151 ((evalInt_tidOnly_of_all t67 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht).trans (congrArg some (by omega : (((t % 8) * 8 + 64 : ℕ) : ℤ) = (((t % 8) * 8 + 64 : ℕ) : ℤ))))
  have had : evalInt env M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t221) (SymTerm.const 128)) = some ((paramInt L 8 .w64 + (((cid.y : ℤ) * signedBits .w64 (paramInt L 32 .w64)) + (((((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8) : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64) + ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) + (((t % 8) * 8 + 64 : ℕ) : ℤ)) * 2) % 2 ^ 64) :=
    (evalMod64_add (bas := .s) (eval64_of_mod W.hm_t221) (eval64_const env M₀ 128)).trans (by rw [← hrow_cast]; congr 1; congr 1; push_cast; ring)
  exact ⟨hrow_lt, hcol_le, hidx, had⟩

set_option maxHeartbeats 4000000 in
/-- Unconditional `ReadEventsLand`: all global reads (`Q`, `K`, `V`, `cu_seqlens_*`, `leftpad_k`, `seqused_k`) land in bounds. -/
theorem read_events_land : summary.ReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hM _ hpre hcuts r hr
  have F := launch_pre_facts hL hM hpre
  rw [summary_eq] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · trivial -- R[0] (.memory)
  rcases List.mem_cons.mp hr with rfl | hr
  · trivial -- R[1] (.memory)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 0) (d_off := 0) (by decide) (r_step_2 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 0) (d_off := 64) (by decide) (r_step_3 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 16) (d_off := 0) (by decide) (r_step_4 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 16) (d_off := 64) (by decide) (r_step_5 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 32) (d_off := 0) (by decide) (r_step_6 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 32) (d_off := 64) (by decide) (r_step_7 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 48) (d_off := 0) (by decide) (r_step_8 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 48) (d_off := 64) (by decide) (r_step_9 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 64) (d_off := 0) (by decide) (r_step_10 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 64) (d_off := 64) (by decide) (r_step_11 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 80) (d_off := 0) (by decide) (r_step_12 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 80) (d_off := 64) (by decide) (r_step_13 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 96) (d_off := 0) (by decide) (r_step_14 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 96) (d_off := 64) (by decide) (r_step_15 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 112) (d_off := 0) (by decide) (r_step_16 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact q_read_lands F (Or.inl F.h_even_mn.1) (r_off := 112) (d_off := 64) (by decide) (r_step_17 (cuts := cuts) F)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8)) (d_off := 0) (by decide) (r_step_18 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8)) (d_off := 64) (by decide) (r_step_19 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8)) (d_off := 0) (by decide) (r_step_20 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8)) (d_off := 64) (by decide) (r_step_21 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8)) (d_off := 0) (by decide) (r_step_22 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8)) (d_off := 64) (by decide) (r_step_23 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8)) (d_off := 0) (by decide) (r_step_24 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8)) (d_off := 64) (by decide) (r_step_25 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8)) (d_off := 0) (by decide) (r_step_26 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 0 + t / 8)) (d_off := 64) (by decide) (r_step_27 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8)) (d_off := 0) (by decide) (r_step_28 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 16 + t / 8)) (d_off := 64) (by decide) (r_step_29 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8)) (d_off := 0) (by decide) (r_step_30 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 32 + t / 8)) (d_off := 64) (by decide) (r_step_31 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8)) (d_off := 0) (by decide) (r_step_32 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 1) * 64 + 48 + t / 8)) (d_off := 64) (by decide) (r_step_33 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8)) (d_off := 0) (by decide) (r_step_34 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 0 + t / 8)) (d_off := 64) (by decide) (r_step_35 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8)) (d_off := 0) (by decide) (r_step_36 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 16 + t / 8)) (d_off := 64) (by decide) (r_step_37 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8)) (d_off := 0) (by decide) (r_step_38 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 32 + t / 8)) (d_off := 64) (by decide) (r_step_39 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8)) (d_off := 0) (by decide) (r_step_40 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_noloop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t => (((sz.seqlen_k b / 64 : ℕ) - 2) * 64 + 48 + t / 8)) (d_off := 64) (by decide) (r_step_41 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8)) (d_off := 0) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_42 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 0 + t / 8)) (d_off := 64) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_43 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8)) (d_off := 0) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_44 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 16 + t / 8)) (d_off := 64) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_45 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8)) (d_off := 0) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_46 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 32 + t / 8)) (d_off := 64) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_47 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8)) (d_off := 0) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_48 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact v_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 2 - iter) * 64 + 48 + t / 8)) (d_off := 64) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_49 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8)) (d_off := 0) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_50 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 0 + t / 8)) (d_off := 64) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_51 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8)) (d_off := 0) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_52 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 16 + t / 8)) (d_off := 64) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_53 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8)) (d_off := 0) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_54 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 32 + t / 8)) (d_off := 64) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_55 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8)) (d_off := 0) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_56 F hcuts)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact k_read_lands_loop F (Or.inl ⟨F.h_even_mn.2.1, F.h_even_mn.2.2.1⟩) (row_fn := fun b t iter => (((sz.seqlen_k b / 64 : ℕ) - 3 - iter) * 64 + 48 + t / 8)) (d_off := 64) (by decide) (fun (cid : Dim3) (t : Nat) hgrid => (eval_kv_loop F (cuts := cuts) hgrid ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩ rfl (F.h_batch _)).1) (r_step_57 F hcuts)
  · cases hr

/-! ## 9. Unconditional `o_writes_land`, `one_writer`, & Conditional `writes_land_under_safe` -/

set_option maxHeartbeats 4000000 in
/-- Every `O` output store (`w.elem.view = 0`) lands in bounds unconditionally. -/
theorem o_writes_land :
    ∀ w ∈ summary.writes, w.elem.view = 0 →
      summary.WritesLandAt (memSpec (𝕜 := 𝕜)) w := by
  intro w hw hvw L M₀ sz s i cuts hL hM _ hpre _
  have F := launch_pre_facts hL hM hpre
  rw [summary_eq] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · nomatch hvw -- W[0] (view 1)
  rcases List.mem_cons.mp hw with rfl | hw
  · nomatch hvw -- W[1] (view 1)
  rcases List.mem_cons.mp hw with rfl | hw
  · nomatch hvw -- W[2] (view 1)
  rcases List.mem_cons.mp hw with rfl | hw
  · nomatch hvw -- W[3] (view 1)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 0) (d_off := 0) (by decide) (w_step_4 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 0) (d_off := 4) (by decide) (w_step_5 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 0) (d_off := 64) (by decide) (w_step_6 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 0) (d_off := 68) (by decide) (w_step_7 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 16) (d_off := 0) (by decide) (w_step_8 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 16) (d_off := 4) (by decide) (w_step_9 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 16) (d_off := 64) (by decide) (w_step_10 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 16) (d_off := 68) (by decide) (w_step_11 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 32) (d_off := 0) (by decide) (w_step_12 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 32) (d_off := 4) (by decide) (w_step_13 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 32) (d_off := 64) (by decide) (w_step_14 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 32) (d_off := 68) (by decide) (w_step_15 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 48) (d_off := 0) (by decide) (w_step_16 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 48) (d_off := 4) (by decide) (w_step_17 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 48) (d_off := 64) (by decide) (w_step_18 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 48) (d_off := 68) (by decide) (w_step_19 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 64) (d_off := 0) (by decide) (w_step_20 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 64) (d_off := 4) (by decide) (w_step_21 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 64) (d_off := 64) (by decide) (w_step_22 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 64) (d_off := 68) (by decide) (w_step_23 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 80) (d_off := 0) (by decide) (w_step_24 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 80) (d_off := 4) (by decide) (w_step_25 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 80) (d_off := 64) (by decide) (w_step_26 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 80) (d_off := 68) (by decide) (w_step_27 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 96) (d_off := 0) (by decide) (w_step_28 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 96) (d_off := 4) (by decide) (w_step_29 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 96) (d_off := 64) (by decide) (w_step_30 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 96) (d_off := 68) (by decide) (w_step_31 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 112) (d_off := 0) (by decide) (w_step_32 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 112) (d_off := 4) (by decide) (w_step_33 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 112) (d_off := 64) (by decide) (w_step_34 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 112) (d_off := 68) (by decide) (w_step_35 (cuts := cuts) F)
  · cases hw

private def WriteAligned (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] (w : WriteEventSummary) (v s b : Nat) : Prop :=
  w.elem.view = v ∧ w.span = s ∧ w.bytes = b ∧
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) (cid : Dim3) (t iter : Nat) (idx : List ℤ),
    InGrid L summary.ntid cid t → summary.CutValSatisfies L M₀ cuts →
    LoopSummary.InIteration w.loop (withCutVal cuts (threadEnv L cid t)) M₀ iter →
    HoldsIn (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ w.guard →
    w.elem.indicesAt (LoopSummary.envAt w.loop (withCutVal cuts (threadEnv L cid t)) iter) M₀ = some idx →
    idx ≠ [] ∧ (s : ℤ) ∣ idx.getLastD 0

set_option maxHeartbeats 4000000 in
private theorem write_aligned :
    ∀ w ∈ summary.writes, WriteAligned 𝕜 w 0 4 8 ∨ WriteAligned 𝕜 w 1 1 4 := by
  intro w hw
  rw [summary_eq] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[0] (view 1)
    refine Or.inr ⟨rfl, rfl, rfl, fun _ _ _ _ _ iter _ _ _ hit _ hidx => ?_⟩
    subst hit
    exact idx_aligned_1_of_cons hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[1] (view 1)
    refine Or.inr ⟨rfl, rfl, rfl, fun _ _ _ _ _ iter _ _ _ hit _ hidx => ?_⟩
    subst hit
    exact idx_aligned_1_of_cons hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[2] (view 1)
    refine Or.inr ⟨rfl, rfl, rfl, fun _ _ _ _ _ iter _ _ _ hit _ hidx => ?_⟩
    subst hit
    exact idx_aligned_1_of_cons hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[3] (view 1)
    refine Or.inr ⟨rfl, rfl, rfl, fun _ _ _ _ _ iter _ _ _ hit _ hidx => ?_⟩
    subst hit
    exact idx_aligned_1_of_cons hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[4] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t42) = some (((t % 8) * 8 + 0 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 0, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[5] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t61) = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 1, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[6] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t67) = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 16, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[7] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t72) = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 17, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[8] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t42) = some (((t % 8) * 8 + 0 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 0, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[9] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t61) = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 1, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[10] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t67) = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 16, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[11] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t72) = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 17, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[12] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t42) = some (((t % 8) * 8 + 0 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 0, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[13] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t61) = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 1, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[14] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t67) = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 16, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[15] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t72) = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 17, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[16] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t42) = some (((t % 8) * 8 + 0 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 0, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[17] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t61) = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 1, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[18] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t67) = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 16, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[19] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t72) = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 17, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[20] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t42) = some (((t % 8) * 8 + 0 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 0, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[21] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t61) = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 1, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[22] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t67) = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 16, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[23] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t72) = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 17, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[24] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t42) = some (((t % 8) * 8 + 0 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 0, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[25] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t61) = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 1, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[26] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t67) = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 16, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[27] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t72) = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 17, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[28] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t42) = some (((t % 8) * 8 + 0 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 0, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[29] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t61) = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 1, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[30] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t67) = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 16, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[31] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t72) = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 17, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[32] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t42) = some (((t % 8) * 8 + 0 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 0, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[33] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t61) = some (((t % 8) * 8 + 4 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 1, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[34] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t67) = some (((t % 8) * 8 + 64 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 16, by push_cast; ring⟩ hidx
  rcases List.mem_cons.mp hw with rfl | hw
  · -- W[35] (view 0)
    refine Or.inl ⟨rfl, rfl, rfl, fun L M₀ cuts cid t iter idx hg _ hit _ hidx => ?_⟩
    subst hit
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    rw [summary_ntid] at hg
    have ht_col : evalInt env M₀ (t72) = some (((t % 8) * 8 + 68 : ℕ) : ℤ) :=
      evalInt_tidOnly_of_all _ (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid hg.2.2.2
    exact idx_aligned_4_of_4 ht_col ⟨(t % 8) * 2 + 17, by push_cast; ring⟩ hidx
  · cases hw

/-- Unconditional `OneWriter` (`summary.OneWriter`). -/
theorem one_writer : summary.OneWriter (memSpec (𝕜 := 𝕜)) := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout :=
    fun sz => ⟨_, rfl⟩
  refine summary.oneWriter_of_elems (memSpec (𝕜 := 𝕜)) hlayout ?_ ?_
  · intro n₁ n₂ h₁ h₂ _
    rcases write_aligned (𝕜 := 𝕜) _ (List.getElem_mem h₁) with ⟨hv1, hs1, hb1, ha1⟩ | ⟨hv1, hs1, hb1, ha1⟩ <;>
      rcases write_aligned (𝕜 := 𝕜) _ (List.getElem_mem h₂) with ⟨hv2, hs2, hb2, ha2⟩ | ⟨hv2, hs2, hb2, ha2⟩
    · exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) hs1 hs2 hb1 hb2 ha1 ha2
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hview; rw [hv1, hv2] at hview; nomatch hview
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hview; rw [hv1, hv2] at hview; nomatch hview
    · exact summary.oneWriterElems_of_aligned_runs (memSpec (𝕜 := 𝕜)) hs1 hs2 hb1 hb2 ha1 ha2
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

set_option maxHeartbeats 4000000 in
/-- Conditional `writes_land` under `Safe3162`. -/
theorem writes_land_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      Safe3162 L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes, summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  intro L M₀ sz s i cuts hSafe hL hM hS hpre hcuts w hw
  have F := launch_pre_facts hL hM hpre
  rw [summary_eq] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact lse_write_lands F (r_in := fun t => ((t / 32) * 16 + (t % 32) / 4)) (w_step_0 (cuts := cuts) F hSafe)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact lse_write_lands F (r_in := fun t => ((t / 32) * 16 + (t % 32) / 4 + 8)) (w_step_1 (cuts := cuts) F hSafe)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact lse_write_lands F (r_in := fun t => ((t / 32) * 16 + (t % 32) / 4 + 64)) (w_step_2 (cuts := cuts) F hSafe)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact lse_write_lands F (r_in := fun t => ((t / 32) * 16 + (t % 32) / 4 + 72)) (w_step_3 (cuts := cuts) F hSafe)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 0) (d_off := 0) (by decide) (w_step_4 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 0) (d_off := 4) (by decide) (w_step_5 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 0) (d_off := 64) (by decide) (w_step_6 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 0) (d_off := 68) (by decide) (w_step_7 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 16) (d_off := 0) (by decide) (w_step_8 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 16) (d_off := 4) (by decide) (w_step_9 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 16) (d_off := 64) (by decide) (w_step_10 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 16) (d_off := 68) (by decide) (w_step_11 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 32) (d_off := 0) (by decide) (w_step_12 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 32) (d_off := 4) (by decide) (w_step_13 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 32) (d_off := 64) (by decide) (w_step_14 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 32) (d_off := 68) (by decide) (w_step_15 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 48) (d_off := 0) (by decide) (w_step_16 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 48) (d_off := 4) (by decide) (w_step_17 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 48) (d_off := 64) (by decide) (w_step_18 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 48) (d_off := 68) (by decide) (w_step_19 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 64) (d_off := 0) (by decide) (w_step_20 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 64) (d_off := 4) (by decide) (w_step_21 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 64) (d_off := 64) (by decide) (w_step_22 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 64) (d_off := 68) (by decide) (w_step_23 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 80) (d_off := 0) (by decide) (w_step_24 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 80) (d_off := 4) (by decide) (w_step_25 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 80) (d_off := 64) (by decide) (w_step_26 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 80) (d_off := 68) (by decide) (w_step_27 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 96) (d_off := 0) (by decide) (w_step_28 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 96) (d_off := 4) (by decide) (w_step_29 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 96) (d_off := 64) (by decide) (w_step_30 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 96) (d_off := 68) (by decide) (w_step_31 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 112) (d_off := 0) (by decide) (w_step_32 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 112) (d_off := 4) (by decide) (w_step_33 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 112) (d_off := 64) (by decide) (w_step_34 (cuts := cuts) F)
  rcases List.mem_cons.mp hw with rfl | hw
  · exact o_write_lands F (Or.inl F.h_even_mn.1) (r_off := 112) (d_off := 68) (by decide) (w_step_35 (cuts := cuts) F)
  · cases hw

/-! ## 10. Unconditional `elements_written` (`o`, `softmax_lse`, & `AllStructuralUnder` Bundle) -/

private theorem writerAt_o {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {idx : List ℤ}
    {site bytes span : Nat} {g a wt cx cy cz : SymTerm} {el : ViewElem} {dom : List SymTerm}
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
  simp [WriteEventSummary.writerAt, List.lookup,
    show (Var.sreg .ctaidX == Var.sreg .ctaidX) = true by decide,
    show (Var.sreg .ctaidY == Var.sreg .ctaidX) = false by decide,
    show (Var.sreg .ctaidY == Var.sreg .ctaidY) = true by decide,
    show (Var.sreg .ctaidZ == Var.sreg .ctaidX) = false by decide,
    show (Var.sreg .ctaidZ == Var.sreg .ctaidY) = false by decide,
    show (Var.sreg .ctaidZ == Var.sreg .ctaidZ) = true by decide,
    hcx, hcy, hcz, hwt]

private theorem writerAt_lse {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {idx : List ℤ}
    {site bytes span : Nat} {g a wt cz cy cx : SymTerm} {el : ViewElem} {dom : List SymTerm}
    {hx hy hz ht : Nat}
    (hcz : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ cz = some (hz : ℤ))
    (hcy : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ cy = some (hy : ℤ))
    (hcx : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ cx = some (hx : ℤ))
    (hwt : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wt = some (ht : ℤ)) :
    WriteEventSummary.writerAt
      { site := site, guard := g, addr := a, bytes := bytes, span := span, elem := el,
        loop := none, atomic := false,
        writerCta := [(Var.sreg .ctaidZ, cz), (Var.sreg .ctaidY, cy), (Var.sreg .ctaidX, cx)],
        writerThread := wt, writerInst := [], writerDomain := dom }
      L M₀ cuts idx = some (⟨hx, hy, hz⟩, ht, 0) := by
  simp [WriteEventSummary.writerAt, List.lookup,
    show (Var.sreg .ctaidX == Var.sreg .ctaidZ) = false by decide,
    show (Var.sreg .ctaidX == Var.sreg .ctaidY) = false by decide,
    show (Var.sreg .ctaidX == Var.sreg .ctaidX) = true by decide,
    show (Var.sreg .ctaidY == Var.sreg .ctaidZ) = false by decide,
    show (Var.sreg .ctaidY == Var.sreg .ctaidY) = true by decide,
    show (Var.sreg .ctaidZ == Var.sreg .ctaidZ) = true by decide,
    hcz, hcy, hcx, hwt]

set_option maxHeartbeats 16000000 in
/-- Unconditional `ElementsWrittenOn 0` (`output.o`). -/
theorem o_elements_written : summary.ElementsWrittenOn (memSpec (𝕜 := 𝕜)) 0 := by
  intro L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, flash_fwd_kernel_spec] at hlay
  injection hlay with hl; subst hl
  injection hview with hv; subst hv
  rcases idx with ⟨b, i_f, h_f, d_f, ⟨⟩⟩
  simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.Index.toInts, Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar]
  have bf := F.h_batch b
  have hi_lt : (i_f : ℕ) < sz.seqlen_q b := i_f.isLt
  have hd_isLt : (d_f : ℕ) < sz.D := d_f.isLt
  have hd_mod8 : sz.D % 8 = 0 := F.h_d.2.1
  have hd_lt : (d_f : ℕ) < 128 := by have := F.h_d.1; omega
  have hi_le : (i_f : ℤ) < paramInt L 180 .w32 := by have := bf.hq_le; omega
  have hp180_b := F.h_p180 b.pos
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)])
  let cid : Dim3 := ⟨(i_f : ℕ) / 128, b.1, h_f.1⟩
  let t : Nat := (((i_f : ℕ) % 16) * 8) + (((d_f : ℕ) % 64) / 8)
  have hcx : cid.x < L.nctaid.x := by have := F.hgx b.pos; dsimp only [cid]; omega
  have hcy : cid.y < L.nctaid.y := by dsimp only [cid]; rw [F.hgy]; exact b.isLt
  have hcz : cid.z < L.nctaid.z := by dsimp only [cid]; rw [F.hgz]; exact h_f.isLt
  have ht : t < 128 := by dsimp only [t]; omega
  have hgrid : InGrid L summary.ntid cid t := by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have hw_m2 : evalInt wenv M₀ t48 = some ((2 * (i_f : ℕ) : ℕ) : ℤ) := by
    unfold t48
    have hm := evalInt_mulLo64 (bas := .s) (rfl : evalInt wenv M₀ (.var (.outIndex 1)) = some (i_f : ℤ)) (evalInt_const wenv M₀ 2)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
    exact hm.trans (by congr 1; push_cast; ring)
  have hw_cx : evalInt wenv M₀ t49 = some (((i_f : ℕ) / 128 : ℕ) : ℤ) := by
    unfold t49
    rw [evalInt_div_u64 256 hw_m2 (Nat.cast_nonneg _) (by omega) (by decide)]; congr 1; omega
  have hw_cy : evalInt wenv M₀ t50 = some (b : ℤ) := by
    unfold t50
    have hm := evalInt_mulLo64 (bas := .s) (rfl : evalInt wenv M₀ (.var (.outIndex 0)) = some (b : ℤ)) (evalInt_const wenv M₀ 2)
    rw [Int.emod_eq_of_lt (by omega) (by have := F.h_b.2; omega)] at hm
    rw [evalInt_div_u64 2 hm (by omega) (by have := F.h_b.2; omega) (by decide)]; congr 1; omega
  have hw_cz : evalInt wenv M₀ t51 = some (h_f : ℤ) := by
    unfold t51
    have hm := evalInt_mulLo64 (bas := .s) (rfl : evalInt wenv M₀ (.var (.outIndex 2)) = some (h_f : ℤ)) (evalInt_const wenv M₀ 2)
    rw [Int.emod_eq_of_lt (by omega) (by have := h_f.isLt; have := F.h_h.2; omega)] at hm
    rw [evalInt_div_u64 2 hm (by omega) (by have := h_f.isLt; have := F.h_h.2; omega) (by decide)]; congr 1; omega
  have hw_r256 : evalInt wenv M₀ t53 = some ((2 * ((i_f : ℕ) % 128) : ℕ) : ℤ) := by
    unfold t53
    rw [evalInt_rem_u64 256 hw_m2 (Nat.cast_nonneg _) (by decide) (by decide)]; congr 1; omega
  have hw_rshl3 : evalInt wenv M₀ t54 = some ((((i_f : ℕ) % 16) * 8 : ℕ) : ℤ) := by
    unfold t54
    have hs1 := evalInt_shr_u64 1 1 rfl (by decide) hw_r256 (Nat.cast_nonneg _) (by omega)
    rw [show ((2 * ((i_f : ℕ) % 128) : ℕ) : ℤ) / 2 ^ 1 = (((i_f : ℕ) % 128 : ℕ) : ℤ) by omega] at hs1
    have ha15 := evalInt_and_u64 15 hs1 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (15 : ℤ).toNat = 15 by decide, nat_and_15_eq_mod] at ha15
    have hsh3 := evalInt_shl64_lit (bas := .u) 3 3 rfl (by decide) ha15
    rw [Int.emod_eq_of_lt (by positivity) (by omega)] at hsh3
    exact hsh3.trans (by congr 1; omega)
  have mk_wth_o : ∀ {u : SymTerm}, evalInt wenv M₀ u = some ((((d_f : ℕ) % 64) / 8 : ℕ) : ℤ) →
      evalInt wenv M₀ (.app2 (.ibin .or ⟨.u, .w64⟩)
        (.app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) u) t54)
        (.const 0)) = some (t : ℤ) := by
    intro u hu
    have hor1 := evalInt_or_u64 (evalInt_const wenv M₀ 0) hu (by decide) (by decide) (Nat.cast_nonneg _) (by omega)
    simp only [show (0 : ℤ).toNat = 0 by decide, Int.toNat_natCast, Nat.zero_or] at hor1
    have hor2 := evalInt_or_u64 hor1 hw_rshl3 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
    simp only [Int.toNat_natCast] at hor2
    rw [Nat.or_comm, or_eq_add_of_dvd 3 ⟨(i_f : ℕ) % 16, by ring⟩ (by omega : ((d_f : ℕ) % 64) / 8 < 2 ^ 3)] at hor2
    exact evalInt_or_zero_right hor2 (by omega)
  have hw_th_0 : (if (d_f : ℕ) < 64 then 0 else 2) + (((d_f : ℕ) % 8) / 4) = 0 →
      evalInt wenv M₀ t55 = some (t : ℤ) := fun hq => by
    unfold t55
    exact mk_wth_o (evalInt_outIdx3_cond (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t52) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0)) 0 (fun x => (((x % 64) / 8 : ℕ) : ℤ)) (by rfl) rfl hd_lt hq)
  have hw_th_1 : (if (d_f : ℕ) < 64 then 0 else 2) + (((d_f : ℕ) % 8) / 4) = 1 →
      evalInt wenv M₀ t63 = some (t : ℤ) := fun hq => by
    unfold t63
    exact mk_wth_o (evalInt_outIdx3_cond (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t62) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0)) 1 (fun x => (((x % 64) / 8 : ℕ) : ℤ)) (by rfl) rfl hd_lt hq)
  have hw_th_2 : (if (d_f : ℕ) < 64 then 0 else 2) + (((d_f : ℕ) % 8) / 4) = 2 →
      evalInt wenv M₀ t69 = some (t : ℤ) := fun hq => by
    unfold t69
    exact mk_wth_o (evalInt_outIdx3_cond (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0)) 2 (fun x => (((x % 64) / 8 : ℕ) : ℤ)) (by rfl) rfl hd_lt hq)
  have hw_th_3 : (if (d_f : ℕ) < 64 then 0 else 2) + (((d_f : ℕ) % 8) / 4) = 3 →
      evalInt wenv M₀ t74 = some (t : ℤ) := fun hq => by
    unfold t74
    exact mk_wth_o (evalInt_outIdx3_cond (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t73) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0)) 3 (fun x => (((x % 64) / 8 : ℕ) : ℤ)) (by rfl) rfl hd_lt hq)
  let qr : Nat := ((i_f : ℕ) % 128) / 16
  let qd : Nat := (if (d_f : ℕ) < 64 then 0 else 2) + (((d_f : ℕ) % 8) / 4)
  have hqr_cases : qr = 0 ∨ qr = 1 ∨ qr = 2 ∨ qr = 3 ∨ qr = 4 ∨ qr = 5 ∨ qr = 6 ∨ qr = 7 := by dsimp only [qr]; omega
  have hqd_cases : qd = 0 ∨ qd = 1 ∨ qd = 2 ∨ qd = 3 := by dsimp only [qd]; split_ifs <;> omega
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht (holdsIn_mk_evalInt_ite (eval_t1_emn F b bf he hcx) (by dsimp only [cid]; omega))
  have W := eval_w64oq F b he ht S
  rcases hqr_cases with hqr | hqr | hqr | hqr | hqr | hqr | hqr | hqr
  · -- qr=0
    rcases hqd_cases with hqd | hqd | hqd | hqd
    · -- qr=0, qd=0 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 4) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_4 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_0 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=0, qd=1 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 5) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_5 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_1 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=0, qd=2 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 6) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_6 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_2 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=0, qd=3 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 7) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_7 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_3 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
  · -- qr=1
    rcases hqd_cases with hqd | hqd | hqd | hqd
    · -- qr=1, qd=0 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 8) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_8 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_0 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=1, qd=1 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 9) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_9 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_1 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=1, qd=2 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 10) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_10 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_2 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=1, qd=3 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 11) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_11 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_3 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
  · -- qr=2
    rcases hqd_cases with hqd | hqd | hqd | hqd
    · -- qr=2, qd=0 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 12) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_12 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_0 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=2, qd=1 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 13) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_13 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_1 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=2, qd=2 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 14) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_14 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_2 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=2, qd=3 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 15) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_15 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_3 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
  · -- qr=3
    rcases hqd_cases with hqd | hqd | hqd | hqd
    · -- qr=3, qd=0 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 16) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_16 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_0 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=3, qd=1 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 17) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_17 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_1 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=3, qd=2 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 18) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_18 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_2 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=3, qd=3 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 19) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_19 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_3 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
  · -- qr=4
    rcases hqd_cases with hqd | hqd | hqd | hqd
    · -- qr=4, qd=0 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 20) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_20 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_0 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=4, qd=1 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 21) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_21 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_1 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=4, qd=2 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 22) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_22 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_2 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=4, qd=3 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 23) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_23 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_3 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
  · -- qr=5
    rcases hqd_cases with hqd | hqd | hqd | hqd
    · -- qr=5, qd=0 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 24) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_24 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_0 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=5, qd=1 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 25) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_25 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_1 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=5, qd=2 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 26) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_26 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_2 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=5, qd=3 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 27) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_27 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_3 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
  · -- qr=6
    rcases hqd_cases with hqd | hqd | hqd | hqd
    · -- qr=6, qd=0 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 28) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_28 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_0 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=6, qd=1 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 29) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_29 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_1 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=6, qd=2 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 30) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_30 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_2 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=6, qd=3 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 31) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_31 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_3 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
  · -- qr=7
    rcases hqd_cases with hqd | hqd | hqd | hqd
    · -- qr=7, qd=0 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 32) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_32 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_0 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=7, qd=1 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 33) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_33 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_1 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=7, qd=2 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 34) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_34 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_2 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
    · -- qr=7, qd=3 (nm)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 35) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hgd : HoldsIn env M₀ (t1) :=
        holdsIn_mk_evalInt_ite S.h_t1 (by dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)
      have hidx_ev := (w_step_35 (cuts := cuts) F cid t hcx hcy hcz ht hgd).2.2.1
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hw_cx hw_cy hw_cz (hw_th_3 (by omega)), hgrid, rfl, hgd, by simp [runPos]; omega, ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _
      rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, List.getLastD_cons, List.getLastD_nil, List.cons.injEq, and_true]
      refine ⟨rfl, ?_, rfl, ?_⟩ <;> (dsimp only [cid, t, qr, qd] at *; split_ifs at * <;> omega)

set_option maxHeartbeats 16000000 in
/-- Unconditional `ElementsWrittenOn 1` (`output.softmax_lse`). -/
theorem lse_elements_written : summary.ElementsWrittenOn (memSpec (𝕜 := 𝕜)) 1 := by
  intro L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, flash_fwd_kernel_spec] at hlay
  injection hlay with hl; subst hl
  injection hview with hv; subst hv
  rcases idx with ⟨b, h_f, i_f, ⟨⟩⟩
  simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.Index.toInts, Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar]
  have bf := F.h_batch b
  have hi_lt : (i_f : ℕ) < sz.seqlen_q b := i_f.isLt
  have hi_le : (i_f : ℤ) < paramInt L 180 .w32 := by have := bf.hq_le; omega
  have hp180_b := F.h_p180 b.pos
  have hcx_lim := F.hcx_lim; have hcy_lim := F.hcy_lim; have hcz_lim := F.hcz_lim; have hlk_cap := bf.hlk_cap
  let wenv := withCutVal cuts (atIndices (launchEnv L) [(b : ℤ), (h_f : ℤ), (i_f : ℤ)])
  let cid : Dim3 := ⟨(i_f : ℕ) / 128, b.1, h_f.1⟩
  have hcx : cid.x < L.nctaid.x := by have := F.hgx b.pos; dsimp only [cid]; omega
  have hcy : cid.y < L.nctaid.y := by dsimp only [cid]; rw [F.hgy]; exact b.isLt
  have hcz : cid.z < L.nctaid.z := by dsimp only [cid]; rw [F.hgz]; exact h_f.isLt
  have hw_cz : evalInt wenv M₀ t21 = some (h_f : ℤ) := by
    unfold t21
    have hm := evalInt_mulLo64 (bas := .s) (rfl : evalInt wenv M₀ (.var (.outIndex 1)) = some (h_f : ℤ)) (evalInt_const wenv M₀ 4)
    rw [Int.emod_eq_of_lt (by omega) (by have := h_f.isLt; have := F.h_h.2; omega)] at hm
    rw [evalInt_div_u64 4 hm (by omega) (by have := h_f.isLt; have := F.h_h.2; omega) (by decide)]; congr 1; omega
  have hw_cy : evalInt wenv M₀ t22 = some (b : ℤ) := by
    unfold t22
    have hm := evalInt_mulLo64 (bas := .s) (rfl : evalInt wenv M₀ (.var (.outIndex 0)) = some (b : ℤ)) (evalInt_const wenv M₀ 4)
    rw [Int.emod_eq_of_lt (by omega) (by have := F.h_b.2; omega)] at hm
    rw [evalInt_div_u64 4 hm (by omega) (by have := F.h_b.2; omega) (by decide)]; congr 1; omega
  have hw_m4 : evalInt wenv M₀ t23 = some ((4 * (i_f : ℕ) : ℕ) : ℤ) := by
    unfold t23
    have hm := evalInt_mulLo64 (bas := .s) (rfl : evalInt wenv M₀ (.var (.outIndex 2)) = some (i_f : ℤ)) (evalInt_const wenv M₀ 4)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
    exact hm.trans (by congr 1; push_cast; ring)
  have hw_cx : evalInt wenv M₀ t24 = some (((i_f : ℕ) / 128 : ℕ) : ℤ) := by
    unfold t24
    rw [evalInt_div_u64 512 hw_m4 (Nat.cast_nonneg _) (by omega) (by decide)]; congr 1; omega
  have hw_r512 : evalInt wenv M₀ t25 = some ((4 * ((i_f : ℕ) % 128) : ℕ) : ℤ) := by
    unfold t25
    rw [evalInt_rem_u64 512 hw_m4 (Nat.cast_nonneg _) (by decide) (by decide)]; congr 1; omega
  let t : Nat := ((((i_f : ℕ) % 128) / 16) % 4) * 32 + (((i_f : ℕ) % 128) % 8) * 4
  have ht : t < 128 := by dsimp only [t]; omega
  have hgrid : InGrid L summary.ntid cid t := by rw [summary_ntid]; exact ⟨hcx, hcy, hcz, ht⟩
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine_emn F b rfl bf he hcx hcy hcz ht
    (holdsIn_mk_evalInt_ite (eval_t1_emn F b bf he hcx) (by dsimp only [cid]; omega))
  have W := eval_w64oq F b he ht S
  have hw_th_nm : evalInt wenv M₀ t26 = some (t : ℤ) := by
    unfold t26
    have hs2 := evalInt_shr_u64 2 2 rfl (by decide) hw_r512 (Nat.cast_nonneg _) (by omega)
    rw [show ((4 * ((i_f : ℕ) % 128) : ℕ) : ℤ) / 2 ^ 2 = (((i_f : ℕ) % 128 : ℕ) : ℤ) by omega] at hs2
    have ha7 := evalInt_and_u64 7 hs2 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (7 : ℤ).toNat = 7 by decide, nat_and_7_eq_mod] at ha7
    have hsh2 := evalInt_shl64_lit (bas := .u) 2 2 rfl (by decide) ha7
    rw [Int.emod_eq_of_lt (by positivity) (by omega),
        show (((((i_f : ℕ) % 128) % 8 : ℕ) : ℤ) * 2 ^ 2) = (((((i_f : ℕ) % 128) % 8) * 4 : ℕ) : ℤ) by push_cast; ring] at hsh2
    have hor1 := evalInt_or_u64 (evalInt_const wenv M₀ 0) hsh2 (by decide) (by decide) (Nat.cast_nonneg _) (by omega)
    simp only [show (0 : ℤ).toNat = 0 by decide, Int.toNat_natCast, Nat.zero_or] at hor1
    have hs6 := evalInt_shr_u64 6 6 rfl (by decide) hw_r512 (Nat.cast_nonneg _) (by omega)
    rw [show ((4 * ((i_f : ℕ) % 128) : ℕ) : ℤ) / 2 ^ 6 = ((((i_f : ℕ) % 128) / 16 : ℕ) : ℤ) by omega] at hs6
    have ha3 := evalInt_and_u64 3 hs6 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Int.toNat_natCast, show (3 : ℤ).toNat = 3 by decide, nat_and_3_eq_mod] at ha3
    have hsh5 := evalInt_shl64_lit (bas := .u) 5 5 rfl (by decide) ha3
    rw [Int.emod_eq_of_lt (by positivity) (by omega),
        show ((((((i_f : ℕ) % 128) / 16) % 4 : ℕ) : ℤ) * 2 ^ 5) = ((((((i_f : ℕ) % 128) / 16) % 4) * 32 : ℕ) : ℤ) by push_cast; ring] at hsh5
    have hor2 := evalInt_or_u64 hor1 hsh5 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
    simp only [Int.toNat_natCast] at hor2
    rw [Nat.or_comm, or_eq_add_of_dvd 5 ⟨(((i_f : ℕ) % 128) / 16) % 4, by ring⟩ (by omega)] at hor2
    exact evalInt_or_zero_right hor2 (by omega)
  let qn : Nat := (if (i_f : ℕ) % 128 < 64 then 0 else 2) + (((i_f : ℕ) % 128) % 16) / 8
  have hqn : qn = 0 ∨ qn = 1 ∨ qn = 2 ∨ qn = 3 := by dsimp only [qn]; split_ifs <;> omega
  rcases hqn with hqn | hqn | hqn | hqn
  · -- qn=0
    obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
      ⟨_, List.mem_of_getElem? (i := 0) (by rw [summary_eq]; rfl), rfl⟩
    subst hw_eq
    have hgd : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t5) (t6)))) :=
      holdsIn_mk_evalInt_ite (evalInt_and_ite (show evalInt env M₀ t2 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (t % 4 = 0)) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_tidOnly_of_all (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (SymTerm.var Var.tid) (SymTerm.const 3)) (SymTerm.const 0))) (fun u => (if u % 4 = 0 then (1 : ℤ) else 0)) rfl (by rfl) he.htid ht))) (evalInt_pnot_ite (evalInt_setp_ge32 (evalInt_tidOnly_of_all t5 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.h_t6 (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega)))) (by dsimp only [cid, t, qn] at *; split_ifs at * <;> omega)
    have hidx_ev := eval_lse_emn_indices F b bf he hcz ht S (evalInt_of_evalMod64_eq W.hm_t19 (by omega : (((128 * (cid.x : ℤ)) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ)) (by omega) (by omega)) (evalInt_of_evalMod64_eq W.hm_t19 (by omega : (((128 * (cid.x : ℤ)) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ)) (by omega) (by omega)) (by omega : ((t / 32) * 16 + (t % 32) / 4) < 128)
    refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_lse hw_cz hw_cy hw_cx hw_th_nm, hgrid, rfl, hgd, by simp [runPos], ?_⟩
    change (ViewElem.indicesAt _ env M₀).map _ = _
    rw [hidx_ev]
    simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, List.cons.injEq, and_true]
    refine ⟨rfl, rfl, ?_⟩; dsimp only [cid, t, qn] at *; split_ifs at * <;> omega
  · -- qn=1
    obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
      ⟨_, List.mem_of_getElem? (i := 1) (by rw [summary_eq]; rfl), rfl⟩
    subst hw_eq
    have hgd : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t33) (t6)))) :=
      holdsIn_mk_evalInt_ite (evalInt_and_ite (show evalInt env M₀ t2 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (t % 4 = 0)) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_tidOnly_of_all (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (SymTerm.var Var.tid) (SymTerm.const 3)) (SymTerm.const 0))) (fun u => (if u % 4 = 0 then (1 : ℤ) else 0)) rfl (by rfl) he.htid ht))) (evalInt_pnot_ite (evalInt_setp_ge32 (evalInt_tidOnly_of_all t33 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.h_t6 (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega)))) (by dsimp only [cid, t, qn] at *; split_ifs at * <;> omega)
    have hidx_ev := eval_lse_emn_indices F b bf he hcz ht S (evalInt_of_evalMod64_eq W.hm_t34 (by omega : ((((8 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ)) (by omega) (by omega)) (evalInt_of_evalMod64_eq W.hm_t34 (by omega : ((((8 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ)) (by omega) (by omega)) (by omega : ((t / 32) * 16 + (t % 32) / 4 + 8) < 128)
    refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_lse hw_cz hw_cy hw_cx hw_th_nm, hgrid, rfl, hgd, by simp [runPos], ?_⟩
    change (ViewElem.indicesAt _ env M₀).map _ = _
    rw [hidx_ev]
    simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, List.cons.injEq, and_true]
    refine ⟨rfl, rfl, ?_⟩; dsimp only [cid, t, qn] at *; split_ifs at * <;> omega
  · -- qn=2
    obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
      ⟨_, List.mem_of_getElem? (i := 2) (by rw [summary_eq]; rfl), rfl⟩
    subst hw_eq
    have hgd : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t36) (t6)))) :=
      holdsIn_mk_evalInt_ite (evalInt_and_ite (show evalInt env M₀ t2 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (t % 4 = 0)) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_tidOnly_of_all (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (SymTerm.var Var.tid) (SymTerm.const 3)) (SymTerm.const 0))) (fun u => (if u % 4 = 0 then (1 : ℤ) else 0)) rfl (by rfl) he.htid ht))) (evalInt_pnot_ite (evalInt_setp_ge32 (evalInt_tidOnly_of_all t36 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.h_t6 (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega)))) (by dsimp only [cid, t, qn] at *; split_ifs at * <;> omega)
    have hidx_ev := eval_lse_emn_indices F b bf he hcz ht S (evalInt_of_evalMod64_eq W.hm_t37 (by omega : ((((64 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 64) : ℕ) : ℤ)) (by omega) (by omega)) (evalInt_of_evalMod64_eq W.hm_t37 (by omega : ((((64 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 64) : ℕ) : ℤ)) (by omega) (by omega)) (by omega : ((t / 32) * 16 + (t % 32) / 4 + 64) < 128)
    refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_lse hw_cz hw_cy hw_cx hw_th_nm, hgrid, rfl, hgd, by simp [runPos], ?_⟩
    change (ViewElem.indicesAt _ env M₀).map _ = _
    rw [hidx_ev]
    simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, List.cons.injEq, and_true]
    refine ⟨rfl, rfl, ?_⟩; dsimp only [cid, t, qn] at *; split_ifs at * <;> omega
  · -- qn=3
    obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
      ⟨_, List.mem_of_getElem? (i := 3) (by rw [summary_eq]; rfl), rfl⟩
    subst hw_eq
    have hgd : HoldsIn env M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t39) (t6)))) :=
      holdsIn_mk_evalInt_ite (evalInt_and_ite (show evalInt env M₀ t2 = some (if ((128 * (cid.x : ℤ) < (sz.seqlen_q b : ℤ)) ∧ (t % 4 = 0)) then 1 else 0) from (evalInt_and_ite S.h_t1 (evalInt_tidOnly_of_all (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (SymTerm.var Var.tid) (SymTerm.const 3)) (SymTerm.const 0))) (fun u => (if u % 4 = 0 then (1 : ℤ) else 0)) rfl (by rfl) he.htid ht))) (evalInt_pnot_ite (evalInt_setp_ge32 (evalInt_tidOnly_of_all t39 (fun u => (((u / 32) * 16 + (u % 32) / 4 + 72 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.h_t6 (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega) (by have := F.h_p180 b.pos; have := bf.hq_le; have := bf.hlk_cap; have := F.h_d.1; omega)))) (by dsimp only [cid, t, qn] at *; split_ifs at * <;> omega)
    have hidx_ev := eval_lse_emn_indices F b bf he hcz ht S (evalInt_of_evalMod64_eq W.hm_t40 (by omega : ((((72 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 72) : ℕ) : ℤ)) (by omega) (by omega)) (evalInt_of_evalMod64_eq W.hm_t40 (by omega : ((((72 : ℤ) + (128 * (cid.x : ℤ))) + (((t % 32) / 4 : ℕ) : ℤ)) + (((t / 32) * 16 : ℕ) : ℤ)) = ((128 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 72) : ℕ) : ℤ)) (by omega) (by omega)) (by omega : ((t / 32) * 16 + (t % 32) / 4 + 72) < 128)
    refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_lse hw_cz hw_cy hw_cx hw_th_nm, hgrid, rfl, hgd, by simp [runPos], ?_⟩
    change (ViewElem.indicesAt _ env M₀).map _ = _
    rw [hidx_ev]
    simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, List.cons.injEq, and_true]
    refine ⟨rfl, rfl, ?_⟩; dsimp only [cid, t, qn] at *; split_ifs at * <;> omega

/-- Unconditional `ElementsWritten` (`summary.ElementsWritten`). -/
theorem elements_written : summary.ElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k _ L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
  rcases k with _ | _ | k
  · exact o_elements_written L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
  · exact lse_elements_written L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
  · dsimp only [MemSpec.of, memSpec, flash_fwd_kernel_spec] at hlay
    injection hlay with hl'; subst hl'; nomatch hview

/-- Full Structural Correctness Bundle under `Safe3162`. -/
theorem all_structural_under_safe :
    summary.AllStructuralUnder (memSpec (𝕜 := 𝕜)) Safe3162 where
  view_forms := view_forms
  output_places := fun L M₀ M₁ sz s i cuts _ => output_places L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => cuts_hold L M₀ sz s i cuts
  writes_land := writes_land_under_safe
  read_events_land := fun L M₀ sz s i cuts _ => read_events_land L M₀ sz s i cuts
  one_writer := fun L M₀ sz s i cuts _ => one_writer L M₀ sz s i cuts
  elements_written := fun k hk L M₀ sz s i cuts _ => elements_written k hk L M₀ sz s i cuts

end StructuralProofs

/-! ## 11. Concrete Upstream Bug #3162 Disproof (`not_writes_land_issue3162`) -/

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
  unfold MemRead.load MemRead.cellAt?; rw [Mem.memRead_rd, h]; simp

private theorem intAt?_of_rd_int {m : Mem ℝ} {a : Addr} {w : Width} {z : ℤ}
    (h : m.rd a = some ⟨w, .int z⟩) :
    MemRead.load m a w = some (.int z) ∧ MemRead.intAt? m a w = some z := by
  have hl := load_of_rd_some h; exact ⟨hl, by simp [MemRead.intAt?, hl]⟩

private noncomputable def writeParams : List (Addr × Cell ℝ) → Mem ℝ
  | [] => Mem.empty
  | (a, c) :: rest => (writeParams rest).wr a (some c)

private theorem rd_writeParams_lookup : ∀ (l : List (Addr × Cell ℝ)) (a : Addr),
    (writeParams l).rd a = l.lookup a
  | [], a => Mem.rd_empty a
  | (b, c) :: rest, a => by
    dsimp only [writeParams, List.lookup]
    by_cases h : (a == b) = true
    · have hab : b = a := (beq_iff_eq.mp h).symm
      subst hab; rw [h, Mem.rd_wr_eq]
    · have hf : (a == b) = false := Bool.eq_false_iff.mpr h
      have hne : b ≠ a := fun heq => h (beq_iff_eq.mpr heq.symm)
      rw [hf, Mem.rd_wr_ne _ _ hne, rd_writeParams_lookup rest a]

private noncomputable def paramList3162 : List (Addr × Cell ℝ) := [
  (0,   ⟨.w64, .int 4096⟩),
  (8,   ⟨.w64, .int 4096⟩),
  (16,  ⟨.w64, .int 4096⟩),
  (24,  ⟨.w64, .int 0⟩),
  (32,  ⟨.w64, .int 0⟩),
  (40,  ⟨.w64, .int 0⟩),
  (48,  ⟨.w64, .int 0⟩),
  (56,  ⟨.w64, .int 0⟩),
  (64,  ⟨.w64, .int 0⟩),
  (72,  ⟨.w64, .int 0⟩),
  (80,  ⟨.w64, .int 0⟩),
  (88,  ⟨.w64, .int 0⟩),
  (96,  ⟨.w32, .int 32768⟩),
  (100, ⟨.w32, .int 32768⟩),
  (104, ⟨.w32, .int 1⟩),
  (112, ⟨.w64, .int 16384⟩),
  (120, ⟨.w64, .int 0⟩),
  (128, ⟨.w64, .int 0⟩),
  (136, ⟨.w64, .int 0⟩),
  (144, ⟨.w64, .int 0⟩),
  (152, ⟨.w64, .int 0⟩),
  (160, ⟨.w64, .int 32768⟩),
  (168, ⟨.w64, .int 0⟩),
  (176, ⟨.w32, .int 2⟩),
  (180, ⟨.w32, .int 65536⟩),
  (184, ⟨.w32, .int 64⟩),
  (188, ⟨.w32, .int 0⟩),
  (192, ⟨.w32, .int 128⟩),
  (196, ⟨.w32, .int 65536⟩),
  (200, ⟨.w32, .int 128⟩),
  (204, ⟨.w32, .int 128⟩),
  (208, ⟨.w32, .int 0⟩),
  (212, ⟨.w32, .int 131072⟩),
  (216, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (220, ⟨.w32, .num .fp32 (((1 : ℝ) / Spec.Transcendental.log (2 : ℝ) : ℝ) : ExtReal ℝ)⟩),
  (224, ⟨.w64, .int 0⟩),
  (232, ⟨.w64, .int 0⟩),
  (240, ⟨.w64, .int 0⟩),
  (248, ⟨.w64, .int 0⟩),
  (256, ⟨.w64, .int 0⟩),
  (264, ⟨.w64, .int 0⟩),
  (272, ⟨.w64, .int 0⟩),
  (328, ⟨.w64, .int 0⟩),
  (336, ⟨.w64, .int 0⟩),
  (344, ⟨.w64, .int 0⟩),
  (352, ⟨.w64, .int 0⟩),
  (368, ⟨.w32, .int 64⟩),
  (372, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (376, ⟨.w8,  .int 255⟩),
  (380, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (384, ⟨.w32, .num .fp32 ((1 : ℝ) : ExtReal ℝ)⟩),
  (388, ⟨.w32, .int 4294967295⟩),
  (392, ⟨.w32, .int 4294967295⟩),
  (396, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
  (432, ⟨.w64, .int 8192⟩),
  (440, ⟨.w8,  .int 1⟩),
  (441, ⟨.w8,  .int 0⟩),
  (442, ⟨.w8,  .int 1⟩),
  (443, ⟨.w8,  .int 0⟩),
  (444, ⟨.w32, .int 1⟩),
  (448, ⟨.w64, .int 0⟩),
  (456, ⟨.w64, .int 0⟩),
  (464, ⟨.w8,  .int 0⟩),
  (465, ⟨.w8,  .int 0⟩)
]

private noncomputable def paramMem3162 : Mem ℝ := writeParams paramList3162

private theorem rd_paramMem3162 (a : Addr) : paramMem3162.rd a = paramList3162.lookup a :=
  rd_writeParams_lookup paramList3162 a

private noncomputable def L3162 : Launch ℝ := {
  param := paramMem3162
  nctaid := ⟨512, 2, 32768⟩
  ntid := some ⟨128, 1, 1⟩
}

private noncomputable def M3162 : Mem ℝ :=
  writeRange Mem.empty 4096 2 ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ 128

private def sz3162 : Sizes := {
  B := 2, Hk := 32768, G := 1, D := 128,
  seqlen_q := fun _ => 65536,
  seqlen_k := fun _ => 64
}

private def s3162 : (memSpec (𝕜 := ℝ)).State sz3162 := ()

private noncomputable def i3162 : (memSpec (𝕜 := ℝ)).In sz3162 := {
  q := fun _ _ _ _ => 0
  k := fun _ _ _ _ => 0
  v := fun _ _ _ _ => 0
  scale_softmax := 1
  window_size_left := -1
  window_size_right := -1
  softcap := 0
  alibi_slopes := none
}

private theorem memIntFits_M3162 : MemIntFits M3162 := by
  intro a w z hload
  have hrd_num : ∀ (b : Addr) (c : Cell ℝ), M3162.rd b = some c →
      c = ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ := by
    intro b c hc
    unfold M3162 at hc
    rcases rd_writeRange_cases Mem.empty 4096 2 _ 128 b with h | h
    · rw [h] at hc; exact Option.some.inj hc.symm
    · rw [h, Mem.rd_empty] at hc; nomatch hc
  unfold MemRead.load at hload
  have hor_split : ∀ {o1 o2 : Option (Val ℝ)}, (o1 <|> o2) = some (.int z) → o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases hrd : M3162.rd a with
    | none => simp [hrd] at h1
    | some c => obtain rfl := hrd_num a c hrd; simp [hrd] at h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2; simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2; cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? M3162 a hw' <;> simp only [hlo, Option.bind_some, Option.bind_none, reduceCtorEq] at h3
          cases hhi : MemRead.cellAt? M3162 (a + hw'.bytes) hw' <;> simp [hhi] at h3
      · rcases hor_split h45 with h4 | h5
        · obtain ⟨_, ⟨d, cw⟩, _, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp h4
          have hmem_w : (d, cw) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : ∃ d', d = d' + 1 := by
            cases w <;> simp only [Width.wider, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_w <;>
              rcases hmem_w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
          obtain ⟨d', rfl⟩ := hd_pos
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn; rw [Mem.memRead_rd] at hfn
          cases hrd : M3162.rd (a - a % cw.bytes) with
          | none => simp [hrd] at hfn
          | some c => obtain rfl := hrd_num _ c hrd; by_cases hcw : Width.w16 = cw <;> simp [hrd, hcw, Val.partAt, Val.intSliceAt] at hfn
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
            cases hp1 : (MemRead.cellAt? M3162 a hw' <|> MemRead.loadParts M3162 3 a hw') <;>
              simp only [hp1, Option.bind_some, Option.bind_none, reduceCtorEq] at h5
            cases hp2 : (MemRead.cellAt? M3162 (a + hw'.bytes) hw' <|> MemRead.loadParts M3162 3 (a + hw'.bytes) hw') <;>
              simp [hp2] at h5

private theorem rd_param3162 (off : Addr) (w : Width) (v : Val ℝ)
    (h : paramMem3162.rd off = some ⟨w, v⟩) : MemRead.load L3162.param off w = some v :=
  load_of_rd_some h

private theorem launchFits_L3162 : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3162 := by
  have mkp : ∀ {off : Nat} {w : Width} {z : ℤ},
      paramList3162.lookup off = some ⟨w, .int z⟩ → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L3162 off w ∧ 0 ≤ paramInt L3162 off w ∧ paramInt L3162 off w < 2 ^ w.bits := by
    intro off w z hl hz0 hz1
    have hi := (intAt?_of_rd_int ((rd_paramMem3162 off).trans hl)).2
    exact ⟨by simp [ParamFits, L3162, hi],
      by simp [paramInt, L3162, Mem.intAt?, hi, hz0],
      by simp [paramInt, L3162, Mem.intAt?, hi, hz1]⟩
  refine ⟨rfl, by rw [summary_ntid]; rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  rw [summary_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (
    exact Or.inl (mkp rfl (by decide) (by decide))
  )

set_option maxHeartbeats 16000000 in
private theorem pre_3162 :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3162) params binding L3162).pre s3162 i3162 M3162 := by
  have mki : ∀ (off : Nat) (w : Width) (z : ℤ),
      paramList3162.lookup off = some ⟨w, .int z⟩ → MemRead.intAt? paramMem3162 off w = some z :=
    fun off _ _ hl => (intAt?_of_rd_int ((rd_paramMem3162 off).trans hl)).2
  have mkf : ∀ (off : Nat) (v : ℝ),
      paramList3162.lookup off = some ⟨.w32, .num .fp32 ((v : ℝ) : ExtReal ℝ)⟩ →
      MemRead.load paramMem3162 off .w32 = some (.num .fp32 ((v : ℝ) : ExtReal ℝ)) :=
    fun off _ hl => load_of_rd_some ((rd_paramMem3162 off).trans hl)
  have i0   := mki 0   .w64 4096   rfl
  have i8   := mki 8   .w64 4096   rfl
  have i16  := mki 16  .w64 4096   rfl
  have i24  := mki 24  .w64 0      rfl
  have i32  := mki 32  .w64 0      rfl
  have i40  := mki 40  .w64 0      rfl
  have i48  := mki 48  .w64 0      rfl
  have i56  := mki 56  .w64 0      rfl
  have i64  := mki 64  .w64 0      rfl
  have i72  := mki 72  .w64 0      rfl
  have i80  := mki 80  .w64 0      rfl
  have i88  := mki 88  .w64 0      rfl
  have i96  := mki 96  .w32 32768  rfl
  have i100 := mki 100 .w32 32768  rfl
  have i104 := mki 104 .w32 1      rfl
  have i112 := mki 112 .w64 16384  rfl
  have i120 := mki 120 .w64 0      rfl
  have i128 := mki 128 .w64 0      rfl
  have i136 := mki 136 .w64 0      rfl
  have i144 := mki 144 .w64 0      rfl
  have i152 := mki 152 .w64 0      rfl
  have i160 := mki 160 .w64 32768  rfl
  have i168 := mki 168 .w64 0      rfl
  have i176 := mki 176 .w32 2      rfl
  have i180 := mki 180 .w32 65536  rfl
  have i184 := mki 184 .w32 64     rfl
  have i188 := mki 188 .w32 0      rfl
  have i192 := mki 192 .w32 128    rfl
  have i196 := mki 196 .w32 65536  rfl
  have i200 := mki 200 .w32 128    rfl
  have i204 := mki 204 .w32 128    rfl
  have i208 := mki 208 .w32 0      rfl
  have i212 := mki 212 .w32 131072 rfl
  have i224 := mki 224 .w64 0      rfl
  have i232 := mki 232 .w64 0      rfl
  have i240 := mki 240 .w64 0      rfl
  have i248 := mki 248 .w64 0      rfl
  have i256 := mki 256 .w64 0      rfl
  have i264 := mki 264 .w64 0      rfl
  have i272 := mki 272 .w64 0      rfl
  have i328 := mki 328 .w64 0      rfl
  have i336 := mki 336 .w64 0      rfl
  have i344 := mki 344 .w64 0      rfl
  have i352 := mki 352 .w64 0      rfl
  have i368 := mki 368 .w32 64     rfl
  have i376 := mki 376 .w8  255    rfl
  have i388 := mki 388 .w32 4294967295 rfl
  have i392 := mki 392 .w32 4294967295 rfl
  have i432 := mki 432 .w64 8192   rfl
  have i440 := mki 440 .w8  1      rfl
  have i441 := mki 441 .w8  0      rfl
  have i442 := mki 442 .w8  1      rfl
  have i443 := mki 443 .w8  0      rfl
  have i444 := mki 444 .w32 1      rfl
  have i448 := mki 448 .w64 0      rfl
  have i456 := mki 456 .w64 0      rfl
  have i464 := mki 464 .w8  0      rfl
  have i465 := mki 465 .w8  0      rfl
  have f216 := mkf 216 1   rfl
  have f220 := mkf 220 ((1 : ℝ) / Spec.Transcendental.log (2 : ℝ)) rfl
  have f372 := mkf 372 1   rfl
  have f380 := mkf 380 1   rfl
  have f384 := mkf 384 1   rfl
  have f396 := mkf 396 0   rfl
  have hM_load : ∀ k < 128, MemRead.load M3162 (4096 + k * 2) .w16 = some (.num .bf16 ((0 : ℝ) : ExtReal ℝ)) :=
    fun k hk => load_of_rd_some (rd_writeRange_hit Mem.empty 4096 2 _ (by decide) 128 k hk)
  have deref_bf16 : ∀ {e : Layout.Expr} {p : ℤ} {k : Nat},
      eval binding params L3162 M3162 e = some (.pointer p (.float .bf16)) →
      k < 128 → p = 4096 + (k : ℤ) * 2 →
      SrcValue.Same (M3162[eval binding params L3162 M3162 e]) (some (.real ((0 : ℝ) : ExtReal ℝ))) := by
    intro e p k hev hk hp; subst hp
    have hpos_a : ¬ (4096 + (k : ℤ) * 2 < 0) := by omega
    have haddr_eq : (4096 + (k : ℤ) * 2).toNat = 4096 + k * 2 := by omega
    change SrcValue.Same (deref M3162 (eval binding params L3162 M3162 e)) _
    rw [hev]
    simp [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, Numerics.FloatFormat.regWidth?,
      Numerics.FloatFormat.bf16, SrcType.decode, hpos_a, haddr_eq, hM_load k hk, SrcValue.Same]
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_kernel_spec,
    Spec.Lowering.lower, sz3162, s3162, i3162, L3162]
  refine ⟨⟨fun _ _ _ _ => by unfold sigmaRange; norm_num,
           fun _ _ _ _ => by unfold sigmaRange; norm_num,
           fun _ _ _ _ => by unfold sigmaRange; norm_num,
           ⟨by norm_num, by norm_num⟩,
           ⟨by norm_num, by norm_num⟩, Or.inl rfl,
           (fun _ ha => by cases ha),
           (fun _ => by decide)⟩, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- q
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨b_v, i_v, h_v, ⟨d_v, hd_lt⟩, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
    exact deref_bf16 (k := d_v)
      (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162,
            signedBits, i0, i224, i24, i48, i72])
      hd_lt (by push_cast; ring)
  · -- k
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨b_v, j_v, g_v, ⟨d_v, hd_lt⟩, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
    exact deref_bf16 (k := d_v)
      (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162,
            signedBits, i8, i232, i240, i32, i56, i80])
      hd_lt (by push_cast; ring)
  · -- v
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨b_v, j_v, g_v, ⟨d_v, hd_lt⟩, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα]
    simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
    exact deref_bf16 (k := d_v)
      (by lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162,
            signedBits, i16, i232, i240, i40, i64, i88])
      hd_lt (by push_cast; ring)
  · simp only [← and_assoc]
    refine ⟨?_, ?_⟩
    · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3162, signedBits, SrcType.decode,
        i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104,
        i112, i120, i128, i136, i144, i152, i160, i168, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212,
        i224, i232, i240, i248, i256, i264, i272, i328, i336, i344, i352, i368, i376, i388, i392,
        i432, i440, i441, i442, i443, i444, i448, i456, i464, i465,
        f216, f220, f372, f380, f384, f396]
      repeat' apply And.intro
      all_goals (
        try norm_num
        try decide
      )
    · -- alibi_slopes.entries (none)
      have hsrc_none : srcValue (𝕜 := ℝ) (none : Option ℝ) = none :=
        (dite_eq_left_of_eq_true (eq_self _)).trans rfl
      have habs_none : absent (𝕜 := ℝ) (none : Option ℝ) = true := by
        unfold absent; rw [hsrc_none]; rfl
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨b_v, h_v, ⟨⟩⟩
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
        Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα,
        Option.entries, Spec.HasEntries.entriesOf, Option.map, id]
      simp only [cast_eq, habs_none, hsrc_none, ↓reduceIte,
        Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.SrcValue.same_none]

private abbrev cuts3162 : CutVal := zeroCutVal

private theorem cutVal_3162 : summary.CutValSatisfies L3162 M3162 cuts3162 :=
  summary.cutValSatisfies_of_nil (by rw [summary_eq])

private def env3162Params : List (Nat × Width × ℤ) := [
  (96,  .w32, 32768),
  (160, .w64, 32768),
  (176, .w32, 2),
  (180, .w32, 65536),
  (184, .w32, 64),
  (188, .w32, 0),
  (192, .w32, 128),
  (212, .w32, 131072),
  (224, .w64, 0),
  (232, .w64, 0),
  (240, .w64, 0),
  (248, .w64, 0),
  (264, .w64, 0),
  (442, .w8,  1),
  (464, .w8,  0),
  (465, .w8,  0)
]

private def env3162Int : Var → Option ℤ
  | .tid => some 0
  | .sreg .ctaidX => some 0
  | .sreg .ctaidY => some 1
  | .sreg .ctaidZ => some 0
  | .param off w => (env3162Params.find? (fun p => p.1 == off && p.2.1 == w)).map (·.2.2)
  | _ => none

private theorem env3162Int_agrees :
    ∀ (v : Var) (z : ℤ), env3162Int v = some z →
      (cutIterEnv cuts3162 L3162 ⟨0, 1, 0⟩ 0 none 0) v = some (.int z) := by
  intro v z hv
  cases v with
  | tid => simp [env3162Int] at hv; subst hv; rfl
  | sreg r =>
    cases r <;> simp [env3162Int] at hv <;> subst hv <;> rfl
  | param off w =>
    dsimp only [env3162Int] at hv
    obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp hv
    have hmem := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
    obtain ⟨rfl, rfl⟩ := hbeq
    simp only [env3162Params, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact load_of_rd_some ((rd_paramMem3162 _).trans rfl)
  | _ => simp [env3162Int] at hv

private theorem evalInt_3162 {u : SymTerm} {z : ℤ}
    (hev : u.eval env3162Int = some z) :
    evalInt (cutIterEnv cuts3162 L3162 ⟨0, 1, 0⟩ 0 none 0) M3162 u = some z := by
  have hv := SymTerm.evalVal_of_eval M3162 env3162Int_agrees
    (fun _ _ _ hc => by simp [env3162Int] at hc) u hev
  simp [evalInt, hv]

set_option maxHeartbeats 16000000 in
/-- Disproof of unconditional `summary.WritesLand` over `ℝ` due to upstream Issue #3162:
for `B = 2, H = 32768, seqlen_q = 65536, seqlen_k = 64`, thread `tid = 0` in CTA `⟨0, 1, 0⟩`
computes `lse_offset = b * h * seqlen_q = 2^31` in signed 32-bit `mad.lo.s32` (`-2^31`), sign-extending
to `-2^31 * 4` bytes instead of `+2^31 * 4` (`18446744065119649792 ≠ 8589967360`). -/
theorem not_writes_land_issue3162 : ¬ summary.WritesLand (memSpec (𝕜 := ℝ)) := by
  intro hWL
  have hS : (memSpec (𝕜 := ℝ)).Specialized L3162 := fun _ hd => nomatch hd
  obtain ⟨wlse, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
    ⟨_, List.mem_of_getElem? (i := 0) (by rw [summary_eq]; rfl), rfl⟩
  have hland := hWL L3162 M3162 sz3162 s3162 i3162 cuts3162 launchFits_L3162 memIntFits_M3162 hS pre_3162 cutVal_3162 wlse hw_mem
  rw [hw_eq] at hland
  have hgrid : InGrid L3162 summary.ntid ⟨0, 1, 0⟩ 0 := by
    rw [summary_ntid]; exact ⟨by decide, by decide, by decide, by decide⟩
  let env := cutIterEnv cuts3162 L3162 ⟨0, 1, 0⟩ 0 none 0
  have hgd_ev : evalInt env M3162 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t5) (t6)))) = some 1 := evalInt_3162 (by rfl)
  have hgd : HoldsIn env M3162 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t5) (t6)))) := by rw [holdsIn_iff_evalInt hgd_ev]
  have hi0 : evalInt env M3162 (t13) = some 1 := evalInt_3162 (by rfl)
  have hi1 : evalInt env M3162 (SymTerm.app3 (Fn3.selp) (t14) (t15) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t19) (t20)))) = some 0 := evalInt_3162 (by rfl)
  have hi2 : evalInt env M3162 (SymTerm.app3 (Fn3.selp) (t14) (t19) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t19) (t20))) = some 0 := evalInt_3162 (by rfl)
  have had_ev : evalInt env M3162 (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t5) (t11)))) (SymTerm.const 2))) = some 18446744065119649792 := evalInt_3162 (by rfl)
  have hidx_ev := indicesAt_3_eq (v := 1) hi0 hi1 hi2
  obtain ⟨layout, hlay, _, _⟩ := view_forms (𝕜 := ℝ) sz3162
  obtain ⟨-, hstep⟩ := hland ⟨0, 1, 0⟩ 0 hgrid
  obtain ⟨view, hv1, f_layout, hfl, idx, hidx, start, hstart, hsp, -, hrun⟩ := hstep 0 rfl hgd layout hlay
  rw [hidx_ev, Option.some.injEq] at hidx; subst hidx
  rw [had_ev, Option.some.injEq] at hstart; subst hstart
  rcases hrun with hrun | ⟨hbuf, -⟩
  · have F := launch_pre_facts launchFits_L3162 memIntFits_M3162 pre_3162
    obtain ⟨view', hv1', f_layout', hfl', _, heval_e⟩ := eval_lse_out_view F hlay
    rw [hv1, Option.some.injEq] at hv1'; subst hv1'
    rw [hfl, Option.some.injEq] at hfl'; subst hfl'
    obtain ⟨e_wit, he_wit⟩ := Spec.Shape.InShape.exists_toInts (hrun 0 hsp).1
    obtain ⟨p, _, _, hev_p, _, _, hst_eq, _⟩ := (hrun 0 hsp).2 e_wit he_wit
    have hev_spec := heval_e e_wit 1 0 0 (by simpa [bumpLast] using he_wit)
    have h465_0 : paramInt L3162 465 .w8 = 0 := by
      have hi := (intAt?_of_rd_int ((rd_paramMem3162 465).trans rfl)).2
      simp [paramInt, L3162, Mem.intAt?, hi]
    have h464_0 : paramInt L3162 464 .w8 = 0 := by
      have hi := (intAt?_of_rd_int ((rd_paramMem3162 464).trans rfl)).2
      simp [paramInt, L3162, Mem.intAt?, hi]
    have h160_v : paramInt L3162 160 .w64 = 32768 := by
      have hi := (intAt?_of_rd_int ((rd_paramMem3162 160).trans rfl)).2
      simp [paramInt, L3162, Mem.intAt?, hi]
    have h180_v : paramInt L3162 180 .w32 = 65536 := by
      have hi := (intAt?_of_rd_int ((rd_paramMem3162 180).trans rfl)).2
      simp [paramInt, L3162, Mem.intAt?, hi]
    simp only [h465_0, h464_0, h160_v, h180_v, sz3162, ne_eq, not_true_eq_false, ↓reduceIte] at hev_spec
    change eval (memSpec (𝕜 := ℝ)).binding (memSpec (𝕜 := ℝ)).params L3162 M3162 (view.var[e_wit] + f_layout[e_wit]) = _ at hev_spec
    have hp_some := hev_p.symm.trans hev_spec
    injection hp_some with hp_some'
    injection hp_some' with hp_eq _
    rw [hp_eq] at hst_eq
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hst_eq
    revert hst_eq; decide
  · rw [hasBuffer_false_of_output L3162 hlay hv1] at hbuf; exact Bool.noConfusion hbuf

end Issue3162Counterexample

/-! ## 12. Axiom Audit -/

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms output_places
#print axioms read_events_land
#print axioms o_writes_land
#print axioms one_writer
#print axioms writes_land_under_safe
#print axioms o_elements_written
#print axioms lse_elements_written
#print axioms elements_written
#print axioms all_structural_under_safe
#print axioms not_writes_land_issue3162

end FA_2.flash_fwd_kernel.sm100_ee82cff400.Structural