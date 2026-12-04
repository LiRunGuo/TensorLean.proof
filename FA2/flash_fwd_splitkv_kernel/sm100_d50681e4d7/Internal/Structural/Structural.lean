import FA2.flash_fwd_splitkv_kernel.sm100_d50681e4d7.Internal.Structural.Summary
import Reconstruct.SummaryTactic

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for `flash_fwd_splitkv_kernel`
(`sm100_d50681e4d7`, `sm100`, `Split = false, Append_KV = false, Is_even_MN = true, Is_even_K = true`). -/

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
open _ZN5flash24flash_fwd_splitkv_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_splitkv_kernel_spec)

namespace FA_2.flash_fwd_splitkv_kernel.sm100_d50681e4d7.Structural

/-! ## 1. Shared `SymTerm` DAG Definitions & Kernel-Checked `summary` Unfolding -/

private def t0 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6)
private def t1 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (t0))
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 184 (Width.w32))) (SymTerm.const 127)
private def t3 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (SymTerm.const 0)
private def t4 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (SymTerm.const 0)
private def t5 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4)
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (t5)
private def t7 : SymTerm := SymTerm.app3 (Fn3.selp) (t4) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t6))
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (t5)
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t3) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 184 (Width.w32))) (t7)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 264 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.var (Var.param 188 (Width.w32))))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t8)) (t7))) (SymTerm.const 127)
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 31)) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 31)) (SymTerm.const 25))) (SymTerm.const 7))
private def t11 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 0)
private def t12 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (t11)
private def t13 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)) (SymTerm.const 0)))
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)) (SymTerm.const 48)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)) (SymTerm.const 7)
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t14) (t15)
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (t0)
private def t18 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t16)) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))) (SymTerm.const 0)) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 212 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidZ))))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t18) (SymTerm.var (Var.param 180 (Width.w32))))) (t0)))) (SymTerm.const 2))
private def t20 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t21 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 64)
private def t23 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t14)
private def t24 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t15)
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)) (SymTerm.const 4)
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4)
private def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 4)
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.const 256)
private def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.const 256)
private def t30 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t29) (SymTerm.const 2)
private def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.const 7)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t29) (SymTerm.const 6)) (SymTerm.const 3)) (SymTerm.const 5))) (SymTerm.const 0)
private def t32 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.const 128)
private def t33 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t29) (SymTerm.const 4)) (SymTerm.const 0)
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t29) (SymTerm.const 32)) (SymTerm.const 2)
private def t35 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t0)
private def t36 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)) (SymTerm.const 56))
private def t37 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t38 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t39 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)
private def t40 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t39)
private def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t35)) (t36)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (t37))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (t38))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t40))
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t41) (t41))
private def t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t35) (t40)
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 128)
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 2)) (SymTerm.const 2)
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 2)) (SymTerm.const 2)
private def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.outIndex 4)) (SymTerm.const 4)) (SymTerm.const (-2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 4)) (SymTerm.const 2))
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 128)
private def t50 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t49) (SymTerm.const 1)) (SymTerm.const 15)) (SymTerm.const 3)
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t50)) (SymTerm.const 0)
private def t52 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t51) (SymTerm.const 128)
private def t53 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t49) (SymTerm.const 2)) (SymTerm.const 0)
private def t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t49) (SymTerm.const 32)) (SymTerm.const 4)
private def t55 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.const 0)
private def t56 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t51) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t42) (SymTerm.const 8)
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t36)
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.const 8)
private def t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t59) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t50)) (SymTerm.const 0)
private def t61 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t60) (SymTerm.const 128)
private def t62 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t59) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t60) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t42) (SymTerm.const 128)
private def t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t36)
private def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.const 128)
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t65) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t50)) (SymTerm.const 0)
private def t67 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.const 128)
private def t68 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t65) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t66) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t63) (SymTerm.const 8)
private def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 68) (t36)
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.const 136)
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t71) (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) (t50)) (SymTerm.const 0)
private def t73 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t72) (SymTerm.const 128)
private def t74 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t71) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t72) (SymTerm.const 3)) (SymTerm.const 56))) (SymTerm.const 2))
private def t75 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (SymTerm.const 5)
private def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t42) (t75)
private def t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t35)) (t40)
private def t78 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.const 1)
private def t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t76) (SymTerm.const 8)
private def t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t76) (SymTerm.const 128)
private def t81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t80) (SymTerm.const 8)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t76) (t75)
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t35)) (t40)
private def t84 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.const 2)
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t82) (SymTerm.const 8)
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t82) (SymTerm.const 128)
private def t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t86) (SymTerm.const 8)
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t82) (t75)
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t35)) (t40)
private def t90 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.const 3)
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t88) (SymTerm.const 8)
private def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t88) (SymTerm.const 128)
private def t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t92) (SymTerm.const 8)
private def t94 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (SymTerm.app1 (Fn1.pnot) (t11))
private def t95 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7)) (SymTerm.const 0)
private def t96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t40) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t18) (SymTerm.var (Var.param 180 (Width.w32))) (t0)))) (SymTerm.const 2))
private def t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.const 15)) (SymTerm.const 3))) (SymTerm.const 0)
private def t98 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t97) (SymTerm.const 128)
private def t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t29) (SymTerm.const 64)) (SymTerm.const 4)
private def t100 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 344 (Width.w64))) (SymTerm.const 0)
private def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 344 (Width.w64))) (t5)
private def t102 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 352 (Width.w64))) (SymTerm.const 0)
private def t103 : SymTerm := SymTerm.app1 (Fn1.pnot) (t102)
private def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 352 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 360 (Width.w64))) (t37)) (SymTerm.const 2))
private def t105 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t10) (SymTerm.const 7)
private def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t105) (SymTerm.const 4294967168)
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t106) (SymTerm.var (Var.param 368 (Width.w32)))
private def t108 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t107) (SymTerm.const 4)
private def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t104) (t108)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 128)
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (t110) (t110)
private def t112 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t111) (SymTerm.const 7)
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t112) (SymTerm.const 4294967168)
private def t114 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t113) (SymTerm.var (Var.param 368 (Width.w32))))
private def t115 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t37)) (t36)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 72 (Width.w64))) (t38))
private def t116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 64)) (t40)) (SymTerm.var (Var.param 48 (Width.w64)))
private def t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t115) (t116)
private def t118 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t117) (t117))
private def t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 64)
private def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t119) (t40)
private def t121 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.const 4)
private def t122 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t116) (t121)
private def t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t115) (t122)
private def t124 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t123) (t123))
private def t125 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t119)) (t40)
private def t126 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t122) (t121)
private def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t115) (t126)
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t127) (t127))
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t119)) (t40)
private def t130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t115) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t126) (t121))
private def t131 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t130) (t130))
private def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t119)) (t40)
private def t133 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app3 (Fn3.selp) (t100) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t101)))
private def t134 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t7)
private def t135 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t106)
private def t136 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.var (Var.param 104 (Width.w32)))
private def t137 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t136)
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (t137)
private def t139 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t106) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t107) (SymTerm.var (Var.param 368 (Width.w32)))))
private def t140 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t109))
private def t141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t102) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t133)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t134))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t135))) (t138)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t139)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t140))) (t138))) (t36)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t40))
private def t142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t141) (t141))
private def t143 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t102) (t100)
private def t144 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (t20) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t145 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t113)
private def t146 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t103) (t100)
private def t147 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 368 (Width.w32)))
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t114) (t147)
private def t149 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (t113) (SymTerm.var (Var.param 368 (Width.w32))))
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t111)) (SymTerm.const 128)
private def t151 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t145) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t148) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t149) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-128)) (t150)) (t40)))
private def t152 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t136)
private def t153 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.const 5)
private def t154 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t142) (t153)
private def t155 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t148) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t149)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-112)) (t150)) (t40)))
private def t156 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t154) (t153)
private def t157 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t148) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t149)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-96)) (t150)) (t40)))
private def t158 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t156) (t153)
private def t159 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t148) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t149)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-80)) (t150)) (t40)))
private def t160 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t158) (t153)
private def t161 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t148) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t149)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-64)) (t150)) (t40)))
private def t162 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t160) (t153)
private def t163 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 80) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t148) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 80) (t149)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-48)) (t150)) (t40)))
private def t164 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t162) (t153)
private def t165 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 96) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t148) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 96) (t149)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-32)) (t150)) (t40)))
private def t166 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.const 4)
private def t167 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t166) (t141)) (t166)) (t166)) (t166)) (t166)) (t166)) (t166)
private def t168 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t167) (t167))
private def t169 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 112) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t148) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 112) (t149)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-16)) (t150)) (t40)))
private def t170 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 88 (Width.w64))) (t137)
private def t171 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t102) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t133)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t134))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t135))) (t170)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t139)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t140))) (t170))) (t36)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t40))
private def t172 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t171) (t171))
private def t173 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.const 5)
private def t174 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t172) (t173)
private def t175 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t174) (t173)
private def t176 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t175) (t173)
private def t177 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t176) (t173)
private def t178 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t177) (t173)
private def t179 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t178) (t173)
private def t180 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.const 4)
private def t181 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t180) (t171)) (t180)) (t180)) (t180)) (t180)) (t180)) (t180)
private def t182 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t181) (t181))
private def t183 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 1)))
private def t184 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 352 (Width.w64))) (SymTerm.const 0)
private def t185 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t183) (t184)
private def t186 : SymTerm := SymTerm.app3 (Fn3.selp) (t102) (SymTerm.const 0) (t104)
private def t187 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t105) (SymTerm.const 4294967040)) (SymTerm.var (Var.param 368 (Width.w32)))
private def t188 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t186) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t187) (SymTerm.const 4))
private def t189 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t112) (SymTerm.const 4294967040)) (SymTerm.var (Var.param 368 (Width.w32))))
private def t190 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t186) (t108)
private def t191 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t190)
private def t192 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t188)) (t191)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t107) (t187)) (SymTerm.var (Var.param 368 (Width.w32))) (SymTerm.const 4294967168))))
private def t193 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.const 39))) (SymTerm.const 32)
private def t194 : SymTerm := SymTerm.app3 (Fn3.selp) (t184) (t192) (t193)
private def t195 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t194) (t194)
private def t196 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t142) (t195)
private def t197 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t189) (t147)
private def t198 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 368 (Width.w32)))
private def t199 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t189) (t198)) (SymTerm.const (-1))
private def t200 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t114) (t198)
private def t201 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-256)) (t150)
private def t202 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-128)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t197) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-128)) (t199)) (t149)) (t200)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t201) (t40)))
private def t203 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t154) (t195)
private def t204 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-240)) (t150)
private def t205 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-112)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t197) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-112)) (t199)) (t149)) (t200)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t204) (t40)))
private def t206 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t156) (t195)
private def t207 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-224)) (t150)
private def t208 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-96)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t197) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-96)) (t199)) (t149)) (t200)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t207) (t40)))
private def t209 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t158) (t195)
private def t210 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-208)) (t150)
private def t211 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-80)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t197) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-80)) (t199)) (t149)) (t200)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t210) (t40)))
private def t212 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-192)) (t150)
private def t213 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-64)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t197) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-64)) (t199)) (t149)) (t200)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t212) (t40)))
private def t214 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t195) (SymTerm.const 128)
private def t215 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-176)) (t150)
private def t216 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-48)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t197) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-48)) (t199)) (t149)) (t200)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t215) (t40)))
private def t217 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-160)) (t150)
private def t218 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-32)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t197) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-32)) (t199)) (t149)) (t200)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t217) (t40)))
private def t219 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-144)) (t150)
private def t220 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-16)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t197) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-16)) (t199)) (t149)) (t200)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t219) (t40)))
private def t221 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const (-128))
private def t222 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t106) (t221)
private def t223 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t222) (SymTerm.const 4294967168)) (SymTerm.var (Var.param 368 (Width.w32)))
private def t224 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t186) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t223) (SymTerm.const 4))
private def t225 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 4294967294)) (SymTerm.const 4294967295))
private def t226 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t225) (SymTerm.const 18446744073709551615)
private def t227 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t226) (SymTerm.const 1)
private def t228 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t225) (SymTerm.const 18446744073709551615)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t226) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t225) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t226))) (SymTerm.const (-2147483648)))
private def t229 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t112) (t221)
private def t230 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t229) (SymTerm.const 4294967040)) (SymTerm.var (Var.param 368 (Width.w32))))
private def t231 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t222) (SymTerm.var (Var.param 368 (Width.w32)))
private def t232 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t186) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t231) (SymTerm.const 4))
private def t233 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t113) (t221)
private def t234 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.var (Var.iter 0))) (SymTerm.const (-256))
private def t235 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t232)
private def t236 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t224)
private def t237 : SymTerm := SymTerm.app3 (Fn3.selp) (t184) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t236) (t235)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t231) (t223)) (SymTerm.var (Var.param 368 (Width.w32))) (SymTerm.const 4294967168))))) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.const 39))) (SymTerm.const 32))
private def t238 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t184) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t172) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t231)) (SymTerm.var (Var.param 64 (Width.w64)))) (t198)) (SymTerm.const (-2))) (t234)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t107))) (t198)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t191)) (SymTerm.var (Var.param 40 (Width.w64)))) (SymTerm.const (-2)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t235))) (SymTerm.const 2)))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t172) (t234))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t237) (t237))
private def t239 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const (-128))
private def t240 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t233) (SymTerm.const 4294967168)) (SymTerm.var (Var.param 368 (Width.w32))))
private def t241 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t240) (t147)
private def t242 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t240) (t198)) (SymTerm.const (-1))
private def t243 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-128)) (t239)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t241) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-128)) (t149)) (t239)) (t200)) (t242)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t201) (t239)) (t40)))
private def t244 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t238) (t173)
private def t245 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-112)) (t239)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t241) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-112)) (t149)) (t239)) (t200)) (t242)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t204) (t239)) (t40)))
private def t246 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t244) (t173)
private def t247 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-96)) (t239)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t241) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-96)) (t149)) (t239)) (t200)) (t242)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t207) (t239)) (t40)))
private def t248 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t246) (t173)
private def t249 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-80)) (t239)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t241) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-80)) (t149)) (t239)) (t200)) (t242)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t210) (t239)) (t40)))
private def t250 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t248) (t173)
private def t251 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-64)) (t239)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t241) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-64)) (t149)) (t239)) (t200)) (t242)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t212) (t239)) (t40)))
private def t252 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t250) (t173)
private def t253 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-48)) (t239)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t241) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-48)) (t149)) (t239)) (t200)) (t242)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t215) (t239)) (t40)))
private def t254 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t252) (t173)
private def t255 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-32)) (t239)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t241) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-32)) (t149)) (t239)) (t200)) (t242)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t217) (t239)) (t40)))
private def t256 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t254) (t173)
private def t257 : SymTerm := SymTerm.app3 (Fn3.selp) (t143) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-16)) (t239)) (t145)) (t40)) (SymTerm.app3 (Fn3.selp) (t146) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t241) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-16)) (t149)) (t239)) (t200)) (t242)) (t40))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t219) (t239)) (t40)))
private def t258 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 1) (t10)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1))) (SymTerm.const 1)) (SymTerm.const 0))
private def t259 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t183) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t258) (t184))
private def t260 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t222) (SymTerm.const 4294967040)) (SymTerm.var (Var.param 368 (Width.w32)))
private def t261 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t186) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t260) (SymTerm.const 4))
private def t262 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t183) (t258)
private def t263 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t141) (t192)
private def t264 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.var (Var.param 56 (Width.w64)))) (SymTerm.const (-256))
private def t265 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t106) (SymTerm.const 4294967168)) (SymTerm.var (Var.param 368 (Width.w32)))
private def t266 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t141) (t193)
private def t267 : SymTerm := SymTerm.app3 (Fn3.selp) (t184) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t261)) (t236)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t223) (t260)) (SymTerm.var (Var.param 368 (Width.w32))) (SymTerm.const 4294967168))))) (t193)
private def t268 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t184) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t263) (t263))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t264) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t223))) (t198)) (SymTerm.const (-2)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t265))) (t198)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t236)) (SymTerm.var (Var.param 32 (Width.w64)))) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t186) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t265) (SymTerm.const 4))))) (SymTerm.var (Var.param 32 (Width.w64)))) (SymTerm.const (-2))))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t266) (t266))) (t264))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t267) (t267))
private def t269 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t111)) (SymTerm.const 128)
private def t270 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-384)) (t239)) (t269)) (t40)
private def t271 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t268) (t153)
private def t272 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-368)) (t239)) (t269)) (t40)
private def t273 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t271) (t153)
private def t274 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-352)) (t239)) (t269)) (t40)
private def t275 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t273) (t153)
private def t276 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-336)) (t239)) (t269)) (t40)
private def t277 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t275) (t153)
private def t278 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-320)) (t239)) (t269)) (t40)
private def t279 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t277) (t153)
private def t280 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-304)) (t239)) (t269)) (t40)
private def t281 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t279) (t153)
private def t282 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-288)) (t239)) (t269)) (t40)
private def t283 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t281) (t153)
private def t284 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-272)) (t239)) (t269)) (t40)

private def summaryRec : StructuralSummary :=
  { ntid := 128
    params := [(240, Width.w64), (248, Width.w64), (180, Width.w32), (184, Width.w32), (264, Width.w64), (188, Width.w32), (344, Width.w64), (352, Width.w64), (360, Width.w64), (368, Width.w32), (0, Width.w64), (24, Width.w64), (72, Width.w64), (48, Width.w64), (8, Width.w64), (32, Width.w64), (56, Width.w64), (80, Width.w64), (104, Width.w32), (16, Width.w64), (40, Width.w64), (64, Width.w64), (88, Width.w64), (160, Width.w64), (464, Width.w8), (212, Width.w32), (96, Width.w32), (112, Width.w64), (136, Width.w64), (128, Width.w64), (144, Width.w64), (224, Width.w64), (280, Width.w64), (296, Width.w64), (312, Width.w64), (272, Width.w64), (288, Width.w64), (304, Width.w64), (320, Width.w64), (328, Width.w64), (208, Width.w32), (336, Width.w64), (232, Width.w64), (442, Width.w8), (465, Width.w8), (176, Width.w32)]
    writes := [
  { site := 2871
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t16) (t17)))
    addr := t19
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t20, t21, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (t23)) (t24)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t25), (Var.sreg (SReg.ctaidY), t26), (Var.sreg (SReg.ctaidX), t28)]
    writerThread := t31
    writerInst := []
    writerDomain := [t32, t33, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 0)] },
  { site := 2875
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t16) (SymTerm.const 8)) (t17)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t19) (SymTerm.const 32)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t20, t21, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 8) (t22)) (t23)) (t24)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t25), (Var.sreg (SReg.ctaidY), t26), (Var.sreg (SReg.ctaidX), t28)]
    writerThread := t31
    writerInst := []
    writerDomain := [t32, t33, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 1)] },
  { site := 2890
    guard := t12
    addr := t42
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t43, t36] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t51
    writerInst := []
    writerDomain := [t52, t53, t55, t56] },
  { site := 2890
    guard := t12
    addr := t57
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t43, t58] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t60
    writerInst := []
    writerDomain := [t61, t53, t55, t62] },
  { site := 2891
    guard := t12
    addr := t63
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t43, t64] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t66
    writerInst := []
    writerDomain := [t67, t53, t55, t68] },
  { site := 2891
    guard := t12
    addr := t69
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t43, t70] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t72
    writerInst := []
    writerDomain := [t73, t53, t55, t74] },
  { site := 2894
    guard := t12
    addr := t76
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t77, t36] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t51
    writerInst := []
    writerDomain := [t52, t53, t78, t56] },
  { site := 2894
    guard := t12
    addr := t79
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t77, t58] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t60
    writerInst := []
    writerDomain := [t61, t53, t78, t62] },
  { site := 2895
    guard := t12
    addr := t80
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t77, t64] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t66
    writerInst := []
    writerDomain := [t67, t53, t78, t68] },
  { site := 2895
    guard := t12
    addr := t81
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t77, t70] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t72
    writerInst := []
    writerDomain := [t73, t53, t78, t74] },
  { site := 2897
    guard := t12
    addr := t82
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t83, t36] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t51
    writerInst := []
    writerDomain := [t52, t53, t84, t56] },
  { site := 2897
    guard := t12
    addr := t85
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t83, t58] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t60
    writerInst := []
    writerDomain := [t61, t53, t84, t62] },
  { site := 2898
    guard := t12
    addr := t86
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t83, t64] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t66
    writerInst := []
    writerDomain := [t67, t53, t84, t68] },
  { site := 2898
    guard := t12
    addr := t87
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t83, t70] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t72
    writerInst := []
    writerDomain := [t73, t53, t84, t74] },
  { site := 2900
    guard := t12
    addr := t88
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t89, t36] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t51
    writerInst := []
    writerDomain := [t52, t53, t90, t56] },
  { site := 2900
    guard := t12
    addr := t91
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t89, t58] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t60
    writerInst := []
    writerDomain := [t61, t53, t90, t62] },
  { site := 2901
    guard := t12
    addr := t92
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t89, t64] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t66
    writerInst := []
    writerDomain := [t67, t53, t90, t68] },
  { site := 2901
    guard := t12
    addr := t93
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t89, t70] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t72
    writerInst := []
    writerDomain := [t73, t53, t90, t74] },
  { site := 76
    guard := t94
    addr := t42
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t43, t36] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t51
    writerInst := []
    writerDomain := [t52, t53, t55, t56] },
  { site := 76
    guard := t94
    addr := t57
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t43, t58] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t60
    writerInst := []
    writerDomain := [t61, t53, t55, t62] },
  { site := 77
    guard := t94
    addr := t63
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t43, t64] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t66
    writerInst := []
    writerDomain := [t67, t53, t55, t68] },
  { site := 77
    guard := t94
    addr := t69
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t43, t70] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t72
    writerInst := []
    writerDomain := [t73, t53, t55, t74] },
  { site := 80
    guard := t94
    addr := t76
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t77, t36] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t51
    writerInst := []
    writerDomain := [t52, t53, t78, t56] },
  { site := 80
    guard := t94
    addr := t79
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t77, t58] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t60
    writerInst := []
    writerDomain := [t61, t53, t78, t62] },
  { site := 81
    guard := t94
    addr := t80
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t77, t64] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t66
    writerInst := []
    writerDomain := [t67, t53, t78, t68] },
  { site := 81
    guard := t94
    addr := t81
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t77, t70] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t72
    writerInst := []
    writerDomain := [t73, t53, t78, t74] },
  { site := 83
    guard := t94
    addr := t82
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t83, t36] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t51
    writerInst := []
    writerDomain := [t52, t53, t84, t56] },
  { site := 83
    guard := t94
    addr := t85
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t83, t58] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t60
    writerInst := []
    writerDomain := [t61, t53, t84, t62] },
  { site := 84
    guard := t94
    addr := t86
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t83, t64] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t66
    writerInst := []
    writerDomain := [t67, t53, t84, t68] },
  { site := 84
    guard := t94
    addr := t87
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t83, t70] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t72
    writerInst := []
    writerDomain := [t73, t53, t84, t74] },
  { site := 86
    guard := t94
    addr := t88
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t89, t36] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t51
    writerInst := []
    writerDomain := [t52, t53, t90, t56] },
  { site := 86
    guard := t94
    addr := t91
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t89, t58] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t60
    writerInst := []
    writerDomain := [t61, t53, t90, t62] },
  { site := 87
    guard := t94
    addr := t92
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t89, t64] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t66
    writerInst := []
    writerDomain := [t67, t53, t90, t68] },
  { site := 87
    guard := t94
    addr := t93
    bytes := 8
    span := 4
    elem := { view := 0, indices := [SymTerm.const 0, SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidZ)), t89, t70] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t45), (Var.sreg (SReg.ctaidY), t46), (Var.sreg (SReg.ctaidZ), t47)]
    writerThread := t72
    writerInst := []
    writerDomain := [t73, t53, t90, t74] },
  { site := 98
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t95) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t39) (t17))))
    addr := t96
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t20, t21, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (t40)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t25), (Var.sreg (SReg.ctaidY), t26), (Var.sreg (SReg.ctaidX), t28)]
    writerThread := t97
    writerInst := []
    writerDomain := [t98, t33, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t99) (SymTerm.const 0)] },
  { site := 105
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t95) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t39) (SymTerm.const 16)) (t17))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t96) (SymTerm.const 64)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t20, t21, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t22)) (t40)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t25), (Var.sreg (SReg.ctaidY), t26), (Var.sreg (SReg.ctaidX), t28)]
    writerThread := t97
    writerInst := []
    writerDomain := [t98, t33, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t99) (SymTerm.const 1)] },
  { site := 112
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t95) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t39) (SymTerm.const 32)) (t17))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t96) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t20, t21, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t22)) (t40)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t25), (Var.sreg (SReg.ctaidY), t26), (Var.sreg (SReg.ctaidX), t28)]
    writerThread := t97
    writerInst := []
    writerDomain := [t98, t33, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t99) (SymTerm.const 2)] },
  { site := 119
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t95) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t39) (SymTerm.const 48)) (t17))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t96) (SymTerm.const 192)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t20, t21, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t22)) (t40)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t25), (Var.sreg (SReg.ctaidY), t26), (Var.sreg (SReg.ctaidX), t28)]
    writerThread := t97
    writerInst := []
    writerDomain := [t98, t33, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t99) (SymTerm.const 3)] }
  ]
    reads := [
  { site := 13
    guard := SymTerm.app1 (Fn1.pnot) (t4)
    addr := t6
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 21
    guard := SymTerm.app1 (Fn1.pnot) (t3)
    addr := t8
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 128
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (t100))
    addr := t101
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 147
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (t103)
    addr := t109
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 258
    guard := t12
    addr := t118
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t120, SymTerm.var (Var.sreg (SReg.ctaidZ)), t36] }) 8
    cells := [] },
  { site := 261
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t118) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t120, SymTerm.var (Var.sreg (SReg.ctaidZ)), t64] }) 8
    cells := [] },
  { site := 268
    guard := t12
    addr := t124
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t125, SymTerm.var (Var.sreg (SReg.ctaidZ)), t36] }) 8
    cells := [] },
  { site := 271
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t124) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t125, SymTerm.var (Var.sreg (SReg.ctaidZ)), t64] }) 8
    cells := [] },
  { site := 277
    guard := t12
    addr := t128
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t129, SymTerm.var (Var.sreg (SReg.ctaidZ)), t36] }) 8
    cells := [] },
  { site := 280
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t128) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t129, SymTerm.var (Var.sreg (SReg.ctaidZ)), t64] }) 8
    cells := [] },
  { site := 286
    guard := t12
    addr := t131
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t132, SymTerm.var (Var.sreg (SReg.ctaidZ)), t36] }) 8
    cells := [] },
  { site := 289
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t131) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t132, SymTerm.var (Var.sreg (SReg.ctaidZ)), t64] }) 8
    cells := [] },
  { site := 293
    guard := t12
    addr := t142
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t151, t152, t36] }) 8
    cells := [] },
  { site := 296
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t142) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t151, t152, t64] }) 8
    cells := [] },
  { site := 301
    guard := t12
    addr := t154
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t155, t152, t36] }) 8
    cells := [] },
  { site := 304
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t154) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t155, t152, t64] }) 8
    cells := [] },
  { site := 308
    guard := t12
    addr := t156
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t157, t152, t36] }) 8
    cells := [] },
  { site := 311
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t156) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t157, t152, t64] }) 8
    cells := [] },
  { site := 315
    guard := t12
    addr := t158
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t159, t152, t36] }) 8
    cells := [] },
  { site := 318
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t158) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t159, t152, t64] }) 8
    cells := [] },
  { site := 322
    guard := t12
    addr := t160
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t161, t152, t36] }) 8
    cells := [] },
  { site := 325
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t160) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t161, t152, t64] }) 8
    cells := [] },
  { site := 329
    guard := t12
    addr := t162
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t163, t152, t36] }) 8
    cells := [] },
  { site := 332
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t162) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t163, t152, t64] }) 8
    cells := [] },
  { site := 336
    guard := t12
    addr := t164
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t165, t152, t36] }) 8
    cells := [] },
  { site := 339
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t164) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t165, t152, t64] }) 8
    cells := [] },
  { site := 344
    guard := t12
    addr := t168
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t169, t152, t36] }) 8
    cells := [] },
  { site := 347
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t168) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t169, t152, t64] }) 8
    cells := [] },
  { site := 352
    guard := t12
    addr := t172
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t151, t152, t36] }) 8
    cells := [] },
  { site := 355
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t172) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t151, t152, t64] }) 8
    cells := [] },
  { site := 360
    guard := t12
    addr := t174
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t155, t152, t36] }) 8
    cells := [] },
  { site := 363
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t174) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t155, t152, t64] }) 8
    cells := [] },
  { site := 367
    guard := t12
    addr := t175
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t157, t152, t36] }) 8
    cells := [] },
  { site := 370
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t175) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t157, t152, t64] }) 8
    cells := [] },
  { site := 374
    guard := t12
    addr := t176
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t159, t152, t36] }) 8
    cells := [] },
  { site := 377
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t176) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t159, t152, t64] }) 8
    cells := [] },
  { site := 381
    guard := t12
    addr := t177
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t161, t152, t36] }) 8
    cells := [] },
  { site := 384
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t177) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t161, t152, t64] }) 8
    cells := [] },
  { site := 388
    guard := t12
    addr := t178
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t163, t152, t36] }) 8
    cells := [] },
  { site := 391
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t178) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t163, t152, t64] }) 8
    cells := [] },
  { site := 395
    guard := t12
    addr := t179
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t165, t152, t36] }) 8
    cells := [] },
  { site := 398
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t179) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t165, t152, t64] }) 8
    cells := [] },
  { site := 403
    guard := t12
    addr := t182
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t169, t152, t36] }) 8
    cells := [] },
  { site := 406
    guard := t12
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t182) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 16, indices := [t144, t169, t152, t64] }) 8
    cells := [] },
  { site := 708
    guard := t185
    addr := t188
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 711
    guard := t185
    addr := t190
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 723
    guard := t183
    addr := t196
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t202, t152, t36] }) 8
    cells := [] },
  { site := 726
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t196) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t202, t152, t64] }) 8
    cells := [] },
  { site := 728
    guard := t183
    addr := t203
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t205, t152, t36] }) 8
    cells := [] },
  { site := 730
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t203) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t205, t152, t64] }) 8
    cells := [] },
  { site := 732
    guard := t183
    addr := t206
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t208, t152, t36] }) 8
    cells := [] },
  { site := 734
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t206) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t208, t152, t64] }) 8
    cells := [] },
  { site := 736
    guard := t183
    addr := t209
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t211, t152, t36] }) 8
    cells := [] },
  { site := 738
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t209) (SymTerm.const 128)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t211, t152, t64] }) 8
    cells := [] },
  { site := 740
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t160) (t195)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t213, t152, t36] }) 8
    cells := [] },
  { site := 742
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t160) (t214)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t213, t152, t64] }) 8
    cells := [] },
  { site := 744
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t162) (t195)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t216, t152, t36] }) 8
    cells := [] },
  { site := 746
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t162) (t214)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t216, t152, t64] }) 8
    cells := [] },
  { site := 748
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t164) (t195)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t218, t152, t36] }) 8
    cells := [] },
  { site := 750
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t164) (t214)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t218, t152, t64] }) 8
    cells := [] },
  { site := 752
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t168) (t195)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t220, t152, t36] }) 8
    cells := [] },
  { site := 754
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t168) (t214)
    bytes := 16
    loop := none
    lift := .elems ({ view := 15, indices := [t144, t220, t152, t64] }) 8
    cells := [] },
  { site := 1416
    guard := t185
    addr := t224
    bytes := 4
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .memory
    cells := [] },
  { site := 1419
    guard := t185
    addr := t232
    bytes := 4
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .memory
    cells := [] },
  { site := 1557
    guard := t183
    addr := t238
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t243, t152, t36] }) 8
    cells := [] },
  { site := 1559
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t238) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t243, t152, t64] }) 8
    cells := [] },
  { site := 1562
    guard := t183
    addr := t244
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t245, t152, t36] }) 8
    cells := [] },
  { site := 1564
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t244) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t245, t152, t64] }) 8
    cells := [] },
  { site := 1566
    guard := t183
    addr := t246
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t247, t152, t36] }) 8
    cells := [] },
  { site := 1568
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t246) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t247, t152, t64] }) 8
    cells := [] },
  { site := 1570
    guard := t183
    addr := t248
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t249, t152, t36] }) 8
    cells := [] },
  { site := 1572
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t248) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t249, t152, t64] }) 8
    cells := [] },
  { site := 1574
    guard := t183
    addr := t250
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t251, t152, t36] }) 8
    cells := [] },
  { site := 1576
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t250) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t251, t152, t64] }) 8
    cells := [] },
  { site := 1578
    guard := t183
    addr := t252
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t253, t152, t36] }) 8
    cells := [] },
  { site := 1580
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t252) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t253, t152, t64] }) 8
    cells := [] },
  { site := 1582
    guard := t183
    addr := t254
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t255, t152, t36] }) 8
    cells := [] },
  { site := 1584
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t254) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t255, t152, t64] }) 8
    cells := [] },
  { site := 1586
    guard := t183
    addr := t256
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t257, t152, t36] }) 8
    cells := [] },
  { site := 1588
    guard := t183
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t256) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 16, indices := [t144, t257, t152, t64] }) 8
    cells := [] },
  { site := 1810
    guard := t259
    addr := t261
    bytes := 4
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .memory
    cells := [] },
  { site := 1813
    guard := t259
    addr := t224
    bytes := 4
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .memory
    cells := [] },
  { site := 1851
    guard := t262
    addr := t268
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t270, t152, t36] }) 8
    cells := [] },
  { site := 1853
    guard := t262
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t268) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t270, t152, t64] }) 8
    cells := [] },
  { site := 1856
    guard := t262
    addr := t271
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t272, t152, t36] }) 8
    cells := [] },
  { site := 1858
    guard := t262
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t271) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t272, t152, t64] }) 8
    cells := [] },
  { site := 1860
    guard := t262
    addr := t273
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t274, t152, t36] }) 8
    cells := [] },
  { site := 1862
    guard := t262
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t273) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t274, t152, t64] }) 8
    cells := [] },
  { site := 1864
    guard := t262
    addr := t275
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t276, t152, t36] }) 8
    cells := [] },
  { site := 1866
    guard := t262
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t275) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t276, t152, t64] }) 8
    cells := [] },
  { site := 1868
    guard := t262
    addr := t277
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t278, t152, t36] }) 8
    cells := [] },
  { site := 1870
    guard := t262
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t277) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t278, t152, t64] }) 8
    cells := [] },
  { site := 1872
    guard := t262
    addr := t279
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t280, t152, t36] }) 8
    cells := [] },
  { site := 1874
    guard := t262
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t279) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t280, t152, t64] }) 8
    cells := [] },
  { site := 1876
    guard := t262
    addr := t281
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t282, t152, t36] }) 8
    cells := [] },
  { site := 1878
    guard := t262
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t281) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t282, t152, t64] }) 8
    cells := [] },
  { site := 1880
    guard := t262
    addr := t283
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t284, t152, t36] }) 8
    cells := [] },
  { site := 1882
    guard := t262
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t283) (SymTerm.const 128)
    bytes := 16
    loop := some { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }
    lift := .elems ({ view := 15, indices := [t144, t284, t152, t64] }) 8
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

set_option maxHeartbeats 1600000 in
private theorem summary_eq : summary = summaryRec := rfl

private theorem summary_ntid : summary.ntid = 128 := rfl

private def kvReadLoop : LoopSummary :=
  { depth := 0, trips := t227, tripsHold := t228, site := 1402, entry := t183 }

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

private theorem evalInt_cdiv_32_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) a
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) (.const 27)))
      (.const 5)) = some (x / 32) := by
  have hs31 : evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) = some 0 := by
    have ha_v := evalVal_of_evalInt ha
    have hc31 : SymTerm.evalVal env M (.const 31) = some (.int 31) := rfl
    dsimp only [evalInt]; rw [SymTerm.evalVal]
    simp only [Option.bind_eq_bind, ha_v, hc31,
      Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
      Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1, ↓reduceIte, Option.map_some, Option.some.injEq]
    have h0 : x / 2 ^ (min (31 : ℤ).toNat 32) = 0 := Int.ediv_eq_zero_of_lt hx0 hx1
    rw [h0]; rfl
  have hu : evalInt env M (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) (.const 27)) = some 0 := by
    have hs31_v := evalVal_of_evalInt hs31
    have hc_shr : SymTerm.evalVal env M (.const 27) = some (.int 27) := rfl
    dsimp only [evalInt]; rw [SymTerm.evalVal]
    simp only [Option.bind_eq_bind, hs31_v, hc_shr,
      Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
      reduceCtorEq, ↓reduceIte, Int.zero_emod, Int.zero_ediv, Option.map_some]
  have hadd := evalInt_add32_exact (bas := .s) ha hu (by omega) (by omega)
  rw [add_zero] at hadd
  have hadd_v := evalVal_of_evalInt hadd
  have hc_sh : SymTerm.evalVal env M (.const 5) = some (.int 5) := rfl
  dsimp only [evalInt]; rw [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, hadd_v, hc_sh,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
    Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hsh : min (5 : ℤ).toNat 32 = 5 := by decide
  rw [hsh, show (2 : ℤ) ^ 5 = 32 by decide]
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


private theorem evalInt_const (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (c : ℤ) :
    evalInt env M (.const c) = some c := rfl

private theorem evalInt_add64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_add, Width.bits, Option.map_some]

private theorem evalInt_mulLo64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) = some ((x * y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_mulLo, Width.bits, Option.map_some]

private theorem evalInt_shr_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (k : ℤ) (kn : Nat) (hk : k.toNat = kn) (hkn : kn ≤ 32)
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const k)) = some (x / 2 ^ kn) := by
  have ha_v := evalVal_of_evalInt ha
  have hck : SymTerm.evalVal env M (.const k) = some (.int k) := rfl
  dsimp only [evalInt]; rw [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, ha_v, hck, Option.bind_some, fn2_evalVal_shr, Fn2.eval,
    ITy.read, Width.bits, Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1,
    ↓reduceIte, hk, Nat.min_eq_left hkn, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by positivity))
    (lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega))

private theorem evalInt_shr_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (k : ℤ) (kn : Nat) (hk : k.toNat = kn) (hkn : kn ≤ 32)
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app2 (.shr ⟨.u, .w32⟩) a (.const k)) = some (x / 2 ^ kn) := by
  have ha_v := evalVal_of_evalInt ha
  have hck : SymTerm.evalVal env M (.const k) = some (.int k) := rfl
  dsimp only [evalInt]; rw [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, ha_v, hck, Option.bind_some, fn2_evalVal_shr, Fn2.eval,
    ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Int.emod_eq_of_lt hx0 hx1,
    hk, Nat.min_eq_left hkn, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by positivity))
    (lt_of_le_of_lt (Int.ediv_le_self _ hx0) hx1)

private theorem evalInt_sub64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) = some ((x - y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some]

private theorem evalInt_setp_le32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hx : x < 2147483648) (hy : y < 2147483648) :
    evalInt env M (.app2 (.setp .le ⟨.s, .w32⟩) a b) = some (if x ≤ y then 1 else 0) := by
  have h := evalInt_setp_s32 (c := .le) ha hb
  simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hx, toSigned_w32_of_lt hy] at h
  split_ifs at h ⊢ <;> first | exact h | omega

private theorem indicesAt_5_eq {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat}
    {a b c d e : SymTerm} {va vb vc vd ve : ℤ}
    (ha : evalInt env M a = some va) (hb : evalInt env M b = some vb)
    (hc : evalInt env M c = some vc) (hd : evalInt env M d = some vd)
    (he : evalInt env M e = some ve) :
    (ViewElem.mk v [a, b, c, d, e]).indicesAt env M = some [va, vb, vc, vd, ve] := by
  simp [ViewElem.indicesAt, ha, hb, hc, hd, he]

private theorem idx_aligned_k_of_5 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : Nat} {k : ℤ}
    {a b c d e : SymTerm} {ve : ℤ} {idx : List ℤ}
    (he : evalInt env M₀ e = some ve) (hdvd : k ∣ ve)
    (h : (ViewElem.mk v [a, b, c, d, e]).indicesAt env M₀ = some idx) :
    idx ≠ [] ∧ k ∣ idx.getLastD 0 := by
  simp only [ViewElem.indicesAt, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind] at h
  rcases ha : evalInt env M₀ a with _ | va <;> simp [ha] at h
  rcases hb : evalInt env M₀ b with _ | vb <;> simp [hb] at h
  rcases hc : evalInt env M₀ c with _ | vc <;> simp [hc] at h
  rcases hd : evalInt env M₀ d with _ | vd <;> simp [hd] at h
  simp only [he, Option.bind_some, Option.some.injEq] at h
  subst h; exact ⟨List.cons_ne_nil _ _, hdvd⟩

private theorem evalInt_cdiv_128_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) a
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) (.const 25)))
      (.const 7)) = some (x / 128) := by
  have hs31 : evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) = some 0 := by
    have ha_v := evalVal_of_evalInt ha
    have hc31 : SymTerm.evalVal env M (.const 31) = some (.int 31) := rfl
    dsimp only [evalInt]; rw [SymTerm.evalVal]
    simp only [Option.bind_eq_bind, ha_v, hc31,
      Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
      Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1, ↓reduceIte, Option.map_some, Option.some.injEq]
    have h0 : x / 2 ^ (min (31 : ℤ).toNat 32) = 0 := Int.ediv_eq_zero_of_lt hx0 hx1
    rw [h0]; rfl
  have hu : evalInt env M (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) a (.const 31)) (.const 25)) = some 0 := by
    have hs31_v := evalVal_of_evalInt hs31
    have hc_shr : SymTerm.evalVal env M (.const 25) = some (.int 25) := rfl
    dsimp only [evalInt]; rw [SymTerm.evalVal]
    simp only [Option.bind_eq_bind, hs31_v, hc_shr,
      Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
      reduceCtorEq, ↓reduceIte, Int.zero_emod, Int.zero_ediv, Option.map_some]
  have hadd := evalInt_add32_exact (bas := .s) ha hu (by omega) (by omega)
  rw [add_zero] at hadd
  have hadd_v := evalVal_of_evalInt hadd
  have hc_sh : SymTerm.evalVal env M (.const 7) = some (.int 7) := rfl
  dsimp only [evalInt]; rw [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, hadd_v, hc_sh,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, Width.bits,
    Int.emod_eq_of_lt hx0 (by omega), toSigned_w32_of_lt hx1, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hsh : min (7 : ℤ).toNat 32 = 7 := by decide
  rw [hsh, show (2 : ℤ) ^ 7 = 128 by decide]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by decide)) (lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega))

private theorem evalInt_min_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .min ⟨.s, .w32⟩) a b) = some (Min.min x y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    toSigned_w32_of_lt hx1, toSigned_w32_of_lt hy1, ↓reduceIte, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (le_min hx0 hy0) (by omega)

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

private theorem evalInt_sub32_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) = some ((x - y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some]

private theorem evalInt_madLo32_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z) :
    evalInt env M (.app3 (.madLo ⟨bas, .w32⟩) a b c) = some ((x * y + z) % 2 ^ 32) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madLo, Fn3.eval, Width.bits, Option.map_some]

private theorem evalInt_neg_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 (.iun .neg ⟨.s, .w32⟩) a) = some ((-x) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Width.bits,
    Option.map_some]

private theorem evalInt_cvt_u32_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w32 false .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_cvt_u8_u16_eq0 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    evalInt env M
      (.app2 (.setp .eq ⟨.s, .w16⟩)
        (.app1 (.cvt false .w8 false .w16 .w16) a)
        (.const 0)) = some (if x = 0 then 1 else 0) := by
  have hcvt : evalInt env M (.app1 (.cvt false .w8 false .w16 .w16) a) = some x := by
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
      fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, false_and, ↓reduceIte,
      Option.map_some, Option.some.injEq]
    omega
  have hc0 : evalInt env M (.const 0) = some 0 := rfl
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hcvt, evalVal_of_evalInt hc0,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Width.bits, Cmp.eval, toSigned,
    Option.map_some, Option.some.injEq]
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> decide

private theorem evalInt_eq_u32_m1 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx : (0 ≤ x ∧ x < 2 ^ 31) ∨ x = 4294967295) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w32⟩) a (.const 4294967295)) =
      some (if x = 4294967295 then 1 else 0) := by
  have h := evalInt_setp_s32 (c := .eq) ha (evalInt_const env M 4294967295)
  rw [h]; apply congrArg some
  rcases hx with ⟨hx0, hx31⟩ | rfl
  · simp only [Cmp.eval, toSigned_w32_of_lt hx31, show toSigned .w32 4294967295 = -1 by decide,
      show ¬ (x = -1) by omega, show ¬ (x = 4294967295) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  · decide

private theorem evalInt_cvt_u64_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some (x % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, reduceCtorEq, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have h1 : (x % 2 ^ 64) % 2 ^ 32 = x % 2 ^ 32 := by omega
  rw [h1, Int.emod_emod]

private theorem evalInt_neg128_step {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 24) :
    Eval64 env M
      (.app1 (.cvt true .w32 true .w64 .w64)
        (.app1 (.iun .neg ⟨.s, .w32⟩)
          (.app2 (.shl ⟨.b, .w32⟩) (.app1 (.cvt false .w64 false .w32 .w32) a) (.const 7))))
      (-128 * x) := by
  have hc32 := evalInt_cvt_u64_u32 ha
  rw [Int.emod_eq_of_lt hx0 (by omega)] at hc32
  have hsh := evalInt_shl32_lit (bas := .b) 7 7 rfl (by decide) hc32
  rw [show x * 2 ^ 7 = 128 * x by ring, Int.emod_eq_of_lt (by omega) (by omega)] at hsh
  have hneg := evalInt_neg_s32 hsh
  exact eval64_cvt_s32_signed hneg (by omega) (by omega) (by rw [Int.emod_emod]; ring_nf)

private theorem evalInt_div_u32_var {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hy0 : 0 < y) (hy1 : y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w32⟩) a b) = some (x / y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, false_and, or_false, ↓reduceIte, show ¬ (y = 0) by omega,
    Int.tdiv_eq_ediv_of_nonneg hx0, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (le_of_lt hy0)) (lt_of_le_of_lt (Int.ediv_le_self y hx0) hx1)

private theorem evalInt_rem_u32_var {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hy0 : 0 < y) (hy1 : y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .rem ⟨.u, .w32⟩) a b) = some (x % y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, false_and, or_false, ↓reduceIte, show ¬ (y = 0) by omega,
    Int.tmod_eq_emod_of_nonneg hx0, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.emod_nonneg x (by omega)) (lt_trans (Int.emod_lt_of_pos x hy0) hy1)

private theorem evalInt_mulLo32_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) = some ((x * y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_mulLo, Width.bits, Option.map_some]

private theorem paged_div_mod_128 {blk pbs dr : ℤ}
    (hblk : 0 ≤ blk) (hpbs_pos : 0 < pbs) (hpbs_dvd : 256 ∣ pbs) (hdr0 : 0 ≤ dr) (hdr1 : dr < 128) :
    (blk * 128 + dr) / pbs = (blk * 128) / pbs ∧
    (blk * 128 + dr) % pbs = (blk * 128) % pbs + dr := by
  obtain ⟨m, rfl⟩ := hpbs_dvd
  have hm : 0 < m := by omega
  have h1 : (blk * 128) % (256 * m) ≤ 256 * m - 128 := by
    have h128 : (128 : ℤ) ∣ (blk * 128) % (256 * m) := by
      have hmod := Int.emod_add_mul_ediv (blk * 128) (256 * m)
      refine ⟨blk - 2 * m * ((blk * 128) / (256 * m)), ?_⟩
      linarith
    have hlt := Int.emod_lt_of_pos (blk * 128) (by omega : (0 : ℤ) < 256 * m)
    obtain ⟨k, hk⟩ := h128
    omega
  have hnn := Int.emod_nonneg (blk * 128) (by omega : (256 * m : ℤ) ≠ 0)
  have hdecomp := Int.emod_add_mul_ediv (blk * 128) (256 * m)
  have hq : blk * 128 + dr = ((blk * 128) % (256 * m) + dr) + (256 * m) * ((blk * 128) / (256 * m)) := by linarith
  have hrem_lt : (blk * 128) % (256 * m) + dr < 256 * m := by omega
  have hrem_nn : 0 ≤ (blk * 128) % (256 * m) + dr := by omega
  constructor
  · rw [hq, Int.add_mul_ediv_left _ _ (by omega : (256 * m : ℤ) ≠ 0),
        Int.ediv_eq_zero_of_lt hrem_nn hrem_lt, zero_add]
  · rw [hq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hrem_nn hrem_lt]

private theorem paged_prev_sub_cur {blk pbs : ℤ}
    (hblk : 0 ≤ blk) (hpbs_pos : 0 < pbs) (hpbs_dvd : 256 ∣ pbs) :
    let q_prev := ((blk + 1) * 128) / pbs
    let q_cur  := (blk * 128) / pbs
    0 ≤ q_prev - q_cur ∧ q_prev - q_cur ≤ 1 := by
  dsimp only
  have hle : (blk * 128) / pbs ≤ ((blk + 1) * 128) / pbs :=
    Int.ediv_le_ediv hpbs_pos (by omega)
  have hup : ((blk + 1) * 128) / pbs ≤ (blk * 128 + pbs) / pbs :=
    Int.ediv_le_ediv hpbs_pos (by obtain ⟨m, rfl⟩ := hpbs_dvd; omega)
  rw [Int.add_ediv_of_dvd_right (dvd_refl pbs), Int.ediv_self (by omega)] at hup
  omega

private theorem evalInt_outIdx4_of_all {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {d : Nat}
    (u : SymTerm) (f : Nat → ℤ)
    (hall : ((List.range 128).all fun x => u.eval (fun v => if v == .outIndex 4 then some x else none) == some (f x)) = true)
    (hd_env : env (.outIndex 4) = some (.int d)) (hd : d < 128) :
    evalInt env M₀ u = some (f d) := by
  have hev := beq_iff_eq.mp (List.all_eq_true.mp hall d (List.mem_range.mpr hd))
  have hv := SymTerm.evalVal_of_eval (env := fun v => if v == .outIndex 4 then some d else none)
    (envV := env) M₀
    (fun v z hvz => by
      by_cases h4 : v = .outIndex 4
      · subst h4; simp at hvz; subst hvz; exact hd_env
      · simp [beq_iff_eq, h4] at hvz)
    (fun _ _ _ hc => by simp at hc) u hev
  simp [evalInt, hv]

private theorem evalInt_outIdx4_cond {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {d : Nat}
    (u : SymTerm) (q : Nat) (f : Nat → ℤ)
    (hall : ((List.range 128).all fun x =>
      (!(((if x < 64 then 0 else 2) + ((x % 8) / 4)) == q)) ||
        u.eval (fun v => if v == .outIndex 4 then some x else none) == some (f x)) = true)
    (hd_env : env (.outIndex 4) = some (.int d)) (hd : d < 128)
    (hq : (if d < 64 then 0 else 2) + ((d % 8) / 4) = q) :
    evalInt env M₀ u = some (f d) := by
  have hmem := List.all_eq_true.mp hall d (List.mem_range.mpr hd)
  simp only [hq, beq_self_eq_true, Bool.not_true, Bool.false_or] at hmem
  replace hmem := beq_iff_eq.mp hmem
  have hv := SymTerm.evalVal_of_eval (env := fun v => if v == .outIndex 4 then some d else none)
    (envV := env) M₀
    (fun v z hvz => by
      by_cases h4 : v = .outIndex 4
      · subst h4; simp at hvz; subst hvz; exact hd_env
      · simp [beq_iff_eq, h4] at hvz)
    (fun _ _ _ hc => by simp at hc) u hmem
  simp [evalInt, hv]

private theorem eval_and_nz {b : Spec.Lowering.Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e1 e2 : Spec.Layout.Expr}
    (h : ∃ z, (Spec.Lowering.eval b ps L M (.and e1 e2)).bind (·.toInt) = some z ∧ z ≠ 0) :
    (∃ z1, (Spec.Lowering.eval b ps L M e1).bind (·.toInt) = some z1 ∧ z1 ≠ 0) ∧
    (∃ z2, (Spec.Lowering.eval b ps L M e2).bind (·.toInt) = some z2 ∧ z2 ≠ 0) := by
  rcases h with ⟨z, hz, hne⟩
  dsimp only [Spec.Lowering.eval, bind, Option.bind, pure] at hz
  cases he1 : Spec.Lowering.eval b ps L M e1 with
  | none => simp [he1] at hz
  | some v1 =>
    rw [he1] at hz; dsimp only at hz
    cases ht1 : v1.toInt with
    | none => simp [ht1] at hz
    | some z1 =>
      rw [ht1] at hz; dsimp only at hz
      by_cases hz1 : z1 = 0
      · simp [hz1, Spec.Lowering.SrcValue.toInt] at hz; omega
      · simp only [hz1, ↓reduceIte] at hz
        cases he2 : Spec.Lowering.eval b ps L M e2 with
        | none => simp [he2] at hz
        | some v2 =>
          rw [he2] at hz; dsimp only at hz
          cases ht2 : v2.toInt with
          | none => simp [ht2] at hz
          | some z2 =>
            rw [ht2] at hz; dsimp only at hz
            by_cases hz2 : z2 = 0
            · simp [hz2, Spec.Lowering.SrcValue.toInt] at hz; omega
            · exact ⟨⟨z1, by simp [he1, ht1], hz1⟩, ⟨z2, by simp [he2, ht2], hz2⟩⟩

private theorem eval_and_of_same_one {b : Spec.Lowering.Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e1 e2 : Spec.Layout.Expr}
    (h : Spec.Lowering.SrcValue.Same (Spec.Lowering.eval b ps L M (.and e1 e2)) (some (.int 1))) :
    (∃ z1, (Spec.Lowering.eval b ps L M e1).bind (·.toInt) = some z1 ∧ z1 ≠ 0) ∧
    (∃ z2, (Spec.Lowering.eval b ps L M e2).bind (·.toInt) = some z2 ∧ z2 ≠ 0) := by
  refine eval_and_nz (b := b) ?_
  rw [Spec.Lowering.SrcValue.same_int] at h
  rcases h with h1 | ⟨r, hr, _⟩
  · exact ⟨1, by simp [h1, Spec.Lowering.SrcValue.toInt], by decide⟩
  · dsimp only [Spec.Lowering.eval, bind, Option.bind, pure] at hr
    cases he1 : Spec.Lowering.eval b ps L M e1 with
    | none => simp [he1] at hr
    | some v1 =>
      rw [he1] at hr; dsimp only at hr
      cases ht1 : v1.toInt with
      | none => simp [ht1] at hr
      | some z1 =>
        rw [ht1] at hr; dsimp only at hr
        by_cases hz1 : z1 = 0
        · simp [hz1] at hr
        · simp only [hz1, ↓reduceIte] at hr
          cases he2 : Spec.Lowering.eval b ps L M e2 with
          | none => simp [he2] at hr
          | some v2 =>
            rw [he2] at hr; dsimp only at hr
            cases ht2 : v2.toInt with
            | none => simp [ht2] at hr
            | some z2 => simp [ht2] at hr

private theorem forall_mem_cons_of {α : Type*} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
  · exact ha
  · exact hl x hx'

private theorem oaccum_addr_mod8 {p off k : ℤ}
    (hp : p % 16 = 0) (hoff : 2 ∣ off) :
    ((p + (off + k) * 4) - k * 4) % 8 = 0 := by
  obtain ⟨qp, rfl⟩ : 16 ∣ p := Int.dvd_of_emod_eq_zero hp
  obtain ⟨qo, rfl⟩ := hoff
  have heq : (16 * qp + (2 * qo + k) * 4) - k * 4 = 8 * (2 * qp + qo) := by ring
  rw [heq, Int.mul_emod_right]

private theorem evalInt_mulWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 32) :
    evalInt env M (.app2 (.mulWide ⟨.u, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) (by nlinarith)

private theorem evalInt_neg_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 (.iun .neg ⟨.s, .w64⟩) a) = some ((-x) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Width.bits,
    Option.map_some]

private theorem evalInt_neg128_step_sm100 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 24) :
    EvalMod64 env M
      (.app2 (.shr ⟨.s, .w64⟩)
        (.app1 (.iun .neg ⟨.s, .w64⟩) (.app2 (.shl ⟨.b, .w64⟩) a (.const 39)))
        (.const 32))
      (-128 * x) := by
  have hsh := evalInt_shl64_lit (bas := .b) 39 39 rfl (by decide) ha
  rw [Int.emod_eq_of_lt (by positivity) (by omega)] at hsh
  have hneg := evalInt_neg_s64 hsh
  have hneg_v := evalVal_of_evalInt hneg
  have hc32 : SymTerm.evalVal env M (.const 32) = some (.int 32) := rfl
  dsimp only [EvalMod64, evalInt]; rw [SymTerm.evalVal]
  simp only [Option.bind_eq_bind, hneg_v, hc32, Option.bind_some, fn2_evalVal_shr, Fn2.eval,
    ITy.read, Width.bits, ↓reduceIte, Int.emod_emod, Option.map_some, Option.some.injEq]
  by_cases hx_zero : x = 0
  · subst hx_zero; decide
  · have hmod : (-(x * 2 ^ 39)) % 2 ^ 64 = 2 ^ 64 - x * 2 ^ 39 := by omega
    have hts : toSigned .w64 (2 ^ 64 - x * 2 ^ 39) = -(x * 2 ^ 39) := by
      unfold toSigned; rw [show Width.w64.bits = 64 from rfl]; split_ifs <;> omega
    rw [hmod, hts, show min (Int.toNat 32) 64 = 32 by decide, show -(x * 2 ^ 39) / 2 ^ 32 = -128 * x by omega]

private theorem evalInt_cvt_u8_u16_ne0 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 8) :
    evalInt env M
      (.app2 (.setp .ne ⟨.s, .w16⟩)
        (.app1 (.cvt false .w8 false .w16 .w16) a)
        (.const 0)) = some (if x ≠ 0 then 1 else 0) := by
  have hcvt := evalInt_cvt_u8_u16 ha hx0 hx1
  have hc0 : evalInt env M (.const 0) = some 0 := rfl
  have hts_x : toSigned .w16 x = x := by
    unfold toSigned; rw [show Width.w16.bits = 16 from rfl]; split_ifs <;> omega
  have hts_0 : toSigned .w16 0 = 0 := by decide
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hcvt, evalVal_of_evalInt hc0,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, ITy.read, Cmp.eval, hts_x, hts_0,
    Option.map_some, Option.some.injEq]
  by_cases h : x = 0 <;> simp [h]


/-! ## 3. Unconditional `launch_fits_of_cuda`, `view_forms`, `output_places`, & `cuts_hold` -/

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  intro p hp
  rw [summary_eq] at hp
  simp only [summaryRec, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"params.leftpad_k", _, 240, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqused_k", _, 248, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_q", _, 180, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_k", _, 184, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.knew_ptr", _, 264, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_knew", _, 188, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.cache_batch_idx", _, 344, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.block_table", _, 352, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.block_table_batch_stride", _, 360, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.page_block_size", _, 368, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_ptr", _, 0, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_batch_stride", _, 24, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_head_stride", _, 72, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.q_row_stride", _, 48, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_ptr", _, 8, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_batch_stride", _, 32, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_row_stride", _, 56, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.k_head_stride", _, 80, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.h_h_k_ratio", _, 104, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_ptr", _, 16, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_batch_stride", _, 40, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_row_stride", _, 64, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.v_head_stride", _, 88, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.softmax_lse_ptr", _, 160, .pointer (.float .fp32), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.unpadded_lse", _, 464, .bool, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.total_q", _, 212, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.h", _, 96, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_ptr", _, 112, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_row_stride", _, 136, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_batch_stride", _, 128, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.o_head_stride", _, 144, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.cu_seqlens_q", _, 224, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.knew_batch_stride", _, 280, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.knew_row_stride", _, 296, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.knew_head_stride", _, 312, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.vnew_ptr", _, 272, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.vnew_batch_stride", _, 288, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.vnew_row_stride", _, 304, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.vnew_head_stride", _, 320, .int .w64 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.rotary_cos_ptr", _, 328, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.rotary_dim", _, 208, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.rotary_sin_ptr", _, 336, .pointer (.float .bf16), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.cu_seqlens_k", _, 232, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.is_seqlens_k_cumulative", _, 442, .bool, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlenq_ngroups_swapped", _, 465, .bool, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.b", _, 176, .int .w32 true, p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
theorem view_forms : (memSpec (𝕜 := 𝕜)).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec]
  intro sz
  cases sz.appends
  · cases decide (1 < sz.Nsplit) <;> {
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [List.cons_append, List.nil_append]
        repeat (refine forall_mem_cons_of rfl ?_)
        intro _ h; nomatch h
      · simp only [List.cons_append, List.nil_append, List.append_nil]
        refine forall_mem_cons_of ⟨rfl, by dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]; norm_num⟩ ?_
        refine forall_mem_cons_of ⟨rfl, by dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]; norm_num⟩ ?_
        intro _ h; nomatch h
    }
  · cases decide (1 < sz.Nsplit) <;> {
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [List.cons_append, List.nil_append]
        repeat (refine forall_mem_cons_of rfl ?_)
        intro _ h; nomatch h
      · simp only [List.cons_append, List.nil_append, List.append_nil]
        refine forall_mem_cons_of ⟨rfl, by dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]; norm_num⟩ ?_
        refine forall_mem_cons_of ⟨rfl, by dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]; norm_num⟩ ?_
        refine forall_mem_cons_of ⟨rfl, by dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]; norm_num⟩ ?_
        refine forall_mem_cons_of ⟨rfl, rfl⟩ ?_
        intro _ h; nomatch h
    }

private theorem hasBuffer_false_of_output (L : Launch 𝕜) {sz : Sizes} {layout}
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {k : Nat} {o} (ho : layout.outputs[k]? = some o) :
    o.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = false := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec] at hlay
  cases ha : sz.appends
  · cases hs : decide (1 < sz.Nsplit) <;> rw [ha, hs] at hlay <;> dsimp only at hlay <;> injection hlay with hl <;> subst hl <;> {
      rcases k with _ | _ | k <;> simp only [List.cons_append, List.nil_append, List.append_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil] at ho
      · injection ho with ho'; subst ho'; rfl
      · injection ho with ho'; subst ho'; rfl
      · nomatch ho
    }
  · cases hs : decide (1 < sz.Nsplit) <;> rw [ha, hs] at hlay <;> dsimp only at hlay <;> injection hlay with hl <;> subst hl <;> {
      rcases k with _ | _ | _ | _ | k <;> simp only [List.cons_append, List.nil_append, List.append_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil] at ho
      · injection ho with ho'; subst ho'; rfl
      · injection ho with ho'; subst ho'; rfl
      · injection ho with ho'; subst ho'; rfl
      · injection ho with ho'; subst ho'; rfl
      · nomatch ho
    }

theorem output_places : summary.OutputPlaces (memSpec (𝕜 := 𝕜)) := by
  apply summary.outputPlaces_of_paddingApart (memSpec (𝕜 := 𝕜))
  intro w _ L _ sz _ _ _ _ _ _ _ _ layout hlay o ho _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbcell
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec] at hlay
  cases ha : sz.appends
  · cases hs : decide (1 < sz.Nsplit) <;> rw [ha, hs] at hlay <;> dsimp only at hlay <;> injection hlay with hl <;> subst hl <;> {
      rcases hb : w.elem.view with _ | _ | k <;> rw [hb] at ho <;>
        simp only [List.cons_append, List.nil_append, List.append_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil] at ho
      · injection ho with ho'; subst ho'
        rcases hbcell with ⟨_, hbuf, _⟩ | ⟨_, _, _, halloc, _⟩
        · nomatch hbuf
        · nomatch halloc
      · injection ho with ho'; subst ho'
        rcases hbcell with ⟨_, hbuf, _, _, _, _, _, hdims, _⟩ | ⟨_, _, _, halloc, _⟩
        · injection hbuf with hn; subst hn; nomatch hdims
        · nomatch halloc
      · nomatch ho
    }
  · cases hs : decide (1 < sz.Nsplit) <;> rw [ha, hs] at hlay <;> dsimp only at hlay <;> injection hlay with hl <;> subst hl <;> {
      rcases hb : w.elem.view with _ | _ | _ | _ | k <;> rw [hb] at ho <;>
        simp only [List.cons_append, List.nil_append, List.append_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil] at ho
      · injection ho with ho'; subst ho'
        rcases hbcell with ⟨_, hbuf, _⟩ | ⟨_, _, _, halloc, _⟩
        · nomatch hbuf
        · nomatch halloc
      · injection ho with ho'; subst ho'
        rcases hbcell with ⟨_, hbuf, _, _, _, _, _, hdims, _⟩ | ⟨_, _, _, halloc, _⟩
        · injection hbuf with hn; subst hn; nomatch hdims
        · nomatch halloc
      · injection ho with ho'; subst ho'
        rcases hbcell with ⟨_, hbuf, _, _, _, _, _, hdims, _⟩ | ⟨_, _, _, halloc, _⟩
        · injection hbuf with hn; subst hn; nomatch hdims
        · nomatch halloc
      · injection ho with ho'; subst ho'
        rcases hbcell with ⟨_, hbuf, _, _, _, _, _, hdims, _⟩ | ⟨_, _, _, halloc, _⟩
        · injection hbuf with hn; subst hn; nomatch hdims
        · nomatch halloc
      · nomatch ho
    }

theorem cuts_hold : summary.CutsHold (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts _ _ _ _ _ cl hcl
  rw [summary_eq] at hcl; cases hcl

/-! ## 4. Lowered Precondition Extraction & `SafeSplitKv` -/

/-- Safe domain avoiding upstream Issues #3162 (32-bit `softmax_lse` offset overflow)
and #3096 (32-bit `-int(128 * k/v_row_stride)` loop step overflow on non-paged KV). -/
def SafeSplitKv (L : Launch 𝕜) (_M₀ : Mem 𝕜) (sz : Sizes) : Prop :=
  (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * paramInt L 180 .w32 < 2 ^ 31 ∧
  (paramInt L 352 .w64 = 0 →
    signedBits .w64 (paramInt L 56 .w64) < 2 ^ 24 ∧
    signedBits .w64 (paramInt L 64 .w64) < 2 ^ 24)

private def batchCacheIdx (L : Launch 𝕜) (M₀ : Mem 𝕜) (y : Nat) : ℤ :=
  if paramInt L 344 .w64 = 0 then (y : ℤ)
  else match MemRead.intAt? M₀ (paramInt L 344 .w64 + 4 * y).toNat .w32 with
    | some z => signedBits .w32 z
    | none => 0

private def pageEntry (L : Launch 𝕜) (M₀ : Mem 𝕜) (y : Nat) (q : ℤ) : ℤ :=
  match MemRead.intAt? M₀
      (paramInt L 352 .w64 + (y * signedBits .w64 (paramInt L 360 .w64) + q) * 4).toNat .w32 with
  | some z => signedBits .w32 z
  | none => 0

private structure BatchFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (b : Fin sz.B) : Prop where
  hq_eq      : (sz.seqlen_q b : ℤ) = paramInt L 180 .w32
  hcbi_bnd   : 0 ≤ batchCacheIdx L M₀ b.1 ∧ batchCacheIdx L M₀ b.1 < 2 ^ 31
  hcbi_cell  : paramInt L 344 .w64 ≠ 0 →
    paramInt L 344 .w64 + 4 * (b.1 : ℤ) + 4 ≤ 2 ^ 64 ∧
    MemRead.load M₀ (paramInt L 344 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int (batchCacheIdx L M₀ b.1))
  hbt_cell   : ∀ (q : Nat), paramInt L 352 .w64 ≠ 0 → (q : ℤ) * paramInt L 368 .w32 < (sz.Cap : ℤ) →
    0 ≤ pageEntry L M₀ b.1 q ∧ pageEntry L M₀ b.1 q < 2 ^ 31 ∧
    0 ≤ paramInt L 352 .w64 + ((b.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4 ∧
    paramInt L 352 .w64 + ((b.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4 < 2 ^ 64 ∧
    MemRead.load M₀ (paramInt L 352 .w64 + ((b.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4).toNat .w32 =
      some (.int (pageEntry L M₀ b.1 q))

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hcx_lim   : L.nctaid.x < 2 ^ 31
  hcy_lim   : L.nctaid.y < 2 ^ 16
  hcz_lim   : L.nctaid.z < 2 ^ 16
  hgx       : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 180 .w32) + 64 - 1).tdiv 64
  hgy       : L.nctaid.y = sz.B
  hgz       : L.nctaid.z = sz.Hk * sz.G
  h_appends : sz.appends = false
  h_nsplit  : sz.Nsplit = 1
  h_cap     : paramInt L 184 .w32 = (sz.Cap : ℤ) ∧ sz.Cap ≤ 131072
  h_d       : sz.D = 128
  h_b       : (sz.B : ℤ) < 2 ^ 31
  h_h       : paramInt L 96 .w32 = (sz.Hk * sz.G : ℤ) ∧ (sz.Hk * sz.G : ℤ) < 2 ^ 31
  h_g       : paramInt L 104 .w32 = (sz.G : ℤ) ∧ (sz.G : ℤ) < 2 ^ 31
  h_hk_pos  : 0 < sz.Hk
  h_p180    : 0 < sz.B → 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31
  h_even_mn : MemRead.intAt? L.param 224 .w64 = some 0 ∧ MemRead.intAt? L.param 232 .w64 = some 0 ∧
              paramInt L 240 .w64 = 0 ∧ paramInt L 248 .w64 = 0 ∧
              paramInt L 184 .w32 % 128 = 0 ∧ paramInt L 180 .w32 % 64 = 0
  h_p264    : paramInt L 264 .w64 = 0 ∧ paramInt L 188 .w32 = 0
  h_lse_fl  : paramInt L 464 .w8 = 0 ∧ MemRead.intAt? L.param 465 .w8 = some 0
  h_pbs     : 0 ≤ paramInt L 368 .w32 ∧ paramInt L 368 .w32 < 2 ^ 31 ∧
              (paramInt L 352 .w64 ≠ 0 →
                0 < paramInt L 368 .w32 ∧ (256 : ℤ) ∣ paramInt L 368 .w32 ∧
                paramInt L 344 .w64 = 0 ∧ 0 ≤ signedBits .w64 (paramInt L 360 .w64) ∧
                (paramInt L 360 .w64 < 2 ^ 63) ∧
                paramInt L 352 .w64 + (((sz.B : ℤ) - 1) * signedBits .w64 (paramInt L 360 .w64) +
                  ((sz.Cap : ℤ) + paramInt L 368 .w32 - 1) / paramInt L 368 .w32) * 4 ≤ 2 ^ 64)
  hp_align  : paramInt L 0 .w64 % 16 = 0 ∧ paramInt L 8 .w64 % 16 = 0 ∧
              paramInt L 16 .w64 % 16 = 0 ∧ paramInt L 112 .w64 % 16 = 0
  hs_q      : (8 : ℤ) ∣ signedBits .w64 (paramInt L 24 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 48 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 72 .w64)
  hs_k      : (8 : ℤ) ∣ signedBits .w64 (paramInt L 32 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 56 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 80 .w64) ∧
              0 ≤ signedBits .w64 (paramInt L 56 .w64)
  hs_v      : (8 : ℤ) ∣ signedBits .w64 (paramInt L 40 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 64 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 88 .w64) ∧
              0 ≤ signedBits .w64 (paramInt L 64 .w64)
  hs_o      : (8 : ℤ) ∣ signedBits .w64 (paramInt L 128 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 136 .w64) ∧
              (8 : ℤ) ∣ signedBits .w64 (paramInt L 144 .w64)
  h_int176  : ∃ z176, MemRead.intAt? L.param 176 .w32 = some z176 ∧ signedBits .w32 z176 = (sz.B : ℤ)
  hload_240 : MemRead.load L.param 240 .w64 = some (.int (paramInt L 240 .w64))
  hint_240  : MemRead.intAt? L.param 240 .w64 = some (paramInt L 240 .w64)
  hbnd_240  : 0 ≤ paramInt L 240 .w64 ∧ paramInt L 240 .w64 < 2 ^ Width.w64.bits
  hload_248 : MemRead.load L.param 248 .w64 = some (.int (paramInt L 248 .w64))
  hint_248  : MemRead.intAt? L.param 248 .w64 = some (paramInt L 248 .w64)
  hbnd_248  : 0 ≤ paramInt L 248 .w64 ∧ paramInt L 248 .w64 < 2 ^ Width.w64.bits
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hint_180  : MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32)
  hbnd_180  : 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ Width.w32.bits
  hload_184 : MemRead.load L.param 184 .w32 = some (.int (paramInt L 184 .w32))
  hint_184  : MemRead.intAt? L.param 184 .w32 = some (paramInt L 184 .w32)
  hbnd_184  : 0 ≤ paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 2 ^ Width.w32.bits
  hload_264 : MemRead.load L.param 264 .w64 = some (.int (paramInt L 264 .w64))
  hint_264  : MemRead.intAt? L.param 264 .w64 = some (paramInt L 264 .w64)
  hbnd_264  : 0 ≤ paramInt L 264 .w64 ∧ paramInt L 264 .w64 < 2 ^ Width.w64.bits
  hload_188 : MemRead.load L.param 188 .w32 = some (.int (paramInt L 188 .w32))
  hint_188  : MemRead.intAt? L.param 188 .w32 = some (paramInt L 188 .w32)
  hbnd_188  : 0 ≤ paramInt L 188 .w32 ∧ paramInt L 188 .w32 < 2 ^ Width.w32.bits
  hload_344 : MemRead.load L.param 344 .w64 = some (.int (paramInt L 344 .w64))
  hint_344  : MemRead.intAt? L.param 344 .w64 = some (paramInt L 344 .w64)
  hbnd_344  : 0 ≤ paramInt L 344 .w64 ∧ paramInt L 344 .w64 < 2 ^ Width.w64.bits
  hload_352 : MemRead.load L.param 352 .w64 = some (.int (paramInt L 352 .w64))
  hint_352  : MemRead.intAt? L.param 352 .w64 = some (paramInt L 352 .w64)
  hbnd_352  : 0 ≤ paramInt L 352 .w64 ∧ paramInt L 352 .w64 < 2 ^ Width.w64.bits
  hload_360 : MemRead.load L.param 360 .w64 = some (.int (paramInt L 360 .w64))
  hint_360  : MemRead.intAt? L.param 360 .w64 = some (paramInt L 360 .w64)
  hbnd_360  : 0 ≤ paramInt L 360 .w64 ∧ paramInt L 360 .w64 < 2 ^ Width.w64.bits
  hload_368 : MemRead.load L.param 368 .w32 = some (.int (paramInt L 368 .w32))
  hint_368  : MemRead.intAt? L.param 368 .w32 = some (paramInt L 368 .w32)
  hbnd_368  : 0 ≤ paramInt L 368 .w32 ∧ paramInt L 368 .w32 < 2 ^ Width.w32.bits
  hload_0 : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hint_0  : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64)
  hbnd_0  : 0 ≤ paramInt L 0 .w64 ∧ paramInt L 0 .w64 < 2 ^ Width.w64.bits
  hload_24 : MemRead.load L.param 24 .w64 = some (.int (paramInt L 24 .w64))
  hint_24  : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64)
  hbnd_24  : 0 ≤ paramInt L 24 .w64 ∧ paramInt L 24 .w64 < 2 ^ Width.w64.bits
  hload_72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hint_72  : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  hbnd_72  : 0 ≤ paramInt L 72 .w64 ∧ paramInt L 72 .w64 < 2 ^ Width.w64.bits
  hload_48 : MemRead.load L.param 48 .w64 = some (.int (paramInt L 48 .w64))
  hint_48  : MemRead.intAt? L.param 48 .w64 = some (paramInt L 48 .w64)
  hbnd_48  : 0 ≤ paramInt L 48 .w64 ∧ paramInt L 48 .w64 < 2 ^ Width.w64.bits
  hload_8 : MemRead.load L.param 8 .w64 = some (.int (paramInt L 8 .w64))
  hint_8  : MemRead.intAt? L.param 8 .w64 = some (paramInt L 8 .w64)
  hbnd_8  : 0 ≤ paramInt L 8 .w64 ∧ paramInt L 8 .w64 < 2 ^ Width.w64.bits
  hload_32 : MemRead.load L.param 32 .w64 = some (.int (paramInt L 32 .w64))
  hint_32  : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64)
  hbnd_32  : 0 ≤ paramInt L 32 .w64 ∧ paramInt L 32 .w64 < 2 ^ Width.w64.bits
  hload_56 : MemRead.load L.param 56 .w64 = some (.int (paramInt L 56 .w64))
  hint_56  : MemRead.intAt? L.param 56 .w64 = some (paramInt L 56 .w64)
  hbnd_56  : 0 ≤ paramInt L 56 .w64 ∧ paramInt L 56 .w64 < 2 ^ Width.w64.bits
  hload_80 : MemRead.load L.param 80 .w64 = some (.int (paramInt L 80 .w64))
  hint_80  : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64)
  hbnd_80  : 0 ≤ paramInt L 80 .w64 ∧ paramInt L 80 .w64 < 2 ^ Width.w64.bits
  hload_104 : MemRead.load L.param 104 .w32 = some (.int (paramInt L 104 .w32))
  hint_104  : MemRead.intAt? L.param 104 .w32 = some (paramInt L 104 .w32)
  hbnd_104  : 0 ≤ paramInt L 104 .w32 ∧ paramInt L 104 .w32 < 2 ^ Width.w32.bits
  hload_16 : MemRead.load L.param 16 .w64 = some (.int (paramInt L 16 .w64))
  hint_16  : MemRead.intAt? L.param 16 .w64 = some (paramInt L 16 .w64)
  hbnd_16  : 0 ≤ paramInt L 16 .w64 ∧ paramInt L 16 .w64 < 2 ^ Width.w64.bits
  hload_40 : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hint_40  : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  hbnd_40  : 0 ≤ paramInt L 40 .w64 ∧ paramInt L 40 .w64 < 2 ^ Width.w64.bits
  hload_64 : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hint_64  : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hbnd_64  : 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ Width.w64.bits
  hload_88 : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hint_88  : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hbnd_88  : 0 ≤ paramInt L 88 .w64 ∧ paramInt L 88 .w64 < 2 ^ Width.w64.bits
  hload_160 : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hint_160  : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  hbnd_160  : 0 ≤ paramInt L 160 .w64 ∧ paramInt L 160 .w64 < 2 ^ Width.w64.bits
  hload_464 : MemRead.load L.param 464 .w8 = some (.int (paramInt L 464 .w8))
  hint_464  : MemRead.intAt? L.param 464 .w8 = some (paramInt L 464 .w8)
  hbnd_464  : 0 ≤ paramInt L 464 .w8 ∧ paramInt L 464 .w8 < 2 ^ Width.w8.bits
  hload_212 : MemRead.load L.param 212 .w32 = some (.int (paramInt L 212 .w32))
  hint_212  : MemRead.intAt? L.param 212 .w32 = some (paramInt L 212 .w32)
  hbnd_212  : 0 ≤ paramInt L 212 .w32 ∧ paramInt L 212 .w32 < 2 ^ Width.w32.bits
  hload_96 : MemRead.load L.param 96 .w32 = some (.int (paramInt L 96 .w32))
  hint_96  : MemRead.intAt? L.param 96 .w32 = some (paramInt L 96 .w32)
  hbnd_96  : 0 ≤ paramInt L 96 .w32 ∧ paramInt L 96 .w32 < 2 ^ Width.w32.bits
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  hbnd_112  : 0 ≤ paramInt L 112 .w64 ∧ paramInt L 112 .w64 < 2 ^ Width.w64.bits
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hint_136  : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  hbnd_136  : 0 ≤ paramInt L 136 .w64 ∧ paramInt L 136 .w64 < 2 ^ Width.w64.bits
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  hbnd_128  : 0 ≤ paramInt L 128 .w64 ∧ paramInt L 128 .w64 < 2 ^ Width.w64.bits
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  hbnd_144  : 0 ≤ paramInt L 144 .w64 ∧ paramInt L 144 .w64 < 2 ^ Width.w64.bits
  h_batch   : ∀ b : Fin sz.B, BatchFacts L M₀ sz b

set_option maxHeartbeats 16000000 in
private theorem launch_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  have p240 := hL.intParam_facts (off := 240) (w := .w64) (by decide) (by decide)
  have p248 := hL.intParam_facts (off := 248) (w := .w64) (by decide) (by decide)
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p184 := hL.intParam_facts (off := 184) (w := .w32) (by decide) (by decide)
  have p264 := hL.intParam_facts (off := 264) (w := .w64) (by decide) (by decide)
  have p188 := hL.intParam_facts (off := 188) (w := .w32) (by decide) (by decide)
  have p344 := hL.intParam_facts (off := 344) (w := .w64) (by decide) (by decide)
  have p352 := hL.intParam_facts (off := 352) (w := .w64) (by decide) (by decide)
  have p360 := hL.intParam_facts (off := 360) (w := .w64) (by decide) (by decide)
  have p368 := hL.intParam_facts (off := 368) (w := .w32) (by decide) (by decide)
  have p0 := hL.intParam_facts (off := 0) (w := .w64) (by decide) (by decide)
  have p24 := hL.intParam_facts (off := 24) (w := .w64) (by decide) (by decide)
  have p72 := hL.intParam_facts (off := 72) (w := .w64) (by decide) (by decide)
  have p48 := hL.intParam_facts (off := 48) (w := .w64) (by decide) (by decide)
  have p8 := hL.intParam_facts (off := 8) (w := .w64) (by decide) (by decide)
  have p32 := hL.intParam_facts (off := 32) (w := .w64) (by decide) (by decide)
  have p56 := hL.intParam_facts (off := 56) (w := .w64) (by decide) (by decide)
  have p80 := hL.intParam_facts (off := 80) (w := .w64) (by decide) (by decide)
  have p104 := hL.intParam_facts (off := 104) (w := .w32) (by decide) (by decide)
  have p16 := hL.intParam_facts (off := 16) (w := .w64) (by decide) (by decide)
  have p40 := hL.intParam_facts (off := 40) (w := .w64) (by decide) (by decide)
  have p64 := hL.intParam_facts (off := 64) (w := .w64) (by decide) (by decide)
  have p88 := hL.intParam_facts (off := 88) (w := .w64) (by decide) (by decide)
  have p160 := hL.intParam_facts (off := 160) (w := .w64) (by decide) (by decide)
  have p464 := hL.intParam_facts (off := 464) (w := .w8) (by decide) (by decide)
  have p212 := hL.intParam_facts (off := 212) (w := .w32) (by decide) (by decide)
  have p96 := hL.intParam_facts (off := 96) (w := .w32) (by decide) (by decide)
  have p112 := hL.intParam_facts (off := 112) (w := .w64) (by decide) (by decide)
  have p136 := hL.intParam_facts (off := 136) (w := .w64) (by decide) (by decide)
  have p128 := hL.intParam_facts (off := 128) (w := .w64) (by decide) (by decide)
  have p144 := hL.intParam_facts (off := 144) (w := .w64) (by decide) (by decide)
  rcases hL with ⟨hntid, _, hcx_lim, hcy_lim, hcz_lim, _⟩
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_kernel_spec, Spec.Lowering.lower] at hntid hpre
  have hApp_pre : sz.appends = false := by
    cases ha : sz.appends
    · rfl
    · cases hs : decide (1 < sz.Nsplit) <;> rw [ha, hs] at hpre <;> dsimp only at hpre <;> {
        rcases hpre with ⟨_, hLow⟩
        have h39 := hLow _ (List.mem_of_getElem? (i := 39) rfl)
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h39
      }
  have hSplit_pre : decide (1 < sz.Nsplit) = false := by
    cases hs : decide (1 < sz.Nsplit)
    · rfl
    · rw [hApp_pre, hs] at hpre; dsimp only at hpre
      rcases hpre with ⟨_, hLow⟩
      have h79 := hLow _ (List.mem_of_getElem? (i := 79) rfl)
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h79
  rw [hApp_pre, hSplit_pre] at hpre; dsimp only at hpre
  rcases hpre with ⟨hPre, hLow⟩
  have hCap_le : sz.Cap ≤ 131072 := hPre.2.1.2
  have c1  := hLow _ (List.mem_of_getElem? (i := 1)  rfl)
  have c4  := hLow _ (List.mem_of_getElem? (i := 4)  rfl)
  have c17 := hLow _ (List.mem_of_getElem? (i := 17) rfl)
  have c18 := hLow _ (List.mem_of_getElem? (i := 18) rfl)
  have c19 := hLow _ (List.mem_of_getElem? (i := 19) rfl)
  have c20 := hLow _ (List.mem_of_getElem? (i := 20) rfl)
  have c21 := hLow _ (List.mem_of_getElem? (i := 21) rfl)
  have c22 := hLow _ (List.mem_of_getElem? (i := 22) rfl)
  have c35 := hLow _ (List.mem_of_getElem? (i := 35) rfl)
  have c37 := hLow _ (List.mem_of_getElem? (i := 37) rfl)
  have c41 := hLow _ (List.mem_of_getElem? (i := 41) rfl)
  have c42 := hLow _ (List.mem_of_getElem? (i := 42) rfl)
  have c43 := hLow _ (List.mem_of_getElem? (i := 43) rfl)
  have c46 := hLow _ (List.mem_of_getElem? (i := 46) rfl)
  have c50 := hLow _ (List.mem_of_getElem? (i := 50) rfl)
  have c55 := hLow _ (List.mem_of_getElem? (i := 55) rfl)
  have c56 := hLow _ (List.mem_of_getElem? (i := 56) rfl)
  have c57 := hLow _ (List.mem_of_getElem? (i := 57) rfl)
  have c58 := hLow _ (List.mem_of_getElem? (i := 58) rfl)
  have c59 := hLow _ (List.mem_of_getElem? (i := 59) rfl)
  have c60 := hLow _ (List.mem_of_getElem? (i := 60) rfl)
  have c61 := hLow _ (List.mem_of_getElem? (i := 61) rfl)
  have c62 := hLow _ (List.mem_of_getElem? (i := 62) rfl)
  have c63 := hLow _ (List.mem_of_getElem? (i := 63) rfl)
  have c65 := hLow _ (List.mem_of_getElem? (i := 65) rfl)
  have c66 := hLow _ (List.mem_of_getElem? (i := 66) rfl)
  have c77 := hLow _ (List.mem_of_getElem? (i := 77) rfl)
  clear hPre hLow
  simp only [Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none,
    Spec.Shape.forall_index_scalar, Spec.Lowering.absent_bool (𝕜 := 𝕜), Spec.Lowering.srcValue_bool (𝕜 := 𝕜),
    Bool.false_eq_true, ↓reduceIte] at c42 c57 c58 c59
  obtain ⟨_, h42_r1⟩ := eval_and_of_same_one c42
  obtain ⟨h42_465, _⟩ := eval_and_nz h42_r1
  obtain ⟨h57_q, h57_r1⟩ := eval_and_of_same_one c57
  obtain ⟨h57_k, h57_r2⟩ := eval_and_nz h57_r1
  obtain ⟨h57_v, h57_r3⟩ := eval_and_nz h57_r2
  obtain ⟨h57_o, _⟩ := eval_and_nz h57_r3
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0.2.1] at h57_q
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p8.2.1] at h57_k
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p16.2.1] at h57_v
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p112.2.1] at h57_o
  obtain ⟨h58_qb, h58_r1⟩ := eval_and_of_same_one c58
  obtain ⟨h58_qr, h58_r2⟩ := eval_and_nz h58_r1
  obtain ⟨h58_qh, h58_r3⟩ := eval_and_nz h58_r2
  obtain ⟨h58_kb, h58_r4⟩ := eval_and_nz h58_r3
  obtain ⟨h58_kr, h58_r5⟩ := eval_and_nz h58_r4
  obtain ⟨h58_kh, h58_r6⟩ := eval_and_nz h58_r5
  obtain ⟨h58_vb, h58_r7⟩ := eval_and_nz h58_r6
  obtain ⟨h58_vr, h58_r8⟩ := eval_and_nz h58_r7
  obtain ⟨h58_vh, h58_r9⟩ := eval_and_nz h58_r8
  obtain ⟨h58_ob, h58_r10⟩ := eval_and_nz h58_r9
  obtain ⟨h58_or, h58_r11⟩ := eval_and_nz h58_r10
  obtain ⟨h58_oh, _⟩ := eval_and_nz h58_r11
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p24.2.1] at h58_qb
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p48.2.1] at h58_qr
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p72.2.1] at h58_qh
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p32.2.1] at h58_kb
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p56.2.1] at h58_kr
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p80.2.1] at h58_kh
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p40.2.1] at h58_vb
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p64.2.1] at h58_vr
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p88.2.1] at h58_vh
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p128.2.1] at h58_ob
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p136.2.1] at h58_or
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p144.2.1] at h58_oh
  obtain ⟨_, h59_r1⟩ := eval_and_of_same_one c59
  obtain ⟨_, h59_r2⟩ := eval_and_nz h59_r1
  obtain ⟨_, h59_r3⟩ := eval_and_nz h59_r2
  obtain ⟨_, h59_r4⟩ := eval_and_nz h59_r3
  obtain ⟨h59_kr, h59_r5⟩ := eval_and_nz h59_r4
  obtain ⟨_, h59_r6⟩ := eval_and_nz h59_r5
  obtain ⟨_, h59_r7⟩ := eval_and_nz h59_r6
  obtain ⟨h59_vr, _⟩ := eval_and_nz h59_r7
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p56.2.1] at h59_kr
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p64.2.1] at h59_vr
  have h176_some : ∃ z, MemRead.intAt? L.param 176 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 176 .w32 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c17
    · exact ⟨z, rfl⟩
  obtain ⟨z176, h176⟩ := h176_some
  have h100_some : ∃ z, MemRead.intAt? L.param 100 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 100 .w32 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c19
    · exact ⟨z, rfl⟩
  obtain ⟨z100, h100⟩ := h100_some
  have h192_some : ∃ z, MemRead.intAt? L.param 192 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 192 .w32 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c21
    · exact ⟨z, rfl⟩
  obtain ⟨z192, h192⟩ := h192_some
  have h224_0 : MemRead.intAt? L.param 224 .w64 = some 0 := by
    cases h : MemRead.intAt? L.param 224 .w64 with
    | none => exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c60
    | some z =>
      suffices z = 0 by subst this; rfl
      by_contra hne; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h, hne] at c60
  have h232_0 : MemRead.intAt? L.param 232 .w64 = some 0 := by
    cases h : MemRead.intAt? L.param 232 .w64 with
    | none => exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h224_0, h] at c60
    | some z =>
      suffices z = 0 by subst this; rfl
      by_contra hne; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h224_0, h, hne] at c60
  have h465_some : ∃ z, MemRead.intAt? L.param 465 .w8 = some z := by
    rcases h : MemRead.intAt? L.param 465 .w8 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at h42_465
    · exact ⟨z, rfl⟩
  obtain ⟨z465, h465⟩ := h465_some
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h176, p96.2.1, h100, p104.2.1, h192, p184.2.1, p180.2.1, p188.2.1, p264.2.1, p212.2.1]
    at c17 c18 c19 c20 c21 c22 c35 c37 c50 c56 c77
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h224_0, h232_0, p240.2.1, p248.2.1, p184.2.1, p180.2.1, p352.2.1, p368.2.1, p344.2.1, p360.2.1, h176, p464.2.1, h465]
    at c41 c43 c46 c60 c61 c62 c65 c66
  have c18' : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by push_cast at c18 ⊢; exact c18
  obtain ⟨h_h_31, h_h_eq⟩ := signedBits_eq_of_nonneg p96.2.2.1 p96.2.2.2 (by positivity) c18'
  obtain ⟨h_g_31, h_g_eq⟩ := signedBits_eq_of_nonneg p104.2.2.1 p104.2.2.2 (Nat.cast_nonneg sz.G) c20
  obtain ⟨h_cap_31, h_cap_eq⟩ := signedBits_eq_of_nonneg p184.2.2.1 p184.2.2.2 (Nat.cast_nonneg sz.Cap) c22
  obtain ⟨h_knew_31, h_knew_eq⟩ := signedBits_eq_of_nonneg p188.2.2.1 p188.2.2.2 (by decide) c37.2
  simp only [Width.bits, Nat.reduceSub] at h_h_31 h_g_31 h_cap_31 h_knew_31
  rw [h_h_eq] at h_h_31; rw [h_g_eq] at h_g_31; rw [h_cap_eq] at h_cap_31
  rw [c19] at c50
  have h_hk_pos : 0 < sz.Hk := by omega
  have h_d_eq : sz.D = 128 := by omega
  have h_nsplit_eq : sz.Nsplit = 1 := by omega
  have h464_0 : paramInt L 464 .w8 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false, false_and] at c43
  have h465_z0 : z465 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte, h464_0, zero_ne_one, false_and, not_false_eq_true] at c46
    simp at c46
  subst h465_z0
  have h_pbs_sb : 0 ≤ signedBits .w32 (paramInt L 368 .w32) := c62
  obtain ⟨h_pbs_31, h_pbs_eq⟩ := (signedBits_nonneg_iff_of_fits p368.2.2.1 p368.2.2.2).mp h_pbs_sb
  simp only [Width.bits, Nat.reduceSub] at h_pbs_31
  have h_emn : MemRead.intAt? L.param 224 .w64 = some 0 ∧ MemRead.intAt? L.param 232 .w64 = some 0 ∧
      paramInt L 240 .w64 = 0 ∧ paramInt L 248 .w64 = 0 ∧
      paramInt L 184 .w32 % 128 = 0 ∧ paramInt L 180 .w32 % 64 = 0 := by
    rcases c60 with ⟨hlp, hsu, hmk, hmq⟩
    rw [c22] at hmk
    have hm_k : paramInt L 184 .w32 % 128 = 0 := by
      have : (128 : ℤ) ∣ (sz.Cap : ℤ) := hmk
      rw [h_cap_eq]; exact Int.emod_eq_zero_of_dvd this
    have hm_q : paramInt L 180 .w32 % 64 = 0 := by
      have hd64 : (64 : ℤ) ∣ paramInt L 180 .w32 := (dvd_signedBits_w32 (by decide)).mp hmq
      exact Int.emod_eq_zero_of_dvd hd64
    exact ⟨h224_0, h232_0, hlp, hsu, hm_k, hm_q⟩
  rw [c17, c18] at c77
  have hgy_eq : L.nctaid.y = sz.B := by omega
  have hgz_eq : L.nctaid.z = sz.Hk * sz.G := by omega
  have h_b_31 : (sz.B : ℤ) < 2 ^ 31 := by omega
  have h_pbs_facts : 0 ≤ paramInt L 368 .w32 ∧ paramInt L 368 .w32 < 2 ^ 31 ∧
      (paramInt L 352 .w64 ≠ 0 →
        0 < paramInt L 368 .w32 ∧ (256 : ℤ) ∣ paramInt L 368 .w32 ∧
        paramInt L 344 .w64 = 0 ∧ 0 ≤ signedBits .w64 (paramInt L 360 .w64) ∧
        (paramInt L 360 .w64 < 2 ^ 63) ∧
        paramInt L 352 .w64 + (((sz.B : ℤ) - 1) * signedBits .w64 (paramInt L 360 .w64) +
          ((sz.Cap : ℤ) + paramInt L 368 .w32 - 1) / paramInt L 368 .w32) * 4 ≤ 2 ^ 64) := by
    refine ⟨p368.2.2.1, h_pbs_31, fun h352 => ?_⟩
    simp only [h352, ↓reduceIte, ne_eq, not_false_eq_true, true_and, or_false] at c41 c61 c65
    rw [h_pbs_eq] at c41 c65
    have h41_ab : 0 < paramInt L 368 .w32 ∧ (256 : ℤ) ∣ paramInt L 368 .w32 := by
      split_ifs at c41 with h41_1 h41_2 <;> simp at c41
      exact ⟨by omega, h41_2⟩
    have h61_ab : paramInt L 344 .w64 = 0 ∧ 0 ≤ signedBits .w64 (paramInt L 360 .w64) := by
      split_ifs at c61 with h61_1 h61_2 h61_3 <;> simp at c61
      exact ⟨by omega, h61_3⟩
    rw [c17, c22] at c65
    have h_pbs_ne : paramInt L 368 .w32 ≠ 0 := by omega
    have h65_le : paramInt L 352 .w64 + (((sz.B : ℤ) - 1) * signedBits .w64 (paramInt L 360 .w64) +
        ((sz.Cap : ℤ) + paramInt L 368 .w32 - 1).tdiv (paramInt L 368 .w32)) * 4 ≤ 18446744073709551616 := by
      simp only [h_pbs_ne, ↓reduceIte] at c65
      split_ifs at c65 with hle <;> simp at c65
      linarith
    have htdiv_eq : ((sz.Cap : ℤ) + paramInt L 368 .w32 - 1).tdiv (paramInt L 368 .w32) =
        ((sz.Cap : ℤ) + paramInt L 368 .w32 - 1) / paramInt L 368 .w32 :=
      Int.tdiv_eq_ediv_of_nonneg (by omega)
    rw [htdiv_eq] at h65_le
    obtain ⟨h360_63, _⟩ := (signedBits_nonneg_iff_of_fits p360.2.2.1 p360.2.2.2).mp h61_ab.2
    simp only [Width.bits, Nat.reduceSub] at h360_63
    exact ⟨h41_ab.1, h41_ab.2, h61_ab.1, h61_ab.2, h360_63, by linarith⟩
  have h_batch_and_180 : ∀ b : Fin sz.B, BatchFacts L M₀ sz b ∧ (0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31) := by
    intro b
    have h1b := c1 ⟨b, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h224_0, p180.2.1] at h1b
    obtain ⟨h180_31, h180_eq⟩ := signedBits_eq_of_nonneg p180.2.2.1 p180.2.2.2 (Nat.cast_nonneg _) h1b
    simp only [Width.bits, Nat.reduceSub] at h180_31
    have hq_eq : (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 := h180_eq.symm
    have h55b := c55 ⟨b, ⟨⟩⟩
    have hcbi_all : (0 ≤ batchCacheIdx L M₀ b.1 ∧ batchCacheIdx L M₀ b.1 < 2 ^ 31) ∧
        (paramInt L 344 .w64 ≠ 0 →
          paramInt L 344 .w64 + 4 * (b.1 : ℤ) + 4 ≤ 2 ^ 64 ∧
          MemRead.load M₀ (paramInt L 344 .w64 + 4 * (b.1 : ℤ)).toNat .w32 = some (.int (batchCacheIdx L M₀ b.1))) := by
      by_cases h344 : paramInt L 344 .w64 = 0
      · simp only [batchCacheIdx, h344, ↓reduceIte, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
        exact ⟨Nat.cast_nonneg _, by have := b.2; omega⟩
      · have c66' : paramInt L 344 .w64 + (sz.B : ℤ) * 4 ≤ 18446744073709551616 := by
          rcases c66 with ⟨_, hc⟩ | h0
          · rw [c17] at hc; exact hc
          · exact absurd h0 h344
        have ha_nn : ¬ (paramInt L 344 .w64 + (b.1 : ℤ) * 4 < 0) := by have := p344.2.2.1; omega
        rcases h_iat : MemRead.intAt? M₀ (paramInt L 344 .w64 + (b.1 : ℤ) * 4).toNat .w32 with _ | zcbi
        · exfalso
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p344.2.1, h344, ha_nn, h_iat] at h55b
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p344.2.1, h344, ha_nn, h_iat] at h55b
          have hz_fits := load_of_intAt?_fits hM h_iat
          have hz_nn : 0 ≤ signedBits .w32 zcbi := h55b
          obtain ⟨hz_31, hz_sb⟩ := (signedBits_nonneg_iff_of_fits hz_fits.2.1 hz_fits.2.2).mp hz_nn
          simp only [Width.bits, Nat.reduceSub] at hz_31
          have heq_a : (paramInt L 344 .w64 + 4 * (b.1 : ℤ)).toNat = (paramInt L 344 .w64 + (b.1 : ℤ) * 4).toNat := by congr 1; ring
          have hcbi_eq : batchCacheIdx L M₀ b.1 = zcbi := by simp [batchCacheIdx, h344, heq_a, h_iat, hz_sb]
          rw [hcbi_eq]
          have hbz : (b.1 : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast b.2
          exact ⟨⟨hz_fits.2.1, hz_31⟩, fun _ => ⟨by linarith [c66', hbz], by rw [heq_a]; exact hz_fits.1⟩⟩
    have hbt_all : ∀ (q : Nat), paramInt L 352 .w64 ≠ 0 → (q : ℤ) * paramInt L 368 .w32 < (sz.Cap : ℤ) →
        0 ≤ pageEntry L M₀ b.1 q ∧ pageEntry L M₀ b.1 q < 2 ^ 31 ∧
        0 ≤ paramInt L 352 .w64 + ((b.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4 ∧
        paramInt L 352 .w64 + ((b.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4 < 2 ^ 64 ∧
        MemRead.load M₀ (paramInt L 352 .w64 + ((b.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4).toNat .w32 =
          some (.int (pageEntry L M₀ b.1 q)) := by
      intro q h352 hq_lt
      obtain ⟨hpbs_pos, hpbs_dvd, _, h360_nn, _, hbt_top⟩ := h_pbs_facts.2.2 h352
      have hq_cap : q < sz.Cap := by
        have hq_le : (q : ℤ) ≤ (q : ℤ) * paramInt L 368 .w32 :=
          le_mul_of_one_le_right (Nat.cast_nonneg q) (by omega)
        omega
      have h4bq := c4 ⟨b, ⟨q, hq_cap⟩, ⟨⟩⟩
      have h63bq := c63 ⟨b, ⟨q, hq_cap⟩, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, Spec.trigger] at h63bq
      have hbt_nn : 0 ≤ i.block_table b ⟨q, hq_cap⟩ := by
        by_contra h; simp [h] at h63bq
      have ha_nn : ¬ (paramInt L 352 .w64 + ((b.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4 < 0) := by
        have hmul_nn : 0 ≤ (b.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) :=
          mul_nonneg (Nat.cast_nonneg _) h360_nn
        have := p352.2.2.1; omega
      have hq_lt_sb : (q : ℤ) * signedBits .w32 (paramInt L 368 .w32) < signedBits .w32 (paramInt L 184 .w32) := by
        rw [h_pbs_eq, c22]; exact hq_lt
      rcases h_iat : MemRead.intAt? M₀ (paramInt L 352 .w64 + ((b.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4).toNat .w32 with _ | zbt
      · exfalso
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          p352.2.1, p360.2.1, p368.2.1, p184.2.1, h352, hq_lt_sb, ha_nn, h_iat] at h4bq
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          p352.2.1, p360.2.1, p368.2.1, p184.2.1, h352, hq_lt_sb, ha_nn, h_iat] at h4bq
        have hz_fits := load_of_intAt?_fits hM h_iat
        have hz_nn : 0 ≤ signedBits .w32 zbt := by linarith [h4bq, hbt_nn]
        obtain ⟨hz_31, hz_sb⟩ := (signedBits_nonneg_iff_of_fits hz_fits.2.1 hz_fits.2.2).mp hz_nn
        simp only [Width.bits, Nat.reduceSub] at hz_31
        have hpe_eq : pageEntry L M₀ b.1 q = zbt := by simp [pageEntry, h_iat, hz_sb]
        have hbz : (b.1 : ℤ) ≤ (sz.B : ℤ) - 1 := by have := b.2; omega
        have hq_div : (q : ℤ) + 1 ≤ ((sz.Cap : ℤ) + paramInt L 368 .w32 - 1) / paramInt L 368 .w32 := by
          have : ((q : ℤ) + 1) * paramInt L 368 .w32 ≤ (sz.Cap : ℤ) + paramInt L 368 .w32 - 1 := by linarith [hq_lt]
          exact (Int.le_ediv_iff_mul_le hpbs_pos).mpr this
        have hbmul : (b.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) ≤ ((sz.B : ℤ) - 1) * signedBits .w64 (paramInt L 360 .w64) :=
          mul_le_mul_of_nonneg_right hbz h360_nn
        have haddr_lt : paramInt L 352 .w64 + ((b.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4 < 2 ^ 64 := by
          linarith
        rw [hpe_eq]
        exact ⟨hz_fits.2.1, hz_31, by omega, haddr_lt, hz_fits.1⟩
    exact ⟨⟨hq_eq, hcbi_all.1, hcbi_all.2, hbt_all⟩, p180.2.2.1, h180_31⟩
  exact {
    hcx_lim := hcx_lim, hcy_lim := hcy_lim, hcz_lim := hcz_lim,
    hgx := c77.1, hgy := hgy_eq, hgz := hgz_eq,
    h_appends := hApp_pre, h_nsplit := h_nsplit_eq,
    h_cap := ⟨h_cap_eq, hCap_le⟩, h_d := h_d_eq,
    h_b := h_b_31, h_h := ⟨h_h_eq, h_h_31⟩, h_g := ⟨h_g_eq, h_g_31⟩, h_hk_pos := h_hk_pos,
    h_p180 := fun hb => (h_batch_and_180 ⟨0, hb⟩).2,
    h_even_mn := h_emn, h_p264 := ⟨c37.1, h_knew_eq⟩,
    h_lse_fl := ⟨h464_0, h465⟩, h_pbs := h_pbs_facts,
    hp_align := ⟨Int.emod_eq_zero_of_dvd h57_q, Int.emod_eq_zero_of_dvd h57_k, Int.emod_eq_zero_of_dvd h57_v, Int.emod_eq_zero_of_dvd h57_o⟩,
    hs_q := ⟨h58_qb, h58_qr, h58_qh⟩,
    hs_k := ⟨h58_kb, h58_kr, h58_kh, h59_kr⟩,
    hs_v := ⟨h58_vb, h58_vr, h58_vh, h59_vr⟩,
    hs_o := ⟨h58_ob, h58_or, h58_oh⟩,
    h_int176 := ⟨z176, h176, c17⟩,
    hload_240 := p240.1, hint_240 := p240.2.1, hbnd_240 := p240.2.2
    hload_248 := p248.1, hint_248 := p248.2.1, hbnd_248 := p248.2.2
    hload_180 := p180.1, hint_180 := p180.2.1, hbnd_180 := p180.2.2
    hload_184 := p184.1, hint_184 := p184.2.1, hbnd_184 := p184.2.2
    hload_264 := p264.1, hint_264 := p264.2.1, hbnd_264 := p264.2.2
    hload_188 := p188.1, hint_188 := p188.2.1, hbnd_188 := p188.2.2
    hload_344 := p344.1, hint_344 := p344.2.1, hbnd_344 := p344.2.2
    hload_352 := p352.1, hint_352 := p352.2.1, hbnd_352 := p352.2.2
    hload_360 := p360.1, hint_360 := p360.2.1, hbnd_360 := p360.2.2
    hload_368 := p368.1, hint_368 := p368.2.1, hbnd_368 := p368.2.2
    hload_0 := p0.1, hint_0 := p0.2.1, hbnd_0 := p0.2.2
    hload_24 := p24.1, hint_24 := p24.2.1, hbnd_24 := p24.2.2
    hload_72 := p72.1, hint_72 := p72.2.1, hbnd_72 := p72.2.2
    hload_48 := p48.1, hint_48 := p48.2.1, hbnd_48 := p48.2.2
    hload_8 := p8.1, hint_8 := p8.2.1, hbnd_8 := p8.2.2
    hload_32 := p32.1, hint_32 := p32.2.1, hbnd_32 := p32.2.2
    hload_56 := p56.1, hint_56 := p56.2.1, hbnd_56 := p56.2.2
    hload_80 := p80.1, hint_80 := p80.2.1, hbnd_80 := p80.2.2
    hload_104 := p104.1, hint_104 := p104.2.1, hbnd_104 := p104.2.2
    hload_16 := p16.1, hint_16 := p16.2.1, hbnd_16 := p16.2.2
    hload_40 := p40.1, hint_40 := p40.2.1, hbnd_40 := p40.2.2
    hload_64 := p64.1, hint_64 := p64.2.1, hbnd_64 := p64.2.2
    hload_88 := p88.1, hint_88 := p88.2.1, hbnd_88 := p88.2.2
    hload_160 := p160.1, hint_160 := p160.2.1, hbnd_160 := p160.2.2
    hload_464 := p464.1, hint_464 := p464.2.1, hbnd_464 := p464.2.2
    hload_212 := p212.1, hint_212 := p212.2.1, hbnd_212 := p212.2.2
    hload_96 := p96.1, hint_96 := p96.2.1, hbnd_96 := p96.2.2
    hload_112 := p112.1, hint_112 := p112.2.1, hbnd_112 := p112.2.2
    hload_136 := p136.1, hint_136 := p136.2.1, hbnd_136 := p136.2.2
    hload_128 := p128.1, hint_128 := p128.2.1, hbnd_128 := p128.2.2
    hload_144 := p144.1, hint_144 := p144.2.1, hbnd_144 := p144.2.2,
    h_batch := fun b => (h_batch_and_180 b).1
  }
/-! ## 5. View Layout Evaluation Lemmas (`q`, `state.k`, `state.v`, `o`, `softmax_lse`) -/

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
            (bi * signedBits .w64 (paramInt L 24 .w64) +
             ii * signedBits .w64 (paramInt L 48 .w64) +
             hi * signedBits .w64 (paramInt L 72 .w64) + di) * 2) (.float .bf16))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec] at hlay
  rw [F.h_appends, show decide (1 < sz.Nsplit) = false by rw [F.h_nsplit]; decide] at hlay; dsimp only at hlay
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
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hint_0, F.h_even_mn.1, F.hint_24, F.hint_48, F.hint_72]

set_option maxHeartbeats 8000000 in
private theorem eval_kv_in_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : (memSpec (𝕜 := 𝕜)).State sz} {i_in : (memSpec (𝕜 := 𝕜)).In sz}
    (F : PreFacts L M₀ sz) (vw : Nat) (hvw : vw = 15 ∨ vw = 16)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    let p_off := if vw = 15 then 8 else 16
    let b_off := if vw = 15 then 32 else 40
    let r_off := if vw = 15 then 56 else 64
    let h_off := if vw = 15 then 80 else 88
    ∃ view, layout.inputs[vw]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ bi pi gi di : ℤ,
        view.shape.InShape [bi, pi, gi, di] ↔
          (0 ≤ bi ∧ bi < sz.B) ∧ (0 ≤ pi ∧ pi < sz.Cap) ∧
          (0 ≤ gi ∧ gi < sz.Hk) ∧ (0 ≤ di ∧ di < sz.D)) ∧
      (∀ e : Spec.Shape.Index view.shape,
        ∃ x : ExtReal 𝕜, (⌞(view.tensor (s_st, i_in))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (bi pi gi di : ℤ),
        Spec.Shape.Index.toInts e = [bi, pi, gi, di] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L p_off .w64 +
            ((if paramInt L 352 .w64 = 0 then
                batchCacheIdx L M₀ bi.toNat * signedBits .w64 (paramInt L b_off .w64) +
                pi * signedBits .w64 (paramInt L r_off .w64)
              else
                pageEntry L M₀ bi.toNat (pi / paramInt L 368 .w32) * signedBits .w64 (paramInt L b_off .w64) +
                (pi % paramInt L 368 .w32) * signedBits .w64 (paramInt L r_off .w64)) +
             gi * signedBits .w64 (paramInt L h_off .w64) + di) * 2) (.float .bf16))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec] at hlay
  rw [F.h_appends, show decide (1 < sz.Nsplit) = false by rw [F.h_nsplit]; decide] at hlay; dsimp only at hlay
  injection hlay with hl; subst hl
  have hs368 : signedBits .w32 (paramInt L 368 .w32) = paramInt L 368 .w32 := signedBits_w32_of_lt F.h_pbs.2.1
  rcases hvw with rfl | rfl
  · refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
    · intro bi pi gi di
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hp, hg, hd⟩ => ⟨hb, hp, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
             fun ⟨hb, hp, hg, hd⟩ => ⟨hb, hp, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
    · intro ⟨b_f, p_f, g_f, d_f, ⟨⟩⟩
      exact ⟨((s_st.k b_f p_f g_f d_f : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩
    · intro ⟨b_f, p_f, g_f, d_f, ⟨⟩⟩ bi pi gi di he
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      simp only [↓reduceIte, Int.toNat_natCast]
      have bf := F.h_batch b_f
      by_cases h352 : paramInt L 352 .w64 = 0
      · simp only [h352, ↓reduceIte]
        by_cases h344 : paramInt L 344 .w64 = 0
        · have hcbi : batchCacheIdx L M₀ b_f.1 = (b_f.1 : ℤ) := by simp [batchCacheIdx, h344]
          rw [hcbi]
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            F.hint_8, F.hint_352, F.h_even_mn.2.1, F.hint_344, F.hint_32, F.hint_56, F.hint_80, h352, h344]
        · have hp_cbi : ¬ (paramInt L 344 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_344.1; omega
          have heq_a : (paramInt L 344 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 344 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
          have hiat : MemRead.intAt? M₀ (paramInt L 344 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchCacheIdx L M₀ b_f.1) := by
            rw [heq_a]; simp [MemRead.intAt?, (bf.hcbi_cell h344).2]
          have hsc := signedBits_w32_of_lt bf.hcbi_bnd.2
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            F.hint_8, F.hint_352, F.h_even_mn.2.1, F.hint_344, F.hint_32, F.hint_56, F.hint_80, h352, h344, hp_cbi, hiat, hsc]
      · simp only [h352, ↓reduceIte]
        have ⟨hpbs_pos, _, _, h360_nn, _, _⟩ := F.h_pbs.2.2 h352
        have hq_nn : 0 ≤ (p_f.1 : ℤ) / paramInt L 368 .w32 := Int.ediv_nonneg (Nat.cast_nonneg _) (le_of_lt hpbs_pos)
        let qn : Nat := ((p_f.1 : ℤ) / paramInt L 368 .w32).toNat
        have hqn_eq : (qn : ℤ) = (p_f.1 : ℤ) / paramInt L 368 .w32 := Int.toNat_of_nonneg hq_nn
        have hq_lt : (qn : ℤ) * paramInt L 368 .w32 < (sz.Cap : ℤ) := by
          rw [hqn_eq]
          have h1 : (p_f.1 : ℤ) / paramInt L 368 .w32 * paramInt L 368 .w32 ≤ (p_f.1 : ℤ) := by
            have := Int.emod_nonneg (p_f.1 : ℤ) (by omega : paramInt L 368 .w32 ≠ 0)
            have := Int.emod_add_mul_ediv (p_f.1 : ℤ) (paramInt L 368 .w32); linarith
          have hp2 : (p_f.1 : ℤ) < (sz.Cap : ℤ) := by exact_mod_cast p_f.2
          linarith
        obtain ⟨hpe0, hpe31, haddr0, _, hld_bt⟩ := bf.hbt_cell qn h352 hq_lt
        rw [hqn_eq] at hpe0 hpe31 haddr0 hld_bt
        have ha_nn : ¬ (paramInt L 352 .w64 + ((b_f.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (p_f.1 : ℤ) / paramInt L 368 .w32) * 4 < 0) := by omega
        have hiat : MemRead.intAt? M₀ (paramInt L 352 .w64 + ((b_f.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (p_f.1 : ℤ) / paramInt L 368 .w32) * 4).toNat .w32 =
            some (pageEntry L M₀ b_f.1 ((p_f.1 : ℤ) / paramInt L 368 .w32)) := by
          simp [MemRead.intAt?, hld_bt]
        have hsc := signedBits_w32_of_lt hpe31
        have hpbs_ne : paramInt L 368 .w32 ≠ 0 := by omega
        have htdiv : (p_f.1 : ℤ).tdiv (paramInt L 368 .w32) = (p_f.1 : ℤ) / paramInt L 368 .w32 :=
          Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _)
        have htmod : (p_f.1 : ℤ).tmod (paramInt L 368 .w32) = (p_f.1 : ℤ) % paramInt L 368 .w32 :=
          Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _)
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_8, F.hint_352, F.hint_360, F.hint_368, F.hint_32, F.hint_56, F.hint_80,
          h352, hs368, hpbs_ne, htdiv, htmod, ha_nn, hiat, hsc]
  · refine ⟨_, rfl, _, rfl, ?_, ?_, ?_⟩
    · intro bi pi gi di
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
      exact ⟨fun ⟨hb, hp, hg, hd⟩ => ⟨hb, hp, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩,
             fun ⟨hb, hp, hg, hd⟩ => ⟨hb, hp, hg, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩⟩
    · intro ⟨b_f, p_f, g_f, d_f, ⟨⟩⟩
      exact ⟨((s_st.v b_f p_f g_f d_f : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩
    · intro ⟨b_f, p_f, g_f, d_f, ⟨⟩⟩ bi pi gi di he
      simp only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      simp only [show ¬ (16 = 15) by decide, ↓reduceIte, Int.toNat_natCast]
      have bf := F.h_batch b_f
      by_cases h352 : paramInt L 352 .w64 = 0
      · simp only [h352, ↓reduceIte]
        by_cases h344 : paramInt L 344 .w64 = 0
        · have hcbi : batchCacheIdx L M₀ b_f.1 = (b_f.1 : ℤ) := by simp [batchCacheIdx, h344]
          rw [hcbi]
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            F.hint_16, F.hint_352, F.h_even_mn.2.1, F.hint_344, F.hint_40, F.hint_64, F.hint_88, h352, h344]
        · have hp_cbi : ¬ (paramInt L 344 .w64 + (b_f : ℤ) * 4 < 0) := by have := F.hbnd_344.1; omega
          have heq_a : (paramInt L 344 .w64 + (b_f : ℤ) * 4).toNat = (paramInt L 344 .w64 + 4 * (b_f.1 : ℤ)).toNat := by congr 1; ring
          have hiat : MemRead.intAt? M₀ (paramInt L 344 .w64 + (b_f : ℤ) * 4).toNat .w32 = some (batchCacheIdx L M₀ b_f.1) := by
            rw [heq_a]; simp [MemRead.intAt?, (bf.hcbi_cell h344).2]
          have hsc := signedBits_w32_of_lt bf.hcbi_bnd.2
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            F.hint_16, F.hint_352, F.h_even_mn.2.1, F.hint_344, F.hint_40, F.hint_64, F.hint_88, h352, h344, hp_cbi, hiat, hsc]
      · simp only [h352, ↓reduceIte]
        have ⟨hpbs_pos, _, _, h360_nn, _, _⟩ := F.h_pbs.2.2 h352
        have hq_nn : 0 ≤ (p_f.1 : ℤ) / paramInt L 368 .w32 := Int.ediv_nonneg (Nat.cast_nonneg _) (le_of_lt hpbs_pos)
        let qn : Nat := ((p_f.1 : ℤ) / paramInt L 368 .w32).toNat
        have hqn_eq : (qn : ℤ) = (p_f.1 : ℤ) / paramInt L 368 .w32 := Int.toNat_of_nonneg hq_nn
        have hq_lt : (qn : ℤ) * paramInt L 368 .w32 < (sz.Cap : ℤ) := by
          rw [hqn_eq]
          have h1 : (p_f.1 : ℤ) / paramInt L 368 .w32 * paramInt L 368 .w32 ≤ (p_f.1 : ℤ) := by
            have := Int.emod_nonneg (p_f.1 : ℤ) (by omega : paramInt L 368 .w32 ≠ 0)
            have := Int.emod_add_mul_ediv (p_f.1 : ℤ) (paramInt L 368 .w32); linarith
          have hp2 : (p_f.1 : ℤ) < (sz.Cap : ℤ) := by exact_mod_cast p_f.2
          linarith
        obtain ⟨hpe0, hpe31, haddr0, _, hld_bt⟩ := bf.hbt_cell qn h352 hq_lt
        rw [hqn_eq] at hpe0 hpe31 haddr0 hld_bt
        have ha_nn : ¬ (paramInt L 352 .w64 + ((b_f.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (p_f.1 : ℤ) / paramInt L 368 .w32) * 4 < 0) := by omega
        have hiat : MemRead.intAt? M₀ (paramInt L 352 .w64 + ((b_f.1 : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (p_f.1 : ℤ) / paramInt L 368 .w32) * 4).toNat .w32 =
            some (pageEntry L M₀ b_f.1 ((p_f.1 : ℤ) / paramInt L 368 .w32)) := by
          simp [MemRead.intAt?, hld_bt]
        have hsc := signedBits_w32_of_lt hpe31
        have hpbs_ne : paramInt L 368 .w32 ≠ 0 := by omega
        have htdiv : (p_f.1 : ℤ).tdiv (paramInt L 368 .w32) = (p_f.1 : ℤ) / paramInt L 368 .w32 :=
          Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _)
        have htmod : (p_f.1 : ℤ).tmod (paramInt L 368 .w32) = (p_f.1 : ℤ) % paramInt L 368 .w32 :=
          Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _)
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          F.hint_16, F.hint_352, F.hint_360, F.hint_368, F.hint_40, F.hint_64, F.hint_88,
          h352, hs368, hpbs_ne, htdiv, htmod, ha_nn, hiat, hsc]

set_option maxHeartbeats 8000000 in
private theorem eval_o_view {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.outputs[0]? = some view ∧ ∃ (f_layout : view.shape.Tensor Layout.Expr),
      view.f_layout = some f_layout ∧
      (∀ si bi hi ii di : ℤ,
        view.shape.InShape [si, bi, hi, ii, di] ↔
          (0 ≤ si ∧ si < sz.Nsplit) ∧
          ∃ hb : 0 ≤ bi ∧ bi < sz.B,
            (0 ≤ hi ∧ hi < sz.Hk * sz.G) ∧
            (0 ≤ ii ∧ ii < sz.seqlen_q ⟨bi.toNat, by omega⟩) ∧
            (0 ≤ di ∧ di < sz.D)) ∧
      (∀ (e : Spec.Shape.Index view.shape) (si bi hi ii di : ℤ),
        Spec.Shape.Index.toInts e = [si, bi, hi, ii, di] →
        eval binding params L M₀ (view.shape.at view.var e + view.shape.at f_layout e) =
          some (.pointer (paramInt L 112 .w64 +
            (bi * signedBits .w64 (paramInt L 128 .w64) +
             ii * signedBits .w64 (paramInt L 136 .w64) +
             hi * signedBits .w64 (paramInt L 144 .w64) + di) * 2) (.float .bf16))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec] at hlay
  rw [F.h_appends, show decide (1 < sz.Nsplit) = false by rw [F.h_nsplit]; decide] at hlay; dsimp only at hlay
  injection hlay with hl; subst hl
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro si bi hi ii di
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
    constructor
    · rintro ⟨hs, hb, hh, hi', hd⟩
      exact ⟨hs, hb, hh, hi', by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩
    · rintro ⟨hs, hb, hh, hi', hd⟩
      exact ⟨hs, hb, hh, hi', by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hd⟩
  · intro ⟨s_f, b_f, h_f, i_f, d_f, ⟨⟩⟩ si bi hi ii di he
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
    rcases he with ⟨rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hint_112, F.h_even_mn.1, F.hint_128, F.hint_136, F.hint_144]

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
            ((bi * (sz.Hk * sz.G : ℤ) + hi) * paramInt L 180 .w32 + ii) * 4) (.float .fp32))) := by
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec] at hlay
  rw [F.h_appends, show decide (1 < sz.Nsplit) = false by rw [F.h_nsplit]; decide] at hlay; dsimp only at hlay
  injection hlay with hl; subst hl
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro bi hi ii
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil, and_true]
    constructor
    · rintro ⟨hb, hh, hi'⟩
      exact ⟨hb, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hi'⟩
    · rintro ⟨hb, hh, hi'⟩
      exact ⟨hb, hh, by simpa [Spec.Shape.inShape_dim_cons, Spec.Shape.inShape_scalar_nil] using hi'⟩
  · intro ⟨b_f, h_f, i_f, ⟨⟩⟩ bi hi ii he
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts_dim, Spec.Shape.Index.toInts_scalar, List.cons.injEq, and_true] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
    have hs96 : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by rw [F.h_h.1]; exact signedBits_w32_of_lt F.h_h.2
    have hs180 := signedBits_w32_of_lt (F.h_p180 b_f.pos).2
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hint_160, F.h_lse_fl.2, F.hint_464, F.h_lse_fl.1, F.hint_96, F.hint_180, hs96, hs180]

/-! ## 6. Shared Spine, Loop, Base Address, & Paged-KV Lemmas -/

private structure SpineFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (cid : Dim3) (t : Nat)
    (env : Var → Option (Val 𝕜)) : Prop where
  hcy_lt  : cid.y < sz.B
  hq_lt   : 64 * (cid.x : ℤ) < paramInt L 180 .w32
  ht0     : evalInt env M₀ t0 = some (64 * (cid.x : ℤ))
  ht1     : evalInt env M₀ t1 = some 1
  ht10    : evalInt env M₀ t10 = some ((sz.Cap / 128 : ℕ) : ℤ)
  ht11    : evalInt env M₀ t11 = some (if 0 < sz.Cap then 1 else 0)
  ht12    : evalInt env M₀ t12 = some (if 0 < sz.Cap then 1 else 0)
  ht17    : evalInt env M₀ t17 = some (paramInt L 180 .w32 - 64 * (cid.x : ℤ))
  ht20    : evalInt env M₀ t20 = some (cid.y : ℤ)
  ht21    : evalInt env M₀ t21 = some (cid.z : ℤ)
  ht22    : evalInt env M₀ t22 = some (64 * (cid.x : ℤ))
  ht35    : evalInt env M₀ t35 = some (64 * (cid.x : ℤ))
  ht37    : evalInt env M₀ t37 = some (cid.y : ℤ)
  ht38    : evalInt env M₀ t38 = some (cid.z : ℤ)
  ht94    : evalInt env M₀ t94 = some (if sz.Cap = 0 then 1 else 0)
  ht100   : evalInt env M₀ t100 = some (if paramInt L 344 .w64 = 0 then 1 else 0)
  ht102   : evalInt env M₀ t102 = some (if paramInt L 352 .w64 = 0 then 1 else 0)
  ht103   : evalInt env M₀ t103 = some (if paramInt L 352 .w64 ≠ 0 then 1 else 0)
  ht110   : evalInt env M₀ t110 = some ((sz.Cap / 128 : ℕ) : ℤ)
  ht111   : evalInt env M₀ t111 = some ((sz.Cap / 128 : ℕ) : ℤ)
  ht119   : evalInt env M₀ t119 = some (64 * (cid.x : ℤ))
  ht133   : evalInt env M₀ t133 = some (batchCacheIdx L M₀ cid.y)
  ht134   : evalInt env M₀ t134 = some 0
  ht136   : evalInt env M₀ t136 = some ((cid.z / sz.G : ℕ) : ℤ)
  ht137   : evalInt env M₀ t137 = some ((cid.z / sz.G : ℕ) : ℤ)
  ht143   : evalInt env M₀ t143 = some (if paramInt L 352 .w64 = 0 ∧ paramInt L 344 .w64 = 0 then 1 else 0)
  ht144   : evalInt env M₀ t144 = some (cid.y : ℤ)
  ht146   : evalInt env M₀ t146 = some (if paramInt L 352 .w64 ≠ 0 ∧ paramInt L 344 .w64 = 0 then 1 else 0)
  ht147   : evalInt env M₀ t147 = some (paramInt L 368 .w32)
  ht150   : evalInt env M₀ t150 = some ((sz.Cap / 128 : ℕ) * 128 : ℤ)
  ht152   : evalInt env M₀ t152 = some ((cid.z / sz.G : ℕ) : ℤ)
  ht184   : evalInt env M₀ t184 = some (if paramInt L 352 .w64 ≠ 0 then 1 else 0)
  ht198   : evalInt env M₀ t198 = some (paramInt L 368 .w32)
  ht269   : evalInt env M₀ t269 = some ((sz.Cap / 128 : ℕ) * 128 : ℤ)

set_option maxHeartbeats 8000000 in
private theorem eval_spine_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) :
    evalInt env M₀ t0 = some (64 * (cid.x : ℤ)) ∧
    evalInt env M₀ t1 = some (if 64 * cid.x < sz.seqlen_q b then 1 else 0) ∧
    evalInt env M₀ t10 = some ((sz.Cap / 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t11 = some (if 0 < sz.Cap then 1 else 0) ∧
    evalInt env M₀ t12 = some (if 64 * cid.x < sz.seqlen_q b ∧ 0 < sz.Cap then 1 else 0) ∧
    evalInt env M₀ t94 = some (if 64 * cid.x < sz.seqlen_q b ∧ sz.Cap = 0 then 1 else 0) := by
  have bf := F.h_batch b
  have hp180 := F.h_p180 b.pos
  have hcx_le : (cid.x : ℤ) * 64 < paramInt L 180 .w32 := by
    have hgx := F.hgx
    rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    have : (cid.x : ℤ) < (paramInt L 180 .w32 + 63) / 64 := by omega
    omega
  have ht0 : evalInt env M₀ t0 = some (64 * (cid.x : ℤ)) := by
    unfold t0
    rw [evalInt_shl32_lit (bas := .b) 6 6 rfl (by decide) he.hcx,
        show (cid.x : ℤ) * 2 ^ 6 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have ht1 : evalInt env M₀ t1 = some (if 64 * cid.x < sz.seqlen_q b then 1 else 0) := by
    unfold t1
    have hsp := evalInt_setp_s32 (c := .le) (evalInt_env_param he M₀ F.hload_180) ht0
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt hp180.2,
      toSigned_w32_of_lt (by omega : 64 * (cid.x : ℤ) < 2147483648)] at hsp
    have hpn := evalInt_pnot hsp
    have := bf.hq_eq
    split_ifs at hpn ⊢ <;> first | exact hpn | omega
  have hp184 := evalInt_env_param he M₀ F.hload_184
  have hcap_eq := F.h_cap.1; have hcap_le := F.h_cap.2
  have ht2 : evalInt env M₀ t2 = some ((sz.Cap : ℤ) + 127) := by
    unfold t2; rw [evalInt_add32_exact hp184 (evalInt_const env M₀ 127) (by omega) (by omega), hcap_eq]
  have ht3 : evalInt env M₀ t3 = some 1 := by
    unfold t3
    have hp := evalInt_env_param he M₀ F.hload_248; rw [F.h_even_mn.2.2.2.1] at hp
    simpa [Cmp.eval] using evalInt_setp_s64 (c := .eq) hp (evalInt_const env M₀ 0)
  have ht4 : evalInt env M₀ t4 = some 1 := by
    unfold t4
    have hp := evalInt_env_param he M₀ F.hload_240; rw [F.h_even_mn.2.2.1] at hp
    simpa [Cmp.eval] using evalInt_setp_s64 (c := .eq) hp (evalInt_const env M₀ 0)
  have ht7 : evalInt env M₀ t7 = some 0 := evalInt_selp_true ht4 (evalInt_const env M₀ 0) _
  have hp264_0 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 264 .w64)) (.const 0)) = some 1 := by
    have hp := evalInt_env_param he M₀ F.hload_264; rw [F.h_p264.1] at hp
    simpa [Cmp.eval] using evalInt_setp_s64 (c := .eq) hp (evalInt_const env M₀ 0)
  have ht9 : evalInt env M₀ t9 = some ((sz.Cap : ℤ) + 127) := by
    unfold t9
    have hsub := evalInt_sub32_exact (bas := .s) hp184 ht7 (by omega) (by omega)
    have hadd := evalInt_add32_exact (bas := .s) hsub (evalInt_selp_true hp264_0 (evalInt_const env M₀ 0) (.var (.param 188 .w32))) (by omega) (by omega)
    rw [sub_zero, add_zero, hcap_eq] at hadd
    exact evalInt_add32_exact (bas := .s) (evalInt_selp_true ht3 hadd _) (evalInt_const env M₀ 127) (by omega) (by omega)
  have hdiv_cap : ((sz.Cap : ℤ) + 127) / 128 = ((sz.Cap / 128 : ℕ) : ℤ) := by
    have := F.h_even_mn.2.2.2.2.1; omega
  have ht10 : evalInt env M₀ t10 = some ((sz.Cap / 128 : ℕ) : ℤ) := by
    unfold t10
    have hd1 := evalInt_cdiv_128_s32 ht2 (by omega) (by omega)
    have hd2 := evalInt_cdiv_128_s32 ht9 (by omega) (by omega)
    rw [hdiv_cap] at hd1 hd2
    have hm := evalInt_min_s32 hd1 hd2 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
    simpa using hm
  have ht11 : evalInt env M₀ t11 = some (if 0 < sz.Cap then 1 else 0) := by
    unfold t11
    have hsp := evalInt_setp_gt32 ht10 (evalInt_const env M₀ 0) (by omega) (by decide)
    have := F.h_even_mn.2.2.2.2.1
    split_ifs at hsp ⊢ <;> first | exact hsp | omega
  have ht12 := evalInt_and_ite ht1 ht11
  have ht94 := evalInt_and_ite ht1 (evalInt_pnot_ite ht11)
  have ht94' : evalInt env M₀ t94 = some (if 64 * cid.x < sz.seqlen_q b ∧ sz.Cap = 0 then 1 else 0) := by
    unfold t94; split_ifs at ht94 ⊢ <;> first | exact ht94 | omega
  exact ⟨ht0, ht1, ht10, ht11, ht12, ht94'⟩

set_option maxHeartbeats 8000000 in
private theorem eval_spine {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z) :
    SpineFacts L M₀ sz cid t env := by
  have bf := F.h_batch b
  have hp180 := F.h_p180 b.pos
  have hq_lt : 64 * cid.x < sz.seqlen_q b := by
    have hgx := F.hgx; rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    have := bf.hq_eq; have := F.h_even_mn.2.2.2.2.2; omega
  obtain ⟨ht0, ht1', ht10, ht11, ht12', ht94'⟩ := eval_spine_core F b hb_eq he hcx hcy hcz
  simp only [hq_lt, ↓reduceIte, true_and] at ht1' ht12' ht94'
  have ht17 : evalInt env M₀ t17 = some (paramInt L 180 .w32 - 64 * (cid.x : ℤ)) := by
    unfold t17
    exact evalInt_sub32_exact (bas := .s) (evalInt_env_param he M₀ F.hload_180) ht0 (by have := bf.hq_eq; omega) (by have := bf.hq_eq; omega)
  have ht20 : evalInt env M₀ t20 = some (cid.y : ℤ) :=
    evalInt_cvt_s32_64_nonneg (sd := false) he.hcy (Nat.cast_nonneg _) (by have := F.hcy_lim; omega)
  have ht21 : evalInt env M₀ t21 = some (cid.z : ℤ) :=
    evalInt_cvt_s32_64_nonneg (sd := false) he.hcz (Nat.cast_nonneg _) (by have := F.hcz_lim; omega)
  have ht22 : evalInt env M₀ t22 = some (64 * (cid.x : ℤ)) := by
    unfold t22
    have hc := evalInt_cvt_s32_64_nonneg (M := M₀) (sd := false) he.hcx (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    rw [evalInt_mulLo64 (bas := .s) hc (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by have := F.hcx_lim; omega)]
  have ht35 : evalInt env M₀ t35 = some (64 * (cid.x : ℤ)) :=
    evalInt_cvt_u32_u64 ht0 (by omega) (by have := bf.hq_eq; omega)
  have ht37 : evalInt env M₀ t37 = some (cid.y : ℤ) :=
    evalInt_cvt_u32_u64 he.hcy (Nat.cast_nonneg _) (by have := F.hcy_lim; omega)
  have ht38 : evalInt env M₀ t38 = some (cid.z : ℤ) :=
    evalInt_cvt_u32_u64 he.hcz (Nat.cast_nonneg _) (by have := F.hcz_lim; omega)
  have ht100 : evalInt env M₀ t100 = some (if paramInt L 344 .w64 = 0 then 1 else 0) := by
    unfold t100
    have hsp := evalInt_setp_s64 (c := .eq) (evalInt_env_param he M₀ F.hload_344) (evalInt_const env M₀ 0)
    simpa [Cmp.eval, toSigned_zero_eq_zero_iff F.hbnd_344.1 F.hbnd_344.2] using hsp
  have ht102 : evalInt env M₀ t102 = some (if paramInt L 352 .w64 = 0 then 1 else 0) := by
    unfold t102
    have hsp := evalInt_setp_s64 (c := .eq) (evalInt_env_param he M₀ F.hload_352) (evalInt_const env M₀ 0)
    simpa [Cmp.eval, toSigned_zero_eq_zero_iff F.hbnd_352.1 F.hbnd_352.2] using hsp
  have ht103 : evalInt env M₀ t103 = some (if paramInt L 352 .w64 ≠ 0 then 1 else 0) := by
    unfold t103; exact evalInt_pnot_ite ht102
  have hcap_eq := F.h_cap.1; have hcap_le := F.h_cap.2
  have ht2 : evalInt env M₀ t2 = some ((sz.Cap : ℤ) + 127) := by
    unfold t2; rw [evalInt_add32_exact (evalInt_env_param he M₀ F.hload_184) (evalInt_const env M₀ 127) (by omega) (by omega), hcap_eq]
  have hdiv_cap : ((sz.Cap : ℤ) + 127) / 128 = ((sz.Cap / 128 : ℕ) : ℤ) := by
    have := F.h_even_mn.2.2.2.2.1; omega
  have ht110 : evalInt env M₀ t110 = some ((sz.Cap / 128 : ℕ) : ℤ) := by
    unfold t110
    rw [evalInt_div_s32_var ht2 (evalInt_const env M₀ 128) (by omega) (by omega) (by decide) (by decide), hdiv_cap]
  have ht111 : evalInt env M₀ t111 = some ((sz.Cap / 128 : ℕ) : ℤ) := by
    unfold t111
    simpa using evalInt_min_s32 ht110 ht110 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
  have ht119 : evalInt env M₀ t119 = some (64 * (cid.x : ℤ)) := by
    unfold t119
    rw [evalInt_mulLo64 (bas := .s) he.hcx (evalInt_const env M₀ 64),
        show (cid.x : ℤ) * 64 = 64 * (cid.x : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by have := F.hcx_lim; omega)]
  have ht133 : evalInt env M₀ t133 = some (batchCacheIdx L M₀ cid.y) := by
    unfold t133
    by_cases h344 : paramInt L 344 .w64 = 0
    · simp only [h344, ↓reduceIte] at ht100
      simpa [batchCacheIdx, h344] using evalInt_cvt_s32_64_nonneg (sd := true) (evalInt_selp_true ht100 he.hcy _) (Nat.cast_nonneg _) (by have := F.hcy_lim; omega)
    · simp only [h344, ↓reduceIte] at ht100
      have ht5 : evalInt env M₀ t5 = some (4 * (cid.y : ℤ)) := by
        unfold t5
        rw [evalInt_mulWide_u32 he.hcy (evalInt_const env M₀ 4) (Nat.cast_nonneg _) (by have := F.hcy_lim; omega) (by decide) (by decide)]
        ring_nf
      obtain ⟨hmem, hld⟩ := bf.hcbi_cell h344
      have ht101 : evalInt env M₀ t101 = some (paramInt L 344 .w64 + 4 * (cid.y : ℤ)) := by
        unfold t101
        rw [evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_344) ht5,
            Int.emod_eq_of_lt (by have := F.hbnd_344.1; omega) (by omega)]
      have hc := evalInt_initCell_w32 ht101 (by have := F.hbnd_344.1; omega) (by simpa [hb_eq] using hld)
      rw [← hb_eq] at hc
      have hcb := bf.hcbi_bnd; rw [← hb_eq] at hcb
      exact evalInt_cvt_s32_64_nonneg (sd := true) (evalInt_selp_zero ht100 hc) hcb.1 hcb.2
  have ht134 : evalInt env M₀ t134 = some 0 := by
    unfold t134
    have ht4 : evalInt env M₀ t4 = some 1 := by
      unfold t4; have hp := evalInt_env_param he M₀ F.hload_240; rw [F.h_even_mn.2.2.1] at hp
      simpa [Cmp.eval] using evalInt_setp_s64 (c := .eq) hp (evalInt_const env M₀ 0)
    have ht7 : evalInt env M₀ t7 = some 0 := evalInt_selp_true ht4 (evalInt_const env M₀ 0) _
    exact evalInt_cvt_s32_64_nonneg (sd := true) ht7 (by decide) (by decide)
  have hG_pos : 0 < sz.G := by
    have hgz := F.hgz; have : 0 < sz.Hk * sz.G := by omega
    exact Nat.pos_of_mul_pos_left this
  have hp104 : evalInt env M₀ (.var (.param 104 .w32)) = some (sz.G : ℤ) := by
    rw [← F.h_g.1]; exact evalInt_env_param he M₀ F.hload_104
  have ht136 : evalInt env M₀ t136 = some ((cid.z / sz.G : ℕ) : ℤ) := by
    unfold t136
    exact (evalInt_div_s32_var he.hcz hp104 (Nat.cast_nonneg _) (by have := F.hcz_lim; omega) (by omega) F.h_g.2).trans (by rw [Int.natCast_ediv])
  have hdiv_le : cid.z / sz.G ≤ cid.z := Nat.div_le_self _ _
  have ht137 : evalInt env M₀ t137 = some ((cid.z / sz.G : ℕ) : ℤ) :=
    evalInt_cvt_s32_64_nonneg (sd := true) ht136 (Nat.cast_nonneg _) (by have := F.hcz_lim; omega)
  have ht152 : evalInt env M₀ t152 = some ((cid.z / sz.G : ℕ) : ℤ) :=
    evalInt_cvt_s32_64_nonneg (sd := false) ht136 (Nat.cast_nonneg _) (by have := F.hcz_lim; omega)
  have ht143 := evalInt_and_ite ht102 ht100
  have ht144 : evalInt env M₀ t144 = some (cid.y : ℤ) := by
    unfold t144
    by_cases h : paramInt L 352 .w64 = 0 ∧ paramInt L 344 .w64 = 0
    · simp only [h, ↓reduceIte] at ht143; exact evalInt_selp_true ht143 ht20 _
    · simp only [h, ↓reduceIte] at ht143; exact evalInt_selp_zero ht143 he.hcy
  have ht146 := evalInt_and_ite ht103 ht100
  have ht147 : evalInt env M₀ t147 = some (paramInt L 368 .w32) :=
    evalInt_cvt_s32_64_nonneg (sd := true) (evalInt_env_param he M₀ F.hload_368) F.h_pbs.1 F.h_pbs.2.1
  have ht150 : evalInt env M₀ t150 = some ((sz.Cap / 128 : ℕ) * 128 : ℤ) := by
    unfold t150
    have hc := evalInt_cvt_u32_u64 ht111 (Nat.cast_nonneg _) (by omega)
    rw [evalInt_mulLo64 (bas := .s) hc (evalInt_const env M₀ 128), Int.emod_eq_of_lt (by positivity) (by omega)]
  have ht184 : evalInt env M₀ t184 = some (if paramInt L 352 .w64 ≠ 0 then 1 else 0) := by
    unfold t184
    have hsp := evalInt_setp_s64 (c := .ne) (evalInt_env_param he M₀ F.hload_352) (evalInt_const env M₀ 0)
    simpa [Cmp.eval, decide_eq_true_eq, ne_eq,
      toSigned_zero_eq_zero_iff F.hbnd_352.1 F.hbnd_352.2] using hsp
  have ht198 : evalInt env M₀ t198 = some (paramInt L 368 .w32) :=
    evalInt_cvt_s32_64_nonneg (sd := false) (evalInt_env_param he M₀ F.hload_368) F.h_pbs.1 F.h_pbs.2.1
  have ht269 : evalInt env M₀ t269 = some ((sz.Cap / 128 : ℕ) * 128 : ℤ) := by
    unfold t269
    have hc := evalInt_cvt_s32_64_nonneg (sd := false) ht111 (Nat.cast_nonneg _) (by omega)
    rw [evalInt_mulLo64 (bas := .s) hc (evalInt_const env M₀ 128), Int.emod_eq_of_lt (by positivity) (by omega)]
  exact ⟨by rw [hb_eq]; exact b.2, by have := bf.hq_eq; omega, ht0, ht1', ht10, ht11, ht12', ht17,
    ht20, ht21, ht22, ht35, ht37, ht38, ht94', ht100, ht102, ht103, ht110, ht111, ht119,
    ht133, ht134, ht136, ht137, ht143, ht144, ht146, ht147, ht150, ht152, ht184, ht198, ht269⟩

/-- Evaluate `t104` / `t186` (base of `block_table[b, :]`) and `block_table[b, q]` cell lookup when `block_table ≠ 0`. -/
private theorem eval_paged_bt_t104 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (S : SpineFacts L M₀ sz cid t env)
    (h352 : paramInt L 352 .w64 ≠ 0) {q_term : SymTerm} {q : Nat}
    (hq_ev : evalInt env M₀ q_term = some (q : ℤ))
    (hq_lt : (q : ℤ) * paramInt L 368 .w32 < (sz.Cap : ℤ)) :
    evalInt env M₀ (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) t104 (.app2 (.mulWide ⟨.s, .w32⟩) q_term (.const 4)))) =
      some (pageEntry L M₀ cid.y (q : ℤ)) ∧
    evalInt env M₀ (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) t186 (.app2 (.mulWide ⟨.s, .w32⟩) q_term (.const 4)))) =
      some (pageEntry L M₀ cid.y (q : ℤ)) := by
  obtain ⟨hpbs_pos, _, _, h360_nn, h360_63, _⟩ := F.h_pbs.2.2 h352
  have bf := F.h_batch b
  obtain ⟨hpe0, hpe31, haddr0, haddr64, hld⟩ := bf.hbt_cell q h352 hq_lt
  have h360_sb : signedBits .w64 (paramInt L 360 .w64) = paramInt L 360 .w64 := signedBits_w64_of_lt h360_63
  have ht102_0 : evalInt env M₀ t102 = some 0 := by simpa [h352] using S.ht102
  have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 360 .w64)) t37) =
      some ((cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64)) := by
    have hmul0 : paramInt L 360 .w64 * (cid.y : ℤ) = (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) := by rw [h360_sb]; ring
    have hnn : 0 ≤ (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) := mul_nonneg (Nat.cast_nonneg _) h360_nn
    have hlt : (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) < 2 ^ 64 := by have := F.hbnd_352.1; rw [hb_eq]; omega
    rw [evalInt_mulLo64 (bas := .s) (evalInt_env_param he M₀ F.hload_360) S.ht37, hmul0, Int.emod_eq_of_lt hnn hlt]
  have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 360 .w64)) t37) (.const 2)) =
      some ((cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) * 4) := by
    have hnn : 0 ≤ (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) * 4 := by have := mul_nonneg (Nat.cast_nonneg cid.y) h360_nn; omega
    have hlt : (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) * 4 < 2 ^ 64 := by have := F.hbnd_352.1; rw [hb_eq]; omega
    rw [evalInt_shl64_lit (bas := .b) 2 2 rfl (by decide) hmul,
        show (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) * 2 ^ 2 = (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) * 4 by ring,
        Int.emod_eq_of_lt hnn hlt]
  have ht104 : evalInt env M₀ t104 = some (paramInt L 352 .w64 + (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) * 4) := by
    unfold t104
    have ha := evalInt_add64 (bas := .s) (evalInt_env_param he M₀ F.hload_352) hsh
    have hnn : 0 ≤ paramInt L 352 .w64 + (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) * 4 := by
      have := mul_nonneg (Nat.cast_nonneg cid.y) h360_nn; have := F.hbnd_352.1; omega
    have hlt : paramInt L 352 .w64 + (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) * 4 < 2 ^ 64 := by rw [hb_eq]; omega
    rw [Int.emod_eq_of_lt hnn hlt] at ha; exact ha
  have ht186 : evalInt env M₀ t186 = some (paramInt L 352 .w64 + (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) * 4) := by
    unfold t186; exact evalInt_selp_zero ht102_0 ht104
  have hq31 : (q : ℤ) < 2 ^ 31 := by have := F.h_cap.2; nlinarith
  have hmw := evalInt_mulWide_s32 hq_ev (evalInt_const env M₀ 4) (Nat.cast_nonneg _) hq31 (by decide) (by decide)
  have haddr104 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t104 (.app2 (.mulWide ⟨.s, .w32⟩) q_term (.const 4))) =
      some (paramInt L 352 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4) := by
    rw [evalInt_add64 (bas := .s) ht104 hmw,
        show (paramInt L 352 .w64 + (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) * 4) + (q : ℤ) * 4 =
          paramInt L 352 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4 by ring,
        Int.emod_eq_of_lt (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)]
  have haddr186 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t186 (.app2 (.mulWide ⟨.s, .w32⟩) q_term (.const 4))) =
      some (paramInt L 352 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4) := by
    rw [evalInt_add64 (bas := .s) ht186 hmw,
        show (paramInt L 352 .w64 + (cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) * 4) + (q : ℤ) * 4 =
          paramInt L 352 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 360 .w64) + (q : ℤ)) * 4 by ring,
        Int.emod_eq_of_lt (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)]
  exact ⟨evalInt_initCell_w32 haddr104 (by rw [hb_eq]; omega) (by simpa [hb_eq] using hld),
         evalInt_initCell_w32 haddr186 (by rw [hb_eq]; omega) (by simpa [hb_eq] using hld)⟩

set_option maxHeartbeats 8000000 in
private theorem eval_kv_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (hgrid : InGrid L summary.ntid cid t)
    (b : Fin sz.B) (hb_eq : cid.y = b.1) :
    LoopSummary.TripsCounted (some kvReadLoop) (cutThreadEnv cuts L cid t) M₀ ∧
    (HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 →
      2 ≤ sz.Cap / 128 ∧
      evalInt (cutThreadEnv cuts L cid t) M₀ t227 = some (((sz.Cap / 128 : ℕ) : ℤ) - 1)) := by
  rw [summary_ntid] at hgrid
  obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  let env := cutThreadEnv cuts L cid t
  have he : EnvAgrees L cid t env := envAgrees_cutThreadEnv cuts L cid t
  have S := eval_spine F b hb_eq he hcx hcy hcz
  have hcore : HoldsIn env M₀ t183 →
      2 ≤ sz.Cap / 128 ∧
      evalInt env M₀ t227 = some (((sz.Cap / 128 : ℕ) : ℤ) - 1) ∧
      HoldsIn env M₀ t228 := by
    intro hent
    have hpos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 (holdsIn_and_left hent)
    have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
    have hsp := evalInt_setp_s32 (c := .eq) S.ht10 (evalInt_const env M₀ 1)
    have hcap_le := F.h_cap.2
    simp only [Cmp.eval, decide_eq_true_eq, toSigned_w32_of_lt (by omega : ((sz.Cap / 128 : ℕ) : ℤ) < 2147483648),
      toSigned_w32_of_lt (by decide : (1 : ℤ) < 2147483648)] at hsp
    have hne1 : ((sz.Cap / 128 : ℕ) : ℤ) ≠ 1 := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) (holdsIn_and_right hent)
    have hge2 : 2 ≤ sz.Cap / 128 := by omega
    let nb : ℤ := ((sz.Cap / 128 : ℕ) : ℤ)
    have hm2 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t10 (.const 4294967294)) = some (nb - 2) := by
      rw [evalInt_add32_mod (bas := .s) S.ht10 (evalInt_const env M₀ 4294967294), add_m2_mod32 (by omega) (by omega)]
    have hm3 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t10 (.const 4294967294)) (.const 4294967295)) = some ((nb - 3) % 2 ^ 32) := by
      rw [evalInt_add32_mod (bas := .s) hm2 (evalInt_const env M₀ 4294967295)]
      apply congrArg some
      have h1 : (nb - 2) + 4294967295 = (nb - 3) + 1 * 2 ^ 32 := by ring
      rw [h1, Int.add_mul_emod_self_right]
    have ht225 : evalInt env M₀ t225 = some ((nb - 3) % 2 ^ 64) := by
      unfold t225
      have h64 := eval64_cvt_s32_signed hm3 (x := nb - 3) (by dsimp only [nb]; omega) (by dsimp only [nb]; omega) (Int.emod_emod _ _)
      obtain ⟨z, hz, hzm⟩ := h64
      have hzb : 0 ≤ z ∧ z < 2 ^ 64 := by
        rw [evalInt, SymTerm.evalVal] at hz
        simp only [Option.bind_eq_bind, evalVal_of_evalInt hm3, Option.bind_some, fn1_evalVal_cvt, Fn1.eval, Width.bits, Option.map_some, Option.some.injEq] at hz
        rw [← hz]; exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
      rw [hz, ← Int.emod_eq_of_lt hzb.1 hzb.2, hzm]
    have ht226 : evalInt env M₀ t226 = some (nb - 2) := by
      unfold t226
      rw [evalInt_sub64 (bas := .s) ht225 (evalInt_const env M₀ 18446744073709551615)]
      apply congrArg some
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      have h1 : (nb - 3) - 18446744073709551615 = (nb - 2) + (-1) * 2 ^ 64 := by ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by dsimp only [nb]; omega) (by dsimp only [nb]; omega)]
    have ht227 : evalInt env M₀ t227 = some (nb - 1) := by
      unfold t227
      rw [evalInt_add64 (bas := .s) ht226 (evalInt_const env M₀ 1),
          show (nb - 2) + 1 = nb - 1 by ring,
          Int.emod_eq_of_lt (by dsimp only [nb]; omega) (by dsimp only [nb]; omega)]
    have hts225 : toSigned .w64 ((nb - 3) % 2 ^ 64) = nb - 3 := by
      unfold toSigned; rw [show Width.w64.bits = 64 from rfl]
      by_cases hnb3 : nb = 2
      · rw [hnb3]; decide
      · rw [Int.emod_eq_of_lt (by dsimp only [nb] at *; omega) (by dsimp only [nb] at *; omega)]
        split_ifs <;> first | (dsimp only [nb] at *; omega) | omega
    have ht228 : HoldsIn env M₀ t228 := by
      unfold t228
      have hge1 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w64⟩) t225 (.const 18446744073709551615)) = some 1 := by
        have h := evalInt_setp_s64 (c := .ge) ht225 (evalInt_const env M₀ 18446744073709551615)
        rw [h]; apply congrArg some
        simp only [Cmp.eval, hts225, show toSigned .w64 18446744073709551615 = -1 by decide,
          show (-1 : ℤ) ≤ nb - 3 by dsimp only [nb]; omega, decide_true, ↓reduceIte]
      have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t226 (.const 1)) = some 0 := by
        rw [evalInt, SymTerm.evalVal]
        simp only [Option.bind_eq_bind, evalVal_of_evalInt ht226, SymTerm.evalVal, Option.bind_some,
          fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
        have hts226 : toSigned .w64 (nb - 2) = nb - 2 := by
          unfold toSigned; rw [show Width.w64.bits = 64 from rfl]
          split_ifs <;> first | (dsimp only [nb]; omega) | omega
        simp [hts226, show toSigned .w64 1 = 1 by decide]
      have heq0 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t226 (.const 1)) (.const 0)) = some 1 := by
        simpa [Cmp.eval] using evalInt_setp_s64 (c := .eq) hrem (evalInt_const env M₀ 0)
      have hm := evalInt_mulLo64 (bas := .s) (evalInt_const env M₀ (-1)) ht226
      have ha := evalInt_add64 (bas := .s) ht225 hm
      rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod,
          show (nb - 3) + -1 * (nb - 2) = -1 by ring] at ha
      have hge2' : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) t225 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-1)) t226)) (.const (-2147483648))) = some 1 := by
        have h := evalInt_setp_s64 (c := .ge) ha (evalInt_const env M₀ (-2147483648))
        rw [h]; apply congrArg some; decide
      have hall := evalInt_pbin_and (evalInt_pbin_and hge1 heq0) hge2'
      rw [holdsIn_iff_evalInt hall]; decide
    exact ⟨hge2, ht227, ht228⟩
  exact ⟨fun hent => (hcore hent).2.2, fun hent => ⟨(hcore hent).1, (hcore hent).2.1⟩⟩

/-! ### Base Address & Row-Index Evaluation Lemmas (`O`, `LSE`, `Q`, `K`, `V`) -/

private theorem eval_o_base {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (ht : t < 128)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (S : SpineFacts L M₀ sz cid t env) :
    EvalMod64 env M₀ t42 (paramInt L 112 .w64 +
      ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
       ((64 * cid.x + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
       (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
       (((t % 8) * 8 : ℕ) : ℤ)) * 2) := by
  have ht36 := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hm1 := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_136) (eval64_of_evalInt S.ht35)
  have hm2 := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_128) (eval64_of_evalInt S.ht37)
  have hm3 := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_144) (eval64_of_evalInt S.ht38)
  have hm4 := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_136) (eval64_of_evalInt ht40)
  have ha1 := evalMod64_add (bas := .s) (eval64_of_mod hm1) (eval64_of_evalInt ht36)
  have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_mod hm2)
  have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_mod hm3)
  have ht41 := evalMod64_add (bas := .s) (eval64_of_mod ha3) (eval64_of_mod hm4)
  change EvalMod64 env M₀ t41 _ at ht41
  have hdbl := evalMod64_add (bas := .s) (eval64_of_mod ht41) (eval64_of_mod ht41)
  have hfin := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_112) (eval64_of_mod hdbl)
  unfold t42; exact hfin.trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)

private theorem eval_lse_base_nm {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (hSafe : SafeSplitKv L M₀ sz)
    {cid : Dim3} {t : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1) (ht : t < 128)
    (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (S : SpineFacts L M₀ sz cid t env) :
    EvalMod64 env M₀ t19 (paramInt L 160 .w64 +
      (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 +
       ((64 * cid.x + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ)) * 4) := by
  have hB_pos : 0 < sz.B := b.pos
  have hp180 := F.h_p180 hB_pos
  have hcy_lt : cid.y < sz.B := by rw [← F.hgy]; exact hcy
  have hcz_lt : cid.z < sz.Hk * sz.G := by rw [← F.hgz]; exact hcz
  have hbhq := hSafe.1
  have hq_lt : 64 * (cid.x : ℤ) < paramInt L 180 .w32 := by have := S.hq_lt; omega
  have hp96 : evalInt env M₀ (.var (.param 96 .w32)) = some (sz.Hk * sz.G : ℤ) := by
    rw [← F.h_h.1]; exact evalInt_env_param he M₀ F.hload_96
  have hcy_z : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by omega
  have hcz_z : (cid.z : ℤ) + 1 ≤ (sz.Hk * sz.G : ℤ) := by have : cid.z + 1 ≤ sz.Hk * sz.G := hcz_lt; exact_mod_cast this
  have h_yH_z : (sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) < 2 ^ 31 := by
    have hq_pos : 1 ≤ paramInt L 180 .w32 := by omega
    have h1 : (sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) ≤ (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) - 1 := by nlinarith [hcy_z, hcz_z]
    nlinarith [hbhq, hq_pos, h1]
  have ht18 : evalInt env M₀ t18 = some ((sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) := by
    unfold t18; exact evalInt_madLo32_exact hp96 he.hcy he.hcz (by positivity) (by omega)
  have hprod_lt : ((sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + 64 * (cid.x : ℤ) < 2 ^ 31 := by
    have h1 : (sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) ≤ (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) - 1 := by nlinarith [hcy_z, hcz_z]
    have h2 : ((sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 ≤
        ((sz.B : ℤ) * (sz.Hk * sz.G : ℤ) - 1) * paramInt L 180 .w32 := mul_le_mul_of_nonneg_right h1 hp180.1
    linarith [hbhq, h2, hq_lt]
  have hmul := evalInt_mulLo32_exact (bas := .s) ht18 (evalInt_env_param he M₀ F.hload_180) (mul_nonneg (by positivity) hp180.1) (by omega)
  have h464_0 : evalInt env M₀ (.app2 (.setp .ne ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) (.const 0)) = some 0 := by
    have hp := evalInt_env_param he M₀ F.hload_464; rw [F.h_lse_fl.1] at hp
    simpa using evalInt_cvt_u8_u16_ne0 hp (by decide) (by decide)
  have ht16 := evalInt_tidOnly_of_all (M₀ := M₀) t16 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hc2 := evalInt_cvt_u32_u64 ht16 (Nat.cast_nonneg _) (by omega)
  have hadd : ∀ u, evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app3 .selp _ u _) t0) =
      some (((sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + 64 * (cid.x : ℤ)) :=
    fun u => evalInt_add32_exact (bas := .s) (evalInt_selp_zero (a := u) h464_0 hmul) S.ht0 (add_nonneg (mul_nonneg (by positivity) hp180.1) (by positivity)) (by omega)
  have hc1 : ∀ u, evalInt env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app3 .selp _ u _) t0)) =
      some (((sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + 64 * (cid.x : ℤ)) :=
    fun u => evalInt_cvt_s32_64_nonneg (sd := true) (hadd u) (add_nonneg (mul_nonneg (by positivity) hp180.1) (by positivity)) (by omega)
  unfold t19
  exact (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_160)
    (eval64_of_mod (evalMod64_shl (bas := .b) 2 2 rfl (by decide)
      (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_evalInt hc2) (eval64_of_evalInt (hc1 _))))))).trans
    (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)

private theorem eval_lse_base_ee {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (hSafe : SafeSplitKv L M₀ sz)
    {cid : Dim3} {t : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1) (ht : t < 128)
    (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (S : SpineFacts L M₀ sz cid t env) :
    EvalMod64 env M₀ t96 (paramInt L 160 .w64 +
      (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 +
       ((64 * cid.x + t / 8 : ℕ) : ℤ)) * 4) := by
  have hB_pos : 0 < sz.B := b.pos
  have hp180 := F.h_p180 hB_pos
  have hcy_lt : cid.y < sz.B := by rw [← F.hgy]; exact hcy
  have hcz_lt : cid.z < sz.Hk * sz.G := by rw [← F.hgz]; exact hcz
  have hbhq := hSafe.1
  have hq_lt : 64 * (cid.x : ℤ) < paramInt L 180 .w32 := by have := S.hq_lt; omega
  have hp96 : evalInt env M₀ (.var (.param 96 .w32)) = some (sz.Hk * sz.G : ℤ) := by
    rw [← F.h_h.1]; exact evalInt_env_param he M₀ F.hload_96
  have hcy_z : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by omega
  have hcz_z : (cid.z : ℤ) + 1 ≤ (sz.Hk * sz.G : ℤ) := by have : cid.z + 1 ≤ sz.Hk * sz.G := hcz_lt; exact_mod_cast this
  have h_yH_z : (sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) < 2 ^ 31 := by
    have hq_pos : 1 ≤ paramInt L 180 .w32 := by omega
    have h1 : (sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) ≤ (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) - 1 := by nlinarith [hcy_z, hcz_z]
    nlinarith [hbhq, hq_pos, h1]
  have ht18 : evalInt env M₀ t18 = some ((sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) := by
    unfold t18; exact evalInt_madLo32_exact hp96 he.hcy he.hcz (by positivity) (by omega)
  have hprod_lt : ((sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + 64 * (cid.x : ℤ) < 2 ^ 31 := by
    have h1 : (sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) ≤ (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) - 1 := by nlinarith [hcy_z, hcz_z]
    have h2 : ((sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 ≤
        ((sz.B : ℤ) * (sz.Hk * sz.G : ℤ) - 1) * paramInt L 180 .w32 := mul_le_mul_of_nonneg_right h1 hp180.1
    linarith [hbhq, h2, hq_lt]
  have hmad := evalInt_madLo32_exact (bas := .s) ht18 (evalInt_env_param he M₀ F.hload_180) S.ht0 (add_nonneg (mul_nonneg (by positivity) hp180.1) (by positivity)) (by omega)
  have hc1 := evalInt_cvt_s32_64_nonneg (sd := true) hmad (add_nonneg (mul_nonneg (by positivity) hp180.1) (by positivity)) (by omega)
  have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have htot := evalMod64_add (bas := .s) (eval64_of_evalInt ht40) (eval64_of_evalInt hc1)
  have hsh := evalMod64_shl (bas := .b) 2 2 rfl (by decide) (eval64_of_mod htot)
  have hfin := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_160) (eval64_of_mod hsh)
  unfold t96; exact hfin.trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)

private theorem eval_q_bases {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (ht : t < 128)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (S : SpineFacts L M₀ sz cid t env) :
    EvalMod64 env M₀ t115 ((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
      (((t % 8) * 8 : ℕ) : ℤ) + (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64)) ∧
    EvalMod64 env M₀ t116 (((64 * cid.x + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64)) ∧
    EvalMod64 env M₀ t121 (16 * signedBits .w64 (paramInt L 48 .w64)) := by
  have ht36 := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hcx31 : (cid.x : ℤ) < 2 ^ 31 := by
    have := S.hq_lt; have := F.h_p180 (Nat.lt_of_le_of_lt (Nat.zero_le _) S.hcy_lt); omega
  refine ⟨?_, ?_, ?_⟩
  · unfold t115
    have hm1 := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_24) (eval64_of_evalInt S.ht37)
    have hm2 := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_72) (eval64_of_evalInt S.ht38)
    have ha1 := evalMod64_add (bas := .s) (eval64_of_mod hm1) (eval64_of_evalInt ht36)
    exact (evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_mod hm2)).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · unfold t116
    have hmw := evalInt_mulWide_u32 he.hcx (evalInt_const env M₀ 64) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    have hrow := evalMod64_add (bas := .s) (eval64_of_evalInt hmw) (eval64_of_evalInt ht40)
    exact (evalMod64_mulLo (bas := .s) (eval64_of_mod hrow) (eval64_stride he M₀ F.hload_48)).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · unfold t121
    exact (evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_48)).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); ring)

/- Evaluate `t141`/`t142` (K last), `t171`/`t172` (V last), and paged helpers `t107, t140, t191`. -/
set_option maxHeartbeats 8000000 in
private theorem eval_kv_last_bases {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1) (ht : t < 128)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (S : SpineFacts L M₀ sz cid t env)
    (hcap_pos : 0 < sz.Cap) :
    let nb : ℕ := sz.Cap / 128
    EvalMod64 env M₀ t141
      ((if paramInt L 352 .w64 = 0 then
          batchCacheIdx L M₀ cid.y * signedBits .w64 (paramInt L 32 .w64) +
          (((nb - 1) * 128 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64)
        else
          pageEntry L M₀ cid.y (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * signedBits .w64 (paramInt L 32 .w64) +
          ((((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32) + (t / 8 : ℕ)) * signedBits .w64 (paramInt L 56 .w64)) +
       ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
       (((t % 8) * 8 : ℕ) : ℤ)) ∧
    EvalMod64 env M₀ t171
      ((if paramInt L 352 .w64 = 0 then
          batchCacheIdx L M₀ cid.y * signedBits .w64 (paramInt L 40 .w64) +
          (((nb - 1) * 128 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64)
        else
          pageEntry L M₀ cid.y (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * signedBits .w64 (paramInt L 40 .w64) +
          ((((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32) + (t / 8 : ℕ)) * signedBits .w64 (paramInt L 64 .w64)) +
       ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
       (((t % 8) * 8 : ℕ) : ℤ)) ∧
    (paramInt L 352 .w64 ≠ 0 →
      evalInt env M₀ t107 = some (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) ∧
      evalInt env M₀ t191 = some (pageEntry L M₀ cid.y (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32))) ∧
    evalInt env M₀ t105 = some ((nb : ℤ) * 128) ∧
    evalInt env M₀ t106 = some (((nb - 1 : ℕ) : ℤ) * 128) := by
  intro nb
  have hnb_pos : 1 ≤ nb := by dsimp only [nb]; have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
  have hcap_le := F.h_cap.2
  have ht36 := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht105 : evalInt env M₀ t105 = some ((nb : ℤ) * 128) := by
    unfold t105
    rw [evalInt_shl32_lit (bas := .b) 7 7 rfl (by decide) S.ht10,
        show (2 : ℤ) ^ 7 = 128 by decide,
        Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
  have ht106 : evalInt env M₀ t106 = some (((nb - 1 : ℕ) : ℤ) * 128) := by
    unfold t106
    rw [evalInt_add32_mod (bas := .s) ht105 (evalInt_const env M₀ 4294967168)]
    apply congrArg some
    have h1 : (nb : ℤ) * 128 + 4294967168 = (((nb - 1 : ℕ) : ℤ) * 128) + 1 * 2 ^ 32 := by
      have : ((nb - 1 : ℕ) : ℤ) = (nb : ℤ) - 1 := by omega
      rw [this]; ring
    rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
  have ht135 : evalInt env M₀ t135 = some (((nb - 1 : ℕ) : ℤ) * 128) :=
    evalInt_cvt_u32_u64 ht106 (by positivity) (by (try dsimp only [nb]); omega)
  have ht138 : EvalMod64 env M₀ t138 (signedBits .w64 (paramInt L 80 .w64) * ((cid.z / sz.G : ℕ) : ℤ)) := by
    unfold t138; exact evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_80) (eval64_of_evalInt S.ht137)
  have ht170 : EvalMod64 env M₀ t170 (signedBits .w64 (paramInt L 88 .w64) * ((cid.z / sz.G : ℕ) : ℤ)) := by
    unfold t170; exact evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_88) (eval64_of_evalInt S.ht137)
  by_cases h352 : paramInt L 352 .w64 = 0
  · simp only [h352, ↓reduceIte, ne_eq, not_true_eq_false, IsEmpty.forall_iff]
    have ht102_1 : evalInt env M₀ t102 = some 1 := by simpa [h352] using S.ht102
    refine ⟨?_, ?_, trivial, ht105, ht106⟩
    · unfold t141
      have hm_b := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_32) (eval64_of_evalInt S.ht133)
      have hm_lp := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt S.ht134)
      have hm_r := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt ht135)
      have ha1 := evalMod64_add (bas := .s) (eval64_of_mod hm_b) (eval64_of_mod hm_lp)
      have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_mod hm_r)
      have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_mod ht138)
      have hm_t := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt ht40)
      exact (evalMod64_add (bas := .s)
        (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_selp_true ht102_1 ha3 _)) (eval64_of_evalInt ht36)))
        (eval64_of_mod hm_t)).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
    · unfold t171
      have hm_b := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_40) (eval64_of_evalInt S.ht133)
      have hm_lp := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt S.ht134)
      have hm_r := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt ht135)
      have ha1 := evalMod64_add (bas := .s) (eval64_of_mod hm_b) (eval64_of_mod hm_lp)
      have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_mod hm_r)
      have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_mod ht170)
      have hm_t := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt ht40)
      exact (evalMod64_add (bas := .s)
        (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_selp_true ht102_1 ha3 _)) (eval64_of_evalInt ht36)))
        (eval64_of_mod hm_t)).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · simp only [h352, ↓reduceIte, ne_eq, not_false_eq_true, forall_const]
    have ⟨hpbs_pos, _, _, _, _, _⟩ := F.h_pbs.2.2 h352
    have ht102_0 : evalInt env M₀ t102 = some 0 := by simpa [h352] using S.ht102
    have ht107 : evalInt env M₀ t107 = some (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t107
      exact evalInt_div_s32_var ht106 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
    let qn : Nat := (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32).toNat
    have hqn_eq : (qn : ℤ) = ((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos))
    have hq_lt : (qn : ℤ) * paramInt L 368 .w32 < (sz.Cap : ℤ) := by
      rw [hqn_eq]
      have h1 : ((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 * paramInt L 368 .w32 ≤ ((nb - 1 : ℕ) : ℤ) * 128 := by
        have := Int.emod_nonneg (((nb - 1 : ℕ) : ℤ) * 128) (by omega : paramInt L 368 .w32 ≠ 0)
        have := Int.emod_add_mul_ediv (((nb - 1 : ℕ) : ℤ) * 128) (paramInt L 368 .w32); linarith
      have : ((nb - 1 : ℕ) : ℤ) * 128 < (sz.Cap : ℤ) := by dsimp only [nb]; have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      linarith
    obtain ⟨hbt109, hbt190⟩ := eval_paged_bt_t104 F b hb_eq he S h352 (by simpa [hqn_eq] using ht107) hq_lt
    rw [hqn_eq] at hbt109 hbt190
    have hpe_bnd := (F.h_batch b).hbt_cell qn h352 hq_lt; rw [hqn_eq, ← hb_eq] at hpe_bnd
    have ht140 : evalInt env M₀ t140 = some (pageEntry L M₀ cid.y (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32)) := by
      unfold t140 t109 t108; exact evalInt_cvt_s32_64_nonneg (sd := false) hbt109 hpe_bnd.1 hpe_bnd.2.1
    have ht191 : evalInt env M₀ t191 = some (pageEntry L M₀ cid.y (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32)) := by
      unfold t191 t190 t108; exact hbt190
    have hmul_qp : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t107 (.var (.param 368 .w32))) =
        some ((((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32) := by
      have h1 : (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 ≤ ((nb - 1 : ℕ) : ℤ) * 128 := by
        have := Int.emod_nonneg (((nb - 1 : ℕ) : ℤ) * 128) (by omega : paramInt L 368 .w32 ≠ 0)
        have := Int.emod_add_mul_ediv (((nb - 1 : ℕ) : ℤ) * 128) (paramInt L 368 .w32); linarith
      exact evalInt_mulLo32_exact ht107 (evalInt_env_param he M₀ F.hload_368) (mul_nonneg (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos)) (le_of_lt hpbs_pos)) (by dsimp only [nb] at h1 ⊢; omega)
    have hsub_rem : (((nb - 1 : ℕ) : ℤ) * 128) - ((((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32) =
        ((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32 := by
      have := Int.emod_add_mul_ediv (((nb - 1 : ℕ) : ℤ) * 128) (paramInt L 368 .w32); linarith
    have hrem_nn := Int.emod_nonneg (((nb - 1 : ℕ) : ℤ) * 128) (by omega : paramInt L 368 .w32 ≠ 0)
    have hrem_lt := Int.emod_lt_of_pos (((nb - 1 : ℕ) : ℤ) * 128) hpbs_pos
    have ht139 : evalInt env M₀ t139 = some (((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32) := by
      unfold t139
      have hs := evalInt_sub32_exact (bas := .s) ht106 hmul_qp (by linarith) (by have := F.h_pbs.2.1; linarith)
      rw [hsub_rem] at hs
      exact evalInt_cvt_s32_64_nonneg (sd := true) hs hrem_nn (by have := F.h_pbs.2.1; omega)
    refine ⟨?_, ?_, ⟨ht107, ht191⟩, ht105, ht106⟩
    · unfold t141
      have hm_r := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt ht139)
      have hm_b := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_32) (eval64_of_evalInt ht140)
      have ha1 := evalMod64_add (bas := .s) (eval64_of_mod hm_r) (eval64_of_mod hm_b)
      have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_mod ht138)
      have hm_t := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt ht40)
      exact (evalMod64_add (bas := .s)
        (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_selp_zero ht102_0 ha2)) (eval64_of_evalInt ht36)))
        (eval64_of_mod hm_t)).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
    · unfold t171
      have hm_r := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt ht139)
      have hm_b := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_40) (eval64_of_evalInt ht140)
      have ha1 := evalMod64_add (bas := .s) (eval64_of_mod hm_r) (eval64_of_mod hm_b)
      have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_mod ht170)
      have hm_t := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt ht40)
      exact (evalMod64_add (bas := .s)
        (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_selp_zero ht102_0 ha2)) (eval64_of_evalInt ht36)))
        (eval64_of_mod hm_t)).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)

/- Evaluate `t194` (K prev element step), `t195` (byte step = 2*t194), and `t263`/`t266` under `SafeSplitKv`. -/
set_option maxHeartbeats 12000000 in
private theorem eval_k_prev_step {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (hSafe : SafeSplitKv L M₀ sz)
    {cid : Dim3} {t : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1) (ht : t < 128)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (S : SpineFacts L M₀ sz cid t env)
    (hnb_ge2 : 2 ≤ sz.Cap / 128) :
    let nb : ℕ := sz.Cap / 128
    EvalMod64 env M₀ t194
      (if paramInt L 352 .w64 = 0 then
          -128 * signedBits .w64 (paramInt L 56 .w64)
        else
          (pageEntry L M₀ cid.y (((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) -
           pageEntry L M₀ cid.y (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32)) * signedBits .w64 (paramInt L 32 .w64) +
          (((nb - 2 : ℕ) : ℤ) * 128 % paramInt L 368 .w32 -
           ((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32) * signedBits .w64 (paramInt L 56 .w64)) ∧
    (paramInt L 352 .w64 = 0 → EvalMod64 env M₀ t193 (-128 * signedBits .w64 (paramInt L 56 .w64))) ∧
    (paramInt L 352 .w64 ≠ 0 → EvalMod64 env M₀ t192
      ((pageEntry L M₀ cid.y (((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) -
        pageEntry L M₀ cid.y (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32)) * signedBits .w64 (paramInt L 32 .w64) +
       (((nb - 2 : ℕ) : ℤ) * 128 % paramInt L 368 .w32 -
        ((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32) * signedBits .w64 (paramInt L 56 .w64))) := by
  intro nb
  have hcap_pos : 0 < sz.Cap := by omega
  obtain ⟨_, _, hp_last, ht105, _⟩ := eval_kv_last_bases F b hb_eq ht he S hcap_pos
  have hcap_le := F.h_cap.2
  by_cases h352 : paramInt L 352 .w64 = 0
  · simp only [h352, ↓reduceIte, ne_eq, not_true_eq_false, IsEmpty.forall_iff, forall_const]
    have ht184_0 : evalInt env M₀ t184 = some 0 := by simpa [h352] using S.ht184
    have hk_lt24 := (hSafe.2 h352).1
    obtain ⟨_, hk_sb⟩ := (signedBits_nonneg_iff_of_fits F.hbnd_56.1 F.hbnd_56.2).mp F.hs_k.2.2.2
    have ht193 : EvalMod64 env M₀ t193 (-128 * signedBits .w64 (paramInt L 56 .w64)) := by
      unfold t193; rw [hk_sb]
      exact evalInt_neg128_step_sm100 (evalInt_env_param he M₀ F.hload_56) F.hbnd_56.1 (by omega)
    refine ⟨?_, ht193, trivial⟩
    unfold t194; exact evalMod64_selp_zero ht184_0 ht193
  · simp only [h352, ↓reduceIte, ne_eq, not_false_eq_true, forall_const, IsEmpty.forall_iff]
    have ht184_1 : evalInt env M₀ t184 = some 1 := by simpa [h352] using S.ht184
    obtain ⟨ht107, ht191⟩ := hp_last h352
    obtain ⟨hpbs_pos, hpbs_dvd, _, _, _, _⟩ := F.h_pbs.2.2 h352
    have hadd_m256 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t105 (.const 4294967040)) =
        some (((nb - 2 : ℕ) : ℤ) * 128) := by
      rw [evalInt_add32_mod (bas := .s) ht105 (evalInt_const env M₀ 4294967040)]
      apply congrArg some
      have h1 : (nb : ℤ) * 128 + 4294967040 = (((nb - 2 : ℕ) : ℤ) * 128) + 1 * 2 ^ 32 := by
        have : ((nb - 2 : ℕ) : ℤ) = (nb : ℤ) - 2 := by omega
        rw [this]; ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
    have ht187 : evalInt env M₀ t187 = some (((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t187
      exact evalInt_div_s32_var hadd_m256 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
    let qn2 : Nat := (((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32).toNat
    have hqn2_eq : (qn2 : ℤ) = ((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos))
    have hq2_lt : (qn2 : ℤ) * paramInt L 368 .w32 < (sz.Cap : ℤ) := by
      rw [hqn2_eq]
      have h1 : ((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 * paramInt L 368 .w32 ≤ ((nb - 2 : ℕ) : ℤ) * 128 := by
        have := Int.emod_nonneg (((nb - 2 : ℕ) : ℤ) * 128) (by omega : paramInt L 368 .w32 ≠ 0)
        have := Int.emod_add_mul_ediv (((nb - 2 : ℕ) : ℤ) * 128) (paramInt L 368 .w32); linarith
      have : ((nb - 2 : ℕ) : ℤ) * 128 < (sz.Cap : ℤ) := by dsimp only [nb]; have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      linarith
    have hbt2 : evalInt env M₀ (.app1 (.initCell .w32) t188) = some (pageEntry L M₀ cid.y (((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32)) := by
      unfold t188; simpa [hqn2_eq] using (eval_paged_bt_t104 F b hb_eq he S h352 (by simpa [hqn2_eq] using ht187) hq2_lt).2
    have hpe2 := (F.h_batch b).hbt_cell qn2 h352 hq2_lt; rw [hqn2_eq, ← hb_eq] at hpe2
    let qn1 : Nat := (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32).toNat
    have hqn1_eq : (qn1 : ℤ) = ((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos))
    have hq1_lt : (qn1 : ℤ) * paramInt L 368 .w32 < (sz.Cap : ℤ) := by
      rw [hqn1_eq]
      have h1 : ((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 * paramInt L 368 .w32 ≤ ((nb - 1 : ℕ) : ℤ) * 128 := by
        have := Int.emod_nonneg (((nb - 1 : ℕ) : ℤ) * 128) (by omega : paramInt L 368 .w32 ≠ 0)
        have := Int.emod_add_mul_ediv (((nb - 1 : ℕ) : ℤ) * 128) (paramInt L 368 .w32); linarith
      have : ((nb - 1 : ℕ) : ℤ) * 128 < (sz.Cap : ℤ) := by dsimp only [nb]; have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      linarith
    have hpe1 := (F.h_batch b).hbt_cell qn1 h352 hq1_lt; rw [hqn1_eq, ← hb_eq] at hpe1
    have hsub_bt := evalInt_sub32_mod (bas := .s) hbt2 ht191
    have hc_bt := eval64_cvt_s32_signed hsub_bt (by dsimp only [nb] at hpe1 hpe2 ⊢; have := hpe1.1; have := hpe1.2.1; have := hpe2.1; have := hpe2.2.1; omega) (by dsimp only [nb] at hpe1 hpe2 ⊢; have := hpe1.1; have := hpe1.2.1; have := hpe2.1; have := hpe2.2.1; omega) (Int.emod_emod _ _)
    have hm_bt := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_32) hc_bt
    have hdiff_q := paged_prev_sub_cur (blk := ((nb - 2 : ℕ) : ℤ)) (by positivity) hpbs_pos hpbs_dvd
    have hnb1_eq : (((nb - 2 : ℕ) : ℤ) + 1) = ((nb - 1 : ℕ) : ℤ) := by omega
    rw [hnb1_eq] at hdiff_q
    have hsub_q := evalInt_sub32_exact (bas := .s) ht107 ht187 (by dsimp only [nb] at hdiff_q ⊢; have := hdiff_q.1; omega) (by dsimp only [nb] at hdiff_q ⊢; have := hdiff_q.2; omega)
    have hmad := evalInt_madLo32_mod (bas := .s) hsub_q (evalInt_env_param he M₀ F.hload_368) (evalInt_const env M₀ 4294967168)
    have hmad_mod : ((((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 + 4294967168) % 2 ^ 32 =
        ((((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128) % 2 ^ 32 := by
      have h1 : (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 + 4294967168 =
          ((((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128) + 1 * 2 ^ 32 := by ring
      rw [h1, Int.add_mul_emod_self_right]
    have hmad_bnd : -2 ^ 31 ≤ (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128 ∧
        (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128 < 2 ^ 31 := by
      have hq01 : ((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 = 0 ∨
          ((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 = 1 := by
        have := hdiff_q.1; have := hdiff_q.2; omega
      rcases hq01 with hq | hq <;> (rw [hq]; have := F.h_pbs.2.1; omega)
    have hc_mad := eval64_cvt_s32_signed hmad hmad_bnd.1 hmad_bnd.2 ((Int.emod_emod _ _).trans hmad_mod)
    have hm_mad := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) hc_mad
    have hrem_rel : ((((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128) =
        ((nb - 2 : ℕ) : ℤ) * 128 % paramInt L 368 .w32 - ((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32 := by
      have h1 := Int.emod_add_mul_ediv (((nb - 1 : ℕ) : ℤ) * 128) (paramInt L 368 .w32)
      have h2 := Int.emod_add_mul_ediv (((nb - 2 : ℕ) : ℤ) * 128) (paramInt L 368 .w32)
      have h3 : ((nb - 1 : ℕ) : ℤ) * 128 - ((nb - 2 : ℕ) : ℤ) * 128 = 128 := by omega
      linarith
    have ht192 : EvalMod64 env M₀ t192
        ((pageEntry L M₀ cid.y (((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) -
          pageEntry L M₀ cid.y (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32)) * signedBits .w64 (paramInt L 32 .w64) +
         (((nb - 2 : ℕ) : ℤ) * 128 % paramInt L 368 .w32 - ((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32) * signedBits .w64 (paramInt L 56 .w64)) := by
      unfold t192
      exact (evalMod64_add (bas := .s) (eval64_of_mod hm_bt) (eval64_of_mod hm_mad)).trans
        (by apply congrArg (fun z => some (z % 2 ^ 64)); rw [hrem_rel]; ring)
    refine ⟨?_, trivial, ht192⟩
    unfold t194; exact evalMod64_selp_true ht184_1 ht192 _

set_option maxHeartbeats 16000000 in
private theorem eval_v_loop_base {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (hSafe : SafeSplitKv L M₀ sz)
    {cid : Dim3} {t : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1) (ht : t < 128)
    {iter : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hiter_v : env (.iter 0) = some (.int iter))
    (S : SpineFacts L M₀ sz cid t env)
    (hnb_ge2 : 2 ≤ sz.Cap / 128) (hiter_le : iter ≤ sz.Cap / 128 - 2) :
    let nb : ℕ := sz.Cap / 128
    EvalMod64 env M₀ t238 (paramInt L 16 .w64 +
      ((if paramInt L 352 .w64 = 0 then
          batchCacheIdx L M₀ cid.y * signedBits .w64 (paramInt L 40 .w64) +
          (((nb - 2 - iter) * 128 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64)
        else
          pageEntry L M₀ cid.y (((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * signedBits .w64 (paramInt L 40 .w64) +
          ((((nb - 2 - iter : ℕ) : ℤ) * 128 % paramInt L 368 .w32) + (t / 8 : ℕ)) * signedBits .w64 (paramInt L 64 .w64)) +
       ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 88 .w64) +
       (((t % 8) * 8 : ℕ) : ℤ)) * 2) := by
  intro nb
  have hcap_pos : 0 < sz.Cap := by omega
  have hcap_le := F.h_cap.2
  obtain ⟨_, hv_off, hp_last, _, ht106⟩ := eval_kv_last_bases F b hb_eq ht he S hcap_pos
  have hv_last := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16)
    (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
  change EvalMod64 env M₀ t172 _ at hv_last
  have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, hiter_v]
  have ht234 : EvalMod64 env M₀ t234 (signedBits .w64 (paramInt L 64 .w64) * (iter : ℤ) * (-256)) := by
    unfold t234
    exact evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt hit_ev))) (eval64_const env M₀ (-256))
  by_cases h352 : paramInt L 352 .w64 = 0
  · simp only [h352, ↓reduceIte] at hv_last ⊢
    have ht184_0 : evalInt env M₀ t184 = some 0 := by simpa [h352] using S.ht184
    have hv_lt24 := (hSafe.2 h352).2
    obtain ⟨_, hv_sb⟩ := (signedBits_nonneg_iff_of_fits F.hbnd_64.1 F.hbnd_64.2).mp F.hs_v.2.2.2
    have hstep_v : EvalMod64 env M₀ (.app2 (.shr ⟨.s, .w64⟩) (.app1 (.iun .neg ⟨.s, .w64⟩) (.app2 (.shl ⟨.b, .w64⟩) (.var (.param 64 .w64)) (.const 39))) (.const 32)) (-128 * signedBits .w64 (paramInt L 64 .w64)) := by
      rw [hv_sb]
      exact evalInt_neg128_step_sm100 (evalInt_env_param he M₀ F.hload_64) F.hbnd_64.1 (by omega)
    have ht237 : EvalMod64 env M₀ t237 (-128 * signedBits .w64 (paramInt L 64 .w64)) := by
      unfold t237; exact evalMod64_selp_zero ht184_0 hstep_v
    have hbase := evalMod64_add (bas := .u) (eval64_of_mod hv_last) (eval64_of_mod ht234)
    have hrow_rel : (((nb - 2 - iter) * 128 + t / 8 : ℕ) : ℤ) =
        (((nb - 1) * 128 + t / 8 : ℕ) : ℤ) - 128 * (iter : ℤ) - 128 := by omega
    unfold t238
    exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_selp_zero ht184_0 hbase))
      (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht237) (eval64_of_mod ht237)))).trans
      (by apply congrArg (fun z => some (z % 2 ^ 64)); rw [hrow_rel]; ring)
  · simp only [h352, ↓reduceIte] at hv_last ⊢
    have ht184_1 : evalInt env M₀ t184 = some 1 := by simpa [h352] using S.ht184
    obtain ⟨ht107, ht191⟩ := hp_last h352
    obtain ⟨hpbs_pos, hpbs_dvd, _, _, _, _⟩ := F.h_pbs.2.2 h352
    have ht221 : evalInt env M₀ t221 = some ((-(iter : ℤ) * 128) % 2 ^ 32) := by
      unfold t221; rw [evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ (-128))]; apply congrArg some; ring_nf
    have ht222 : evalInt env M₀ t222 = some (((nb - 1 - iter : ℕ) : ℤ) * 128) := by
      unfold t222
      rw [evalInt_add32_mod (bas := .s) ht106 ht221, Int.add_emod_emod,
          show ((nb - 1 : ℕ) : ℤ) * 128 + -(iter : ℤ) * 128 = ((nb - 1 - iter : ℕ) : ℤ) * 128 by omega,
          Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
    have ht222_m128 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t222 (.const 4294967168)) =
        some (((nb - 2 - iter : ℕ) : ℤ) * 128) := by
      rw [evalInt_add32_mod (bas := .s) ht222 (evalInt_const env M₀ 4294967168)]
      apply congrArg some
      have h1 : ((nb - 1 - iter : ℕ) : ℤ) * 128 + 4294967168 = (((nb - 2 - iter : ℕ) : ℤ) * 128) + 1 * 2 ^ 32 := by
        have : ((nb - 2 - iter : ℕ) : ℤ) = ((nb - 1 - iter : ℕ) : ℤ) - 1 := by omega
        rw [this]; ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
    have ht231 : evalInt env M₀ t231 = some (((nb - 1 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t231; exact evalInt_div_s32_var ht222 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
    have ht223 : evalInt env M₀ t223 = some (((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t223; exact evalInt_div_s32_var ht222_m128 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
    have hq_ok : ∀ (m : ℕ), m < nb →
        let qn : ℕ := ((m : ℤ) * 128 / paramInt L 368 .w32).toNat
        (qn : ℤ) = (m : ℤ) * 128 / paramInt L 368 .w32 ∧ (qn : ℤ) * paramInt L 368 .w32 < (sz.Cap : ℤ) := by
      intro m hm; dsimp only
      have hnn := Int.ediv_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ) * 128) (le_of_lt hpbs_pos)
      have heq := Int.toNat_of_nonneg hnn
      refine ⟨heq, ?_⟩; rw [heq]
      have h1 : (m : ℤ) * 128 / paramInt L 368 .w32 * paramInt L 368 .w32 ≤ (m : ℤ) * 128 := by
        have := Int.emod_nonneg ((m : ℤ) * 128) (by omega : paramInt L 368 .w32 ≠ 0)
        have := Int.emod_add_mul_ediv ((m : ℤ) * 128) (paramInt L 368 .w32); linarith
      have : (m : ℤ) * 128 < (sz.Cap : ℤ) := by dsimp only [nb] at hm; have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      linarith
    obtain ⟨hq1_eq, hq1_lt⟩ := hq_ok (nb - 1 - iter) (by omega)
    obtain ⟨hq2_eq, hq2_lt⟩ := hq_ok (nb - 2 - iter) (by omega)
    obtain ⟨hq3_eq, hq3_lt⟩ := hq_ok (nb - 1) (by omega)
    have ht235 : evalInt env M₀ t235 = some (pageEntry L M₀ cid.y (((nb - 1 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32)) := by
      unfold t235 t232; simpa [hq1_eq] using (eval_paged_bt_t104 F b hb_eq he S h352 (by simpa [hq1_eq] using ht231) hq1_lt).2
    have ht236 : evalInt env M₀ t236 = some (pageEntry L M₀ cid.y (((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32)) := by
      unfold t236 t224; simpa [hq2_eq] using (eval_paged_bt_t104 F b hb_eq he S h352 (by simpa [hq2_eq] using ht223) hq2_lt).2
    have hpe1 := (F.h_batch b).hbt_cell _ h352 hq1_lt; rw [hq1_eq, ← hb_eq] at hpe1
    have hpe2 := (F.h_batch b).hbt_cell _ h352 hq2_lt; rw [hq2_eq, ← hb_eq] at hpe2
    have hpe3 := (F.h_batch b).hbt_cell _ h352 hq3_lt; rw [hq3_eq, ← hb_eq] at hpe3
    have hc_235 := evalInt_cvt_s32_64_nonneg (sd := false) ht235 hpe1.1 hpe1.2.1
    have hc_191 := evalInt_cvt_s32_64_nonneg (sd := false) ht191 hpe3.1 hpe3.2.1
    have hq107_le := Int.ediv_le_self (paramInt L 368 .w32) (by positivity : (0 : ℤ) ≤ ((nb - 1 : ℕ) : ℤ) * 128)
    have hq231_le := Int.ediv_le_self (paramInt L 368 .w32) (by positivity : (0 : ℤ) ≤ ((nb - 1 - iter : ℕ) : ℤ) * 128)
    have hc_107 := evalInt_cvt_s32_64_nonneg (sd := false) ht107 (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos)) (by dsimp only [nb] at hq107_le ⊢; omega)
    have hc_231 := evalInt_cvt_s32_64_nonneg (sd := false) ht231 (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos)) (by dsimp only [nb] at hq231_le ⊢; omega)
    have hp1 := evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_evalInt hc_231) (eval64_stride he M₀ F.hload_64))) (eval64_of_evalInt S.ht198))) (eval64_const env M₀ (-2))
    have hp2 := evalMod64_add (bas := .s) (eval64_of_mod hp1) (eval64_of_mod ht234)
    have hp3 := evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) (eval64_of_evalInt hc_107))) (eval64_of_evalInt S.ht198))) (eval64_const env M₀ 2)
    have hp4 := evalMod64_add (bas := .s) (eval64_of_mod hp2) (eval64_of_mod hp3)
    have hp5 := evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_evalInt hc_191) (eval64_stride he M₀ F.hload_40))) (eval64_const env M₀ (-2))
    have hp6 := evalMod64_add (bas := .s) (eval64_of_mod hp4) (eval64_of_mod hp5)
    have hp7 := evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_40) (eval64_of_evalInt hc_235))) (eval64_const env M₀ 2)
    have hp8 := evalMod64_add (bas := .s) (eval64_of_mod hp6) (eval64_of_mod hp7)
    have hbase := evalMod64_add (bas := .u) (eval64_of_mod hv_last) (eval64_of_mod hp8)
    have hsub_bt := evalInt_sub32_mod (bas := .s) ht236 ht235
    have hc_bt := eval64_cvt_s32_signed hsub_bt (by have := hpe1.1; have := hpe1.2.1; have := hpe2.1; have := hpe2.2.1; omega) (by have := hpe1.1; have := hpe1.2.1; have := hpe2.1; have := hpe2.2.1; omega) (Int.emod_emod _ _)
    have hm_bt := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_40) hc_bt
    have hdiff_q := paged_prev_sub_cur (blk := ((nb - 2 - iter : ℕ) : ℤ)) (by positivity) hpbs_pos hpbs_dvd
    have hnb_step : (((nb - 2 - iter : ℕ) : ℤ) + 1) = ((nb - 1 - iter : ℕ) : ℤ) := by omega
    rw [hnb_step] at hdiff_q
    have hsub_q := evalInt_sub32_exact (bas := .s) ht231 ht223 (by have := hdiff_q.1; omega) (by have := hdiff_q.2; omega)
    have hmad := evalInt_madLo32_mod (bas := .s) hsub_q (evalInt_env_param he M₀ F.hload_368) (evalInt_const env M₀ 4294967168)
    have hmad_mod : ((((nb - 1 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 + 4294967168) % 2 ^ 32 =
        ((((nb - 1 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128) % 2 ^ 32 := by
      have h1 : (((nb - 1 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 + 4294967168 =
          ((((nb - 1 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128) + 1 * 2 ^ 32 := by ring
      rw [h1, Int.add_mul_emod_self_right]
    have hmad_bnd : -2 ^ 31 ≤ (((nb - 1 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128 ∧
        (((nb - 1 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128 < 2 ^ 31 := by
      have hq01 : ((nb - 1 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 = 0 ∨
          ((nb - 1 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 = 1 := by
        have := hdiff_q.1; have := hdiff_q.2; omega
      rcases hq01 with hq | hq <;> (rw [hq]; have := F.h_pbs.2.1; omega)
    have hc_mad := eval64_cvt_s32_signed hmad hmad_bnd.1 hmad_bnd.2 ((Int.emod_emod _ _).trans hmad_mod)
    have hm_mad := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_64) hc_mad
    have hstep := evalMod64_add (bas := .s) (eval64_of_mod hm_bt) (eval64_of_mod hm_mad)
    have ht237 := evalMod64_selp_true ht184_1 hstep (.app2 (.shr ⟨.s, .w64⟩) (.app1 (.iun .neg ⟨.s, .w64⟩) (.app2 (.shl ⟨.b, .w64⟩) (.var (.param 64 .w64)) (.const 39))) (.const 32))
    change EvalMod64 env M₀ t237 _ at ht237
    have hrem_rel : (((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32) - 128 * (iter : ℤ) +
        (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 -
        (((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128 =
        ((nb - 2 - iter : ℕ) : ℤ) * 128 % paramInt L 368 .w32 := by
      have h1 := Int.emod_add_mul_ediv (((nb - 1 : ℕ) : ℤ) * 128) (paramInt L 368 .w32)
      have h2 := Int.emod_add_mul_ediv (((nb - 2 - iter : ℕ) : ℤ) * 128) (paramInt L 368 .w32)
      have h3 : ((nb - 1 : ℕ) : ℤ) * 128 - 128 * (iter : ℤ) - 128 = ((nb - 2 - iter : ℕ) : ℤ) * 128 := by omega
      linarith
    unfold t238
    exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_selp_true ht184_1 hbase _))
      (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht237) (eval64_of_mod ht237)))).trans
      (by apply congrArg (fun z => some (z % 2 ^ 64)); rw [← hrem_rel]; ring)

set_option maxHeartbeats 16000000 in
private theorem eval_k_loop_base {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) (hSafe : SafeSplitKv L M₀ sz)
    {cid : Dim3} {t : Nat} (b : Fin sz.B) (hb_eq : cid.y = b.1) (ht : t < 128)
    {iter : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hiter_v : env (.iter 0) = some (.int iter))
    (S : SpineFacts L M₀ sz cid t env)
    (hnb_ge2 : 2 ≤ sz.Cap / 128) (hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2) :
    let nb : ℕ := sz.Cap / 128
    EvalMod64 env M₀ t268 (paramInt L 8 .w64 +
      ((if paramInt L 352 .w64 = 0 then
          batchCacheIdx L M₀ cid.y * signedBits .w64 (paramInt L 32 .w64) +
          (((nb - 3 - iter) * 128 + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 56 .w64)
        else
          pageEntry L M₀ cid.y (((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * signedBits .w64 (paramInt L 32 .w64) +
          ((((nb - 3 - iter : ℕ) : ℤ) * 128 % paramInt L 368 .w32) + (t / 8 : ℕ)) * signedBits .w64 (paramInt L 56 .w64)) +
       ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
       (((t % 8) * 8 : ℕ) : ℤ)) * 2) := by
  intro nb
  have hcap_pos : 0 < sz.Cap := by omega
  have hcap_le := F.h_cap.2
  obtain ⟨hk_off, _, _, _, ht106⟩ := eval_kv_last_bases F b hb_eq ht he S hcap_pos
  obtain ⟨_, ht193_of, ht192_of⟩ := eval_k_prev_step F hSafe b hb_eq ht he S hnb_ge2
  have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, hiter_v]
  have ht264 : EvalMod64 env M₀ t264 ((iter : ℤ) * signedBits .w64 (paramInt L 56 .w64) * (-256)) := by
    unfold t264
    exact evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_stride he M₀ F.hload_56))) (eval64_const env M₀ (-256))
  by_cases h352 : paramInt L 352 .w64 = 0
  · simp only [h352, ↓reduceIte] at hk_off ⊢
    have ht184_0 : evalInt env M₀ t184 = some 0 := by simpa [h352] using S.ht184
    have ht193 := ht193_of h352
    have ht266 := evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod ht193)
    change EvalMod64 env M₀ t266 _ at ht266
    have hprev_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht266) (eval64_of_mod ht266)))
    have hbase := evalMod64_add (bas := .u) (eval64_of_mod hprev_b) (eval64_of_mod ht264)
    have ht267 : EvalMod64 env M₀ t267 (-128 * signedBits .w64 (paramInt L 56 .w64)) := by
      unfold t267; exact evalMod64_selp_zero ht184_0 ht193
    have hrow_rel : (((nb - 3 - iter) * 128 + t / 8 : ℕ) : ℤ) =
        (((nb - 1) * 128 + t / 8 : ℕ) : ℤ) - 128 - 128 * (iter : ℤ) - 128 := by omega
    unfold t268
    exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_selp_zero ht184_0 hbase))
      (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht267) (eval64_of_mod ht267)))).trans
      (by apply congrArg (fun z => some (z % 2 ^ 64)); rw [hrow_rel]; ring)
  · simp only [h352, ↓reduceIte] at hk_off ⊢
    have ht184_1 : evalInt env M₀ t184 = some 1 := by simpa [h352] using S.ht184
    have ht192 := ht192_of h352
    obtain ⟨hpbs_pos, hpbs_dvd, _, _, _, _⟩ := F.h_pbs.2.2 h352
    have ht263 := evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod ht192)
    change EvalMod64 env M₀ t263 _ at ht263
    have hprev_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht263) (eval64_of_mod ht263)))
    have ht221 : evalInt env M₀ t221 = some ((-(iter : ℤ) * 128) % 2 ^ 32) := by
      unfold t221; rw [evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ (-128))]; apply congrArg some; ring_nf
    have ht222 : evalInt env M₀ t222 = some (((nb - 1 - iter : ℕ) : ℤ) * 128) := by
      unfold t222
      rw [evalInt_add32_mod (bas := .s) ht106 ht221, Int.add_emod_emod,
          show ((nb - 1 : ℕ) : ℤ) * 128 + -(iter : ℤ) * 128 = ((nb - 1 - iter : ℕ) : ℤ) * 128 by omega,
          Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
    have ht222_m128 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t222 (.const 4294967168)) = some (((nb - 2 - iter : ℕ) : ℤ) * 128) := by
      rw [evalInt_add32_mod (bas := .s) ht222 (evalInt_const env M₀ 4294967168)]
      apply congrArg some
      have h1 : ((nb - 1 - iter : ℕ) : ℤ) * 128 + 4294967168 = (((nb - 2 - iter : ℕ) : ℤ) * 128) + 1 * 2 ^ 32 := by
        have : ((nb - 2 - iter : ℕ) : ℤ) = ((nb - 1 - iter : ℕ) : ℤ) - 1 := by omega
        rw [this]; ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
    have ht222_m256 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t222 (.const 4294967040)) = some (((nb - 3 - iter : ℕ) : ℤ) * 128) := by
      rw [evalInt_add32_mod (bas := .s) ht222 (evalInt_const env M₀ 4294967040)]
      apply congrArg some
      have h1 : ((nb - 1 - iter : ℕ) : ℤ) * 128 + 4294967040 = (((nb - 3 - iter : ℕ) : ℤ) * 128) + 1 * 2 ^ 32 := by
        have : ((nb - 3 - iter : ℕ) : ℤ) = ((nb - 1 - iter : ℕ) : ℤ) - 2 := by omega
        rw [this]; ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
    have ht106_m128 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t106 (.const 4294967168)) = some (((nb - 2 : ℕ) : ℤ) * 128) := by
      rw [evalInt_add32_mod (bas := .s) ht106 (evalInt_const env M₀ 4294967168)]
      apply congrArg some
      have h1 : ((nb - 1 : ℕ) : ℤ) * 128 + 4294967168 = (((nb - 2 : ℕ) : ℤ) * 128) + 1 * 2 ^ 32 := by
        have : ((nb - 2 : ℕ) : ℤ) = ((nb - 1 : ℕ) : ℤ) - 1 := by omega
        rw [this]; ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
    have ht223 : evalInt env M₀ t223 = some (((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t223; exact evalInt_div_s32_var ht222_m128 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
    have ht260 : evalInt env M₀ t260 = some (((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t260; exact evalInt_div_s32_var ht222_m256 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
    have ht265 : evalInt env M₀ t265 = some (((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t265; exact evalInt_div_s32_var ht106_m128 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
    have hq_ok : ∀ (m : ℕ), m < nb →
        let qn : ℕ := ((m : ℤ) * 128 / paramInt L 368 .w32).toNat
        (qn : ℤ) = (m : ℤ) * 128 / paramInt L 368 .w32 ∧ (qn : ℤ) * paramInt L 368 .w32 < (sz.Cap : ℤ) := by
      intro m hm; dsimp only
      have hnn := Int.ediv_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ) * 128) (le_of_lt hpbs_pos)
      have heq := Int.toNat_of_nonneg hnn
      refine ⟨heq, ?_⟩; rw [heq]
      have h1 : (m : ℤ) * 128 / paramInt L 368 .w32 * paramInt L 368 .w32 ≤ (m : ℤ) * 128 := by
        have := Int.emod_nonneg ((m : ℤ) * 128) (by omega : paramInt L 368 .w32 ≠ 0)
        have := Int.emod_add_mul_ediv ((m : ℤ) * 128) (paramInt L 368 .w32); linarith
      have : (m : ℤ) * 128 < (sz.Cap : ℤ) := by dsimp only [nb] at hm; have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      linarith
    obtain ⟨hq1_eq, hq1_lt⟩ := hq_ok (nb - 2 - iter) (by omega)
    obtain ⟨hq2_eq, hq2_lt⟩ := hq_ok (nb - 3 - iter) (by omega)
    obtain ⟨hq3_eq, hq3_lt⟩ := hq_ok (nb - 2) (by omega)
    have ht236 : evalInt env M₀ t236 = some (pageEntry L M₀ cid.y (((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32)) := by
      unfold t236 t224; simpa [hq1_eq] using (eval_paged_bt_t104 F b hb_eq he S h352 (by simpa [hq1_eq] using ht223) hq1_lt).2
    have hbt261 : evalInt env M₀ (.app1 (.initCell .w32) t261) = some (pageEntry L M₀ cid.y (((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32)) := by
      unfold t261; simpa [hq2_eq] using (eval_paged_bt_t104 F b hb_eq he S h352 (by simpa [hq2_eq] using ht260) hq2_lt).2
    have hbt265 : evalInt env M₀ (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) t186 (.app2 (.mulWide ⟨.s, .w32⟩) t265 (.const 4)))) =
        some (pageEntry L M₀ cid.y (((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32)) := by
      simpa [hq3_eq] using (eval_paged_bt_t104 F b hb_eq he S h352 (by simpa [hq3_eq] using ht265) hq3_lt).2
    have hpe1 := (F.h_batch b).hbt_cell _ h352 hq1_lt; rw [hq1_eq, ← hb_eq] at hpe1
    have hpe2 := (F.h_batch b).hbt_cell _ h352 hq2_lt; rw [hq2_eq, ← hb_eq] at hpe2
    have hpe3 := (F.h_batch b).hbt_cell _ h352 hq3_lt; rw [hq3_eq, ← hb_eq] at hpe3
    have hc_236 := evalInt_cvt_s32_64_nonneg (sd := false) ht236 hpe1.1 hpe1.2.1
    have hc_265_bt := evalInt_cvt_s32_64_nonneg (sd := false) hbt265 hpe3.1 hpe3.2.1
    have hq265_le := Int.ediv_le_self (paramInt L 368 .w32) (by positivity : (0 : ℤ) ≤ ((nb - 2 : ℕ) : ℤ) * 128)
    have hq223_le := Int.ediv_le_self (paramInt L 368 .w32) (by positivity : (0 : ℤ) ≤ ((nb - 2 - iter : ℕ) : ℤ) * 128)
    have hc_265 := evalInt_cvt_s32_64_nonneg (sd := false) ht265 (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos)) (by dsimp only [nb] at hq265_le ⊢; omega)
    have hc_223 := evalInt_cvt_s32_64_nonneg (sd := false) ht223 (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos)) (by dsimp only [nb] at hq223_le ⊢; omega)
    have hp1 := evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt hc_223))) (eval64_of_evalInt S.ht198))) (eval64_const env M₀ (-2))
    have hp2 := evalMod64_add (bas := .s) (eval64_of_mod ht264) (eval64_of_mod hp1)
    have hp3 := evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) (eval64_of_evalInt hc_265))) (eval64_of_evalInt S.ht198))) (eval64_const env M₀ 2)
    have hp4 := evalMod64_add (bas := .s) (eval64_of_mod hp2) (eval64_of_mod hp3)
    have hp5 := evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_evalInt hc_236) (eval64_stride he M₀ F.hload_32))) (eval64_const env M₀ 2)
    have hp6 := evalMod64_add (bas := .s) (eval64_of_mod hp4) (eval64_of_mod hp5)
    have hp7 := evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_evalInt hc_265_bt) (eval64_stride he M₀ F.hload_32))) (eval64_const env M₀ (-2))
    have hp8 := evalMod64_add (bas := .s) (eval64_of_mod hp6) (eval64_of_mod hp7)
    have hbase := evalMod64_add (bas := .u) (eval64_of_mod hprev_b) (eval64_of_mod hp8)
    have hsub_bt := evalInt_sub32_mod (bas := .s) hbt261 ht236
    have hc_bt := eval64_cvt_s32_signed hsub_bt (by have := hpe1.1; have := hpe1.2.1; have := hpe2.1; have := hpe2.2.1; omega) (by have := hpe1.1; have := hpe1.2.1; have := hpe2.1; have := hpe2.2.1; omega) (Int.emod_emod _ _)
    have hm_bt := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_32) hc_bt
    have hdiff_q := paged_prev_sub_cur (blk := ((nb - 3 - iter : ℕ) : ℤ)) (by positivity) hpbs_pos hpbs_dvd
    have hnb_step : (((nb - 3 - iter : ℕ) : ℤ) + 1) = ((nb - 2 - iter : ℕ) : ℤ) := by omega
    rw [hnb_step] at hdiff_q
    have hsub_q := evalInt_sub32_exact (bas := .s) ht223 ht260 (by have := hdiff_q.1; omega) (by have := hdiff_q.2; omega)
    have hmad := evalInt_madLo32_mod (bas := .s) hsub_q (evalInt_env_param he M₀ F.hload_368) (evalInt_const env M₀ 4294967168)
    have hmad_mod : ((((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 + 4294967168) % 2 ^ 32 =
        ((((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128) % 2 ^ 32 := by
      have h1 : (((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 + 4294967168 =
          ((((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128) + 1 * 2 ^ 32 := by ring
      rw [h1, Int.add_mul_emod_self_right]
    have hmad_bnd : -2 ^ 31 ≤ (((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128 ∧
        (((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128 < 2 ^ 31 := by
      have hq01 : ((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 = 0 ∨
          ((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 - ((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32 = 1 := by
        have := hdiff_q.1; have := hdiff_q.2; omega
      rcases hq01 with hq | hq <;> (rw [hq]; have := F.h_pbs.2.1; omega)
    have hc_mad := eval64_cvt_s32_signed hmad hmad_bnd.1 hmad_bnd.2 ((Int.emod_emod _ _).trans hmad_mod)
    have hm_mad := evalMod64_mulLo (bas := .s) (eval64_stride he M₀ F.hload_56) hc_mad
    have hstep := evalMod64_add (bas := .s) (eval64_of_mod hm_bt) (eval64_of_mod hm_mad)
    have ht267 := evalMod64_selp_true ht184_1 hstep t193
    change EvalMod64 env M₀ t267 _ at ht267
    have hrem_rel : (((nb - 2 : ℕ) : ℤ) * 128 % paramInt L 368 .w32) - 128 * (iter : ℤ) +
        (((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 -
        (((nb - 3 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 - 128 =
        ((nb - 3 - iter : ℕ) : ℤ) * 128 % paramInt L 368 .w32 := by
      have h1 := Int.emod_add_mul_ediv (((nb - 2 : ℕ) : ℤ) * 128) (paramInt L 368 .w32)
      have h2 := Int.emod_add_mul_ediv (((nb - 3 - iter : ℕ) : ℤ) * 128) (paramInt L 368 .w32)
      have h3 : ((nb - 2 : ℕ) : ℤ) * 128 - 128 * (iter : ℤ) - 128 = ((nb - 3 - iter : ℕ) : ℤ) * 128 := by omega
      linarith
    unfold t268
    exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_selp_true ht184_1 hbase _))
      (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht267) (eval64_of_mod ht267)))).trans
      (by apply congrArg (fun z => some (z % 2 ^ 64)); rw [← hrem_rel]; ring)

/-! ## 7. Bridge Lemmas for `ReadEventsLand` & `WriteEventLands` -/

private theorem q_read_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : (memSpec (𝕜 := 𝕜)).State sz} {i_in : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {r : ReadEventSummary} {r_idxs : List SymTerm} {row_off d_off : Nat}
    (hlift : r.lift = .elems (ViewElem.mk 0 r_idxs) 8)
    (hloop : r.loop = none) (hbytes : r.bytes = 16)
    (hrow_d : row_off ≤ 48) (hd_d : d_off = 0 ∨ d_off = 64)
    (heval : ∀ (cid : Dim3) (t : Nat), cid.x < L.nctaid.x → cid.y < L.nctaid.y → cid.z < L.nctaid.z → t < 128 →
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ r.guard →
      let env := cutIterEnv cuts L cid t none 0
      (ViewElem.mk 0 r_idxs).indicesAt env M₀ = some [(cid.y : ℤ), ((64 * cid.x + row_off + t / 8 : ℕ) : ℤ), (cid.z : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)] ∧
      EvalMod64 env M₀ r.addr (paramInt L 0 .w64 +
        ((cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) +
         ((64 * cid.x + row_off + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 48 .w64) +
         (cid.z : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
         (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2)) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts r := by
  unfold StructuralSummary.ReadEventLands; rw [hlift]; dsimp only
  intro cid t hgrid; rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  rw [hloop]; refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
  subst hiter
  obtain ⟨view, hvw, f_lay, hfl, hsh, hreal, hev_view⟩ := eval_q_view F hlay
  obtain ⟨hidx, had⟩ := heval cid t hcx hcy hcz ht hgd
  refine ⟨view, hvw, f_lay, hfl, _, hidx, _, had, by decide, fun j hj => ?_⟩
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have hgx := F.hgx; have hp180 := F.h_p180 b.pos
  rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
  have hq_eq := (F.h_batch b).hq_eq
  have hrow_lt : 64 * cid.x + row_off + t / 8 < sz.seqlen_q b := by have := F.h_even_mn.2.2.2.2.2; omega
  have hcol_lt : (t % 8) * 8 + d_off + j < sz.D := by have := F.h_d; omega
  refine ⟨Or.inr ?_, fun e he_e => ?_⟩
  · simp only [bumpLast]; rw [hsh]
    exact ⟨⟨Nat.cast_nonneg _, by rw [← F.hgy]; exact_mod_cast hcy⟩,
      ⟨by positivity, by simp only [Int.toNat_natCast]; exact_mod_cast hrow_lt⟩,
      ⟨Nat.cast_nonneg _, by have h1 : cid.z < sz.Hk * sz.G := F.hgz ▸ hcz; exact_mod_cast h1⟩,
      ⟨by positivity, by exact_mod_cast hcol_lt⟩⟩
  · simp only [bumpLast] at he_e
    have hp := hev_view e _ _ _ _ he_e
    refine ⟨_, .float .bf16, .w16, hp, rfl, by rw [hbytes]; rfl, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, hreal e⟩⟩
    · apply congrArg (fun z => z % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
    · rw [hbytes]
      have hbt : (8 : ℤ) ∣ (cid.y : ℤ) * signedBits .w64 (paramInt L 24 .w64) := dvd_mul_of_dvd_right F.hs_q.1 _
      have hd0 : (8 : ℤ) ∣ (((t % 8) * 8 + d_off : ℕ) : ℤ) := by
        rcases hd_d with rfl | rfl
        · exact ⟨(t % 8 : ℤ), by push_cast; ring⟩
        · exact ⟨(t % 8 : ℤ) + 8, by push_cast; ring⟩
      simpa [Width.bytes] using qkv_addr_mod16 F.hp_align.1 hbt F.hs_q.2.1 F.hs_q.2.2 hd0 (r := ((64 * cid.x + row_off + t / 8 : ℕ) : ℤ)) (h := (cid.z : ℤ)) (j := (j : ℤ))

private theorem kv_read_lands_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : (memSpec (𝕜 := 𝕜)).State sz} {i_in : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {vw : Nat} (hvw : vw = 15 ∨ vw = 16)
    {r : ReadEventSummary} {r_idxs : List SymTerm} {d_off : Nat}
    (hlift : r.lift = .elems (ViewElem.mk vw r_idxs) 8)
    (hbytes : r.bytes = 16) (hd_d : d_off = 0 ∨ d_off = 64)
    (htc : ∀ (cid : Dim3) (t : Nat), InGrid L summary.ntid cid t → LoopSummary.TripsCounted r.loop (cutThreadEnv cuts L cid t) M₀)
    (heval : ∀ (cid : Dim3) (t iter : Nat), cid.x < L.nctaid.x → cid.y < L.nctaid.y → cid.z < L.nctaid.z → t < 128 →
      LoopSummary.InIteration r.loop (cutThreadEnv cuts L cid t) M₀ iter →
      HoldsIn (cutIterEnv cuts L cid t r.loop iter) M₀ r.guard →
      let env := cutIterEnv cuts L cid t r.loop iter
      ∃ (blk dr : Nat), blk < sz.Cap / 128 ∧ dr < 128 ∧
        (ViewElem.mk vw r_idxs).indicesAt env M₀ = some [(cid.y : ℤ), ((blk * 128 + dr : ℕ) : ℤ), ((cid.z / sz.G : ℕ) : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)] ∧
        EvalMod64 env M₀ r.addr (paramInt L (if vw = 15 then 8 else 16) .w64 +
          ((if paramInt L 352 .w64 = 0 then
              batchCacheIdx L M₀ cid.y * signedBits .w64 (paramInt L (if vw = 15 then 32 else 40) .w64) +
              ((blk * 128 + dr : ℕ) : ℤ) * signedBits .w64 (paramInt L (if vw = 15 then 56 else 64) .w64)
            else
              pageEntry L M₀ cid.y ((blk : ℤ) * 128 / paramInt L 368 .w32) * signedBits .w64 (paramInt L (if vw = 15 then 32 else 40) .w64) +
              (((blk : ℤ) * 128 % paramInt L 368 .w32) + (dr : ℤ)) * signedBits .w64 (paramInt L (if vw = 15 then 56 else 64) .w64)) +
           ((cid.z / sz.G : ℕ) : ℤ) * signedBits .w64 (paramInt L (if vw = 15 then 80 else 88) .w64) +
           (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2)) :
    summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts r := by
  unfold StructuralSummary.ReadEventLands; rw [hlift]; dsimp only
  intro cid t hgrid
  refine ⟨htc cid t hgrid, fun iter hiter hgd layout hlay => ?_⟩
  rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  obtain ⟨view, hvw_g, f_lay, hfl, hsh, hreal, hev_view⟩ := eval_kv_in_view F vw hvw hlay
  obtain ⟨blk, dr, hblk, hdr, hidx, had⟩ := heval cid t iter hcx hcy hcz ht hiter hgd
  refine ⟨view, hvw_g, f_lay, hfl, _, hidx, _, had, by decide, fun j hj => ?_⟩
  have hrow_lt : blk * 128 + dr < sz.Cap := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
  have hg_lt : cid.z / sz.G < sz.Hk := by
    have hgz := F.hgz; have hG_pos : 0 < sz.G := Nat.pos_of_mul_pos_left (by omega : 0 < sz.Hk * sz.G)
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hgz]; exact hcz)
  have hcol_lt : (t % 8) * 8 + d_off + j < sz.D := by have := F.h_d; omega
  refine ⟨Or.inr ?_, fun e he_e => ?_⟩
  · simp only [bumpLast]; rw [hsh]
    exact ⟨⟨Nat.cast_nonneg _, by rw [← F.hgy]; exact_mod_cast hcy⟩,
      ⟨by positivity, by exact_mod_cast hrow_lt⟩,
      ⟨Nat.cast_nonneg _, by exact_mod_cast hg_lt⟩,
      ⟨by positivity, by exact_mod_cast hcol_lt⟩⟩
  · simp only [bumpLast] at he_e
    have hp := hev_view e _ _ _ _ he_e
    simp only [Int.toNat_natCast] at hp
    refine ⟨_, .float .bf16, .w16, hp, rfl, by rw [hbytes]; rfl, ?_, Or.inr ⟨?_, ⟨.bf16, rfl⟩, hreal e⟩⟩
    · by_cases h352 : paramInt L 352 .w64 = 0
      · simp only [h352, ↓reduceIte]; apply congrArg (fun z => z % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
      · simp only [h352, ↓reduceIte]
        obtain ⟨hpbs_pos, hpbs_dvd, _, _, _, _⟩ := F.h_pbs.2.2 h352
        have ⟨hdiv, hmod⟩ := paged_div_mod_128 (blk := (blk : ℤ)) (dr := (dr : ℤ)) (Nat.cast_nonneg _) hpbs_pos hpbs_dvd (Nat.cast_nonneg _) (by omega)
        have hcast : ((blk * 128 + dr : ℕ) : ℤ) = (blk : ℤ) * 128 + (dr : ℤ) := by push_cast; ring
        rw [hcast, hdiv, hmod]
        apply congrArg (fun z => z % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
    · rw [hbytes]
      have hd0 : (8 : ℤ) ∣ (((t % 8) * 8 + d_off : ℕ) : ℤ) := by
        rcases hd_d with rfl | rfl
        · exact ⟨(t % 8 : ℤ), by push_cast; ring⟩
        · exact ⟨(t % 8 : ℤ) + 8, by push_cast; ring⟩
      rcases hvw with rfl | rfl
      · simp only [↓reduceIte]
        by_cases h352 : paramInt L 352 .w64 = 0
        · simp only [h352, ↓reduceIte]
          have hbt : (8 : ℤ) ∣ batchCacheIdx L M₀ cid.y * signedBits .w64 (paramInt L 32 .w64) := dvd_mul_of_dvd_right F.hs_k.1 _
          simpa [Width.bytes] using qkv_addr_mod16 F.hp_align.2.1 hbt F.hs_k.2.1 F.hs_k.2.2.1 hd0 (r := ((blk * 128 + dr : ℕ) : ℤ)) (h := ((cid.z / sz.G : ℕ) : ℤ)) (j := (j : ℤ))
        · simp only [h352, ↓reduceIte]
          have hbt : (8 : ℤ) ∣ pageEntry L M₀ cid.y (((blk * 128 + dr : ℕ) : ℤ) / paramInt L 368 .w32) * signedBits .w64 (paramInt L 32 .w64) := dvd_mul_of_dvd_right F.hs_k.1 _
          simpa [Width.bytes] using qkv_addr_mod16 F.hp_align.2.1 hbt F.hs_k.2.1 F.hs_k.2.2.1 hd0 (r := ((blk * 128 + dr : ℕ) : ℤ) % paramInt L 368 .w32) (h := ((cid.z / sz.G : ℕ) : ℤ)) (j := (j : ℤ))
      · simp only [show ¬ (16 = 15) by decide, ↓reduceIte]
        by_cases h352 : paramInt L 352 .w64 = 0
        · simp only [h352, ↓reduceIte]
          have hbt : (8 : ℤ) ∣ batchCacheIdx L M₀ cid.y * signedBits .w64 (paramInt L 40 .w64) := dvd_mul_of_dvd_right F.hs_v.1 _
          simpa [Width.bytes] using qkv_addr_mod16 F.hp_align.2.2.1 hbt F.hs_v.2.1 F.hs_v.2.2.1 hd0 (r := ((blk * 128 + dr : ℕ) : ℤ)) (h := ((cid.z / sz.G : ℕ) : ℤ)) (j := (j : ℤ))
        · simp only [h352, ↓reduceIte]
          have hbt : (8 : ℤ) ∣ pageEntry L M₀ cid.y (((blk * 128 + dr : ℕ) : ℤ) / paramInt L 368 .w32) * signedBits .w64 (paramInt L 40 .w64) := dvd_mul_of_dvd_right F.hs_v.1 _
          simpa [Width.bytes] using qkv_addr_mod16 F.hp_align.2.2.1 hbt F.hs_v.2.1 F.hs_v.2.2.1 hd0 (r := ((blk * 128 + dr : ℕ) : ℤ) % paramInt L 368 .w32) (h := ((cid.z / sz.G : ℕ) : ℤ)) (j := (j : ℤ))

private theorem o_write_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : (memSpec (𝕜 := 𝕜)).State sz} {i_in : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {w : WriteEventSummary} {row_off d_off : Nat}
    (hview : w.elem.view = 0) (hloop : w.loop = none) (hbytes : w.bytes = 8) (hspan : w.span = 4)
    (hrow_d : row_off ≤ 48) (hd_d : d_off = 0 ∨ d_off = 4 ∨ d_off = 64 ∨ d_off = 68)
    (heval : ∀ (cid : Dim3) (t : Nat), cid.x < L.nctaid.x → cid.y < L.nctaid.y → cid.z < L.nctaid.z → t < 128 →
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ w.guard →
      let env := cutIterEnv cuts L cid t none 0
      w.elem.indicesAt env M₀ = some [0, (cid.y : ℤ), (cid.z : ℤ), ((64 * cid.x + row_off + t / 8 : ℕ) : ℤ), (((t % 8) * 8 + d_off : ℕ) : ℤ)] ∧
      EvalMod64 env M₀ w.addr (paramInt L 112 .w64 +
        ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         ((64 * cid.x + row_off + t / 8 : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
         (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
         (((t % 8) * 8 + d_off : ℕ) : ℤ)) * 2)) :
    summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro cid t hgrid; rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  rw [hloop]; refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
  subst hiter
  obtain ⟨view, hvw, f_lay, hfl, hsh, hev_view⟩ := eval_o_view F hlay
  obtain ⟨hidx, had⟩ := heval cid t hcx hcy hcz ht hgd
  rw [hview]
  refine ⟨view, hvw, f_lay, hfl, _, hidx, _, had, by rw [hspan]; decide, by rw [hbytes]; rfl, Or.inl (fun k hk => ?_)⟩
  rw [hspan] at hk
  let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
  have hgx := F.hgx; have hp180 := F.h_p180 b.pos
  rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
  have hq_eq := (F.h_batch b).hq_eq
  have hrow_lt : 64 * cid.x + row_off + t / 8 < sz.seqlen_q b := by have := F.h_even_mn.2.2.2.2.2; omega
  have hcol_lt : (t % 8) * 8 + d_off + k < sz.D := by have := F.h_d; rcases hd_d with rfl | rfl | rfl | rfl <;> omega
  refine ⟨?_, fun e he_e => ?_⟩
  · simp only [bumpLast]; rw [hsh]
    exact ⟨⟨by decide, by rw [F.h_nsplit]; decide⟩,
      ⟨Nat.cast_nonneg _, by rw [← F.hgy]; exact_mod_cast hcy⟩,
      ⟨Nat.cast_nonneg _, by have h1 : cid.z < sz.Hk * sz.G := F.hgz ▸ hcz; exact_mod_cast h1⟩,
      ⟨by positivity, by simp only [Int.toNat_natCast]; exact_mod_cast hrow_lt⟩,
      ⟨by positivity, by exact_mod_cast hcol_lt⟩⟩
  · simp only [bumpLast] at he_e
    have hp := hev_view e _ _ _ _ _ he_e
    refine ⟨_, .float .bf16, .w16, hp, rfl, by rw [hspan, hbytes]; rfl, ?_, Or.inr ?_⟩
    · apply congrArg (fun z => z % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring
    · rw [hbytes]
      have hbt : (8 : ℤ) ∣ (cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) := dvd_mul_of_dvd_right F.hs_o.1 _
      have hd0 : (4 : ℤ) ∣ (((t % 8) * 8 + d_off : ℕ) : ℤ) := by
        rcases hd_d with rfl | rfl | rfl | rfl
        · exact ⟨2 * (t % 8 : ℤ), by push_cast; ring⟩
        · exact ⟨2 * (t % 8 : ℤ) + 1, by push_cast; ring⟩
        · exact ⟨2 * (t % 8 : ℤ) + 16, by push_cast; ring⟩
        · exact ⟨2 * (t % 8 : ℤ) + 17, by push_cast; ring⟩
      simpa [Width.bytes] using o_addr_mod8 F.hp_align.2.2.2 hbt F.hs_o.2.1 F.hs_o.2.2 hd0 (r := ((64 * cid.x + row_off + t / 8 : ℕ) : ℤ)) (h := (cid.z : ℤ)) (k := (k : ℤ))

private theorem lse_write_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : (memSpec (𝕜 := 𝕜)).State sz} {i_in : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) {w : WriteEventSummary}
    (hview : w.elem.view = 1) (hloop : w.loop = none) (hbytes : w.bytes = 4) (hspan : w.span = 1)
    (heval : ∀ (cid : Dim3) (t : Nat), cid.x < L.nctaid.x → (hcy : cid.y < L.nctaid.y) → cid.z < L.nctaid.z → t < 128 →
      HoldsIn (cutIterEnv cuts L cid t none 0) M₀ w.guard →
      let env := cutIterEnv cuts L cid t none 0
      ∃ row : Nat, row < sz.seqlen_q ⟨cid.y, by rw [← F.hgy]; exact hcy⟩ ∧
        w.elem.indicesAt env M₀ = some [(cid.y : ℤ), (cid.z : ℤ), (row : ℤ)] ∧
        EvalMod64 env M₀ w.addr (paramInt L 160 .w64 +
          (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * paramInt L 180 .w32 + (row : ℤ)) * 4)) :
    summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s_st i_in cuts w := by
  intro cid t hgrid; rw [summary_ntid] at hgrid; obtain ⟨hcx, hcy, hcz, ht⟩ := hgrid
  rw [hloop]; refine ⟨trivial, fun iter hiter hgd layout hlay => ?_⟩
  subst hiter
  obtain ⟨view, hvw, f_lay, hfl, hsh, hev_view⟩ := eval_lse_out_view F hlay
  obtain ⟨row, hrow_lt, hidx, had⟩ := heval cid t hcx hcy hcz ht hgd
  rw [hview]
  refine ⟨view, hvw, f_lay, hfl, _, hidx, _, had, by rw [hspan]; decide, by rw [hbytes]; rfl, Or.inl (fun k hk => ?_)⟩
  rw [hspan] at hk; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  refine ⟨?_, fun e he_e => ?_⟩
  · simp only [bumpLast, Nat.cast_zero, add_zero]; rw [hsh]
    exact ⟨⟨Nat.cast_nonneg _, by rw [← F.hgy]; exact_mod_cast hcy⟩,
      ⟨Nat.cast_nonneg _, by have h1 : cid.z < sz.Hk * sz.G := F.hgz ▸ hcz; exact_mod_cast h1⟩,
      ⟨Nat.cast_nonneg _, by simp only [Int.toNat_natCast]; exact_mod_cast hrow_lt⟩⟩
  · simp only [bumpLast, Nat.cast_zero, add_zero] at he_e
    have hp := hev_view e _ _ _ he_e
    refine ⟨_, .float .fp32, .w32, hp, rfl, by rw [hspan, hbytes]; rfl, ?_, Or.inl hspan⟩
    apply congrArg (fun z => z % 2 ^ 64); dsimp only [Width.bytes]; push_cast; ring

set_option maxHeartbeats 1600000 in
private theorem eval_kv_last_row {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (ht : t < 128)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (S : SpineFacts L M₀ sz cid t env)
    (hcap_pos : 0 < sz.Cap) {dr_off : Nat} (hdr_lt : dr_off ≤ 112)
    (hrow_term : SymTerm)
    (hform : hrow_term = SymTerm.app3 Fn3.selp t143
      (if dr_off = 0 then
        SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t145 t40
      else
        SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const (dr_off : ℤ)) t145) t40)
      (SymTerm.app3 Fn3.selp t146
        (if dr_off = 0 then
          SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t148
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t149 t40)
        else
          SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t148
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
              (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const (dr_off : ℤ)) t149) t40))
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-(128 - (dr_off : ℤ)))) t150) t40))) :
    let nb : ℕ := sz.Cap / 128
    evalInt env M₀ hrow_term = some (((nb - 1) * 128 + (dr_off + t / 8) : ℕ) : ℤ) := by
  intro nb
  have hnb_pos : 1 ≤ nb := by dsimp only [nb]; have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
  have hcap_le := F.h_cap.2
  have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht112 : evalInt env M₀ t112 = some ((nb : ℤ) * 128) := by
    unfold t112; rw [evalInt_shl32_lit (bas := .b) 7 7 rfl (by decide) S.ht111, show (2 : ℤ) ^ 7 = 128 by decide, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
  have ht113 : evalInt env M₀ t113 = some (((nb - 1 : ℕ) : ℤ) * 128) := by
    unfold t113; rw [evalInt_add32_mod (bas := .s) ht112 (evalInt_const env M₀ 4294967168)]
    apply congrArg some; have h1 : (nb : ℤ) * 128 + 4294967168 = (((nb - 1 : ℕ) : ℤ) * 128) + 1 * 2 ^ 32 := by (have : ((nb - 1 : ℕ) : ℤ) = (nb : ℤ) - 1 := by omega); rw [this]; ring
    rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
  have ht145 : evalInt env M₀ t145 = some (((nb - 1 : ℕ) : ℤ) * 128) :=
    evalInt_cvt_u32_u64 ht113 (by positivity) (by (try dsimp only [nb]); omega)
  rw [hform]
  by_cases h352 : paramInt L 352 .w64 = 0
  · have h146_0 : evalInt env M₀ t146 = some 0 := by simpa [h352] using S.ht146
    by_cases h344 : paramInt L 344 .w64 = 0
    · have h143_1 : evalInt env M₀ t143 = some 1 := by simpa [h352, h344] using S.ht143
      apply evalInt_selp_true h143_1
      split_ifs with hz
      · subst hz; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt ht145) (eval64_of_evalInt ht40)) (by dsimp only [nb]; omega) (Nat.cast_nonneg _) (by dsimp only [nb]; omega)
      · exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ (dr_off : ℤ)) (eval64_of_evalInt ht145))) (eval64_of_evalInt ht40)) (by dsimp only [nb]; omega) (Nat.cast_nonneg _) (by dsimp only [nb]; omega)
    · have h143_0 : evalInt env M₀ t143 = some 0 := by simpa [h344] using S.ht143
      apply evalInt_selp_zero h143_0; apply evalInt_selp_zero h146_0
      exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ (-(128 - (dr_off : ℤ)))) (eval64_of_evalInt S.ht150))) (eval64_of_evalInt ht40)) (by dsimp only [nb]; omega) (Nat.cast_nonneg _) (by dsimp only [nb]; omega)
  · have ⟨hpbs_pos, _, h344_0, _, _, _⟩ := F.h_pbs.2.2 h352
    have h143_0 : evalInt env M₀ t143 = some 0 := by simpa [h352] using S.ht143
    have h146_1 : evalInt env M₀ t146 = some 1 := by simpa [h352, h344_0] using S.ht146
    have ht114 : evalInt env M₀ t114 = some (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t114
      have hd := evalInt_div_s32_var ht113 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
      have hq_le := Int.ediv_le_self (paramInt L 368 .w32) (by positivity : (0 : ℤ) ≤ ((nb - 1 : ℕ) : ℤ) * 128)
      exact evalInt_cvt_s32_64_nonneg (sd := false) hd (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos)) (by (try dsimp only [nb] at *); omega)
    have ht148 := evalMod64_mulLo (bas := .s) (eval64_of_evalInt ht114) (eval64_of_evalInt S.ht147)
    have ht149 : evalInt env M₀ t149 = some (((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32) := by
      unfold t149
      have hr := evalInt_rem_s32_var ht113 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
      exact evalInt_cvt_s32_64_nonneg (sd := false) hr (Int.emod_nonneg _ (by omega)) (lt_trans (Int.emod_lt_of_pos _ hpbs_pos) F.h_pbs.2.1)
    have hdm := Int.emod_add_mul_ediv (((nb - 1 : ℕ) : ℤ) * 128) (paramInt L 368 .w32)
    apply evalInt_selp_zero h143_0; apply evalInt_selp_true h146_1
    split_ifs with hz
    · subst hz
      exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod ht148) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_evalInt ht149) (eval64_of_evalInt ht40)))) (by dsimp only [nb]; push_cast; linarith) (Nat.cast_nonneg _) (by dsimp only [nb]; omega)
    · exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod ht148) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ (dr_off : ℤ)) (eval64_of_evalInt ht149))) (eval64_of_evalInt ht40)))) (by dsimp only [nb]; push_cast; linarith) (Nat.cast_nonneg _) (by dsimp only [nb]; omega)

set_option maxHeartbeats 1600000 in
private theorem eval_k_prev_row {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t : Nat} (ht : t < 128)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (S : SpineFacts L M₀ sz cid t env)
    (hnb_ge2 : 2 ≤ sz.Cap / 128) {dr_off : Nat} (hdr_lt : dr_off ≤ 112)
    {t_dense : SymTerm}
    (hdense : t_dense = SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-(256 - (dr_off : ℤ)))) t150)
    (hrow_term : SymTerm)
    (hform : hrow_term = SymTerm.app3 Fn3.selp t143
      (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-(128 - (dr_off : ℤ)))) t145) t40)
      (SymTerm.app3 Fn3.selp t146
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t197
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
              (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
                (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
                  (SymTerm.const (-(128 - (dr_off : ℤ)))) t199) t149) t200) t40))
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t_dense t40))) :
    let nb : ℕ := sz.Cap / 128
    evalInt env M₀ hrow_term = some (((nb - 2) * 128 + (dr_off + t / 8) : ℕ) : ℤ) := by
  intro nb
  have hcap_le := F.h_cap.2
  have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have ht112 : evalInt env M₀ t112 = some ((nb : ℤ) * 128) := by
    unfold t112; rw [evalInt_shl32_lit (bas := .b) 7 7 rfl (by decide) S.ht111, show (2 : ℤ) ^ 7 = 128 by decide, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
  have ht113 : evalInt env M₀ t113 = some (((nb - 1 : ℕ) : ℤ) * 128) := by
    unfold t113; rw [evalInt_add32_mod (bas := .s) ht112 (evalInt_const env M₀ 4294967168)]
    apply congrArg some; have h1 : (nb : ℤ) * 128 + 4294967168 = (((nb - 1 : ℕ) : ℤ) * 128) + 1 * 2 ^ 32 := by (have : ((nb - 1 : ℕ) : ℤ) = (nb : ℤ) - 1 := by omega); rw [this]; ring
    rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
  have ht145 : evalInt env M₀ t145 = some (((nb - 1 : ℕ) : ℤ) * 128) :=
    evalInt_cvt_u32_u64 ht113 (by positivity) (by (try dsimp only [nb]); omega)
  rw [hform]
  by_cases h352 : paramInt L 352 .w64 = 0
  · have h146_0 : evalInt env M₀ t146 = some 0 := by simpa [h352] using S.ht146
    by_cases h344 : paramInt L 344 .w64 = 0
    · have h143_1 : evalInt env M₀ t143 = some 1 := by simpa [h352, h344] using S.ht143
      apply evalInt_selp_true h143_1
      exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ (-(128 - (dr_off : ℤ)))) (eval64_of_evalInt ht145))) (eval64_of_evalInt ht40)) (by dsimp only [nb]; omega) (Nat.cast_nonneg _) (by dsimp only [nb]; omega)
    · have h143_0 : evalInt env M₀ t143 = some 0 := by simpa [h344] using S.ht143
      apply evalInt_selp_zero h143_0; apply evalInt_selp_zero h146_0; rw [hdense]
      exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ (-(256 - (dr_off : ℤ)))) (eval64_of_evalInt S.ht150))) (eval64_of_evalInt ht40)) (by dsimp only [nb]; omega) (Nat.cast_nonneg _) (by dsimp only [nb]; omega)
  · have ⟨hpbs_pos, _, h344_0, _, _, _⟩ := F.h_pbs.2.2 h352
    have h143_0 : evalInt env M₀ t143 = some 0 := by simpa [h352] using S.ht143
    have h146_1 : evalInt env M₀ t146 = some 1 := by simpa [h352, h344_0] using S.ht146
    have ht114 : evalInt env M₀ t114 = some (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t114
      have hd := evalInt_div_s32_var ht113 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
      have hq_le := Int.ediv_le_self (paramInt L 368 .w32) (by positivity : (0 : ℤ) ≤ ((nb - 1 : ℕ) : ℤ) * 128)
      exact evalInt_cvt_s32_64_nonneg (sd := false) hd (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos)) (by (try dsimp only [nb] at *); omega)
    have hadd_m256 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t112 (.const 4294967040)) = some (((nb - 2 : ℕ) : ℤ) * 128) := by
      rw [evalInt_add32_mod (bas := .s) ht112 (evalInt_const env M₀ 4294967040)]
      apply congrArg some; have h1 : (nb : ℤ) * 128 + 4294967040 = (((nb - 2 : ℕ) : ℤ) * 128) + 1 * 2 ^ 32 := by (have : ((nb - 2 : ℕ) : ℤ) = (nb : ℤ) - 2 := by omega); rw [this]; ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
    have ht189 : evalInt env M₀ t189 = some (((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t189
      have hd := evalInt_div_s32_var hadd_m256 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
      have hq_le := Int.ediv_le_self (paramInt L 368 .w32) (by positivity : (0 : ℤ) ≤ ((nb - 2 : ℕ) : ℤ) * 128)
      exact evalInt_cvt_s32_64_nonneg (sd := false) hd (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos)) (by dsimp only [nb] at hq_le ⊢; omega)
    have ht197 := evalMod64_mulLo (bas := .s) (eval64_of_evalInt ht189) (eval64_of_evalInt S.ht147)
    have ht199 : EvalMod64 env M₀ t199 ((((nb - 2 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 * (-1)) := by
      unfold t199; exact evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_evalInt ht189) (eval64_of_evalInt S.ht198))) (eval64_const env M₀ (-1))
    have ht200 := evalMod64_mulLo (bas := .s) (eval64_of_evalInt ht114) (eval64_of_evalInt S.ht198)
    have ht149 : evalInt env M₀ t149 = some (((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32) := by
      unfold t149
      have hr := evalInt_rem_s32_var ht113 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
      exact evalInt_cvt_s32_64_nonneg (sd := false) hr (Int.emod_nonneg _ (by omega)) (lt_trans (Int.emod_lt_of_pos _ hpbs_pos) F.h_pbs.2.1)
    have hdm := Int.emod_add_mul_ediv (((nb - 1 : ℕ) : ℤ) * 128) (paramInt L 368 .w32)
    apply evalInt_selp_zero h143_0; apply evalInt_selp_true h146_1
    have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-(128 - (dr_off : ℤ)))) (eval64_of_mod ht199)
    have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt ht149)
    have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_mod ht200)
    have ha4 := evalMod64_add (bas := .s) (eval64_of_mod ha3) (eval64_of_evalInt ht40)
    have ha5 := evalMod64_add (bas := .s) (eval64_of_mod ht197) (eval64_of_mod ha4)
    exact evalInt_of_evalMod64_eq ha5 (by dsimp only [nb]; (have : ((nb - 2 : ℕ) : ℤ) = ((nb - 1 : ℕ) : ℤ) - 1 := by omega); push_cast; linarith) (Nat.cast_nonneg _) (by (try dsimp only [nb]); omega)

set_option maxHeartbeats 1600000 in
private theorem eval_v_loop_row {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : PreFacts L M₀ sz) {cid : Dim3} {t iter : Nat} (ht : t < 128)
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env)
    (hiter_v : env (.iter 0) = some (.int iter)) (S : SpineFacts L M₀ sz cid t env)
    (hnb_ge2 : 2 ≤ sz.Cap / 128) (hiter_le : iter ≤ sz.Cap / 128 - 2)
    {dr_off : Nat} (hdr_lt : dr_off ≤ 112)
    {t_dense : SymTerm}
    (hdense : t_dense = SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-(256 - (dr_off : ℤ)))) t150)
    (hrow_term : SymTerm)
    (hform : hrow_term = SymTerm.app3 Fn3.selp t143
      (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-(128 - (dr_off : ℤ)))) t239) t145) t40)
      (SymTerm.app3 Fn3.selp t146
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t241
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
              (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
                (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
                  (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
                    (SymTerm.const (-(128 - (dr_off : ℤ)))) t149) t239) t200) t242) t40))
        (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w64 }) t_dense t239) t40))) :
    let nb : ℕ := sz.Cap / 128
    evalInt env M₀ hrow_term = some (((nb - 2 - iter) * 128 + (dr_off + t / 8) : ℕ) : ℤ) := by
  intro nb
  have hcap_le := F.h_cap.2
  have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, hiter_v]
  have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
    unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
  have ht112 : evalInt env M₀ t112 = some ((nb : ℤ) * 128) := by
    unfold t112; rw [evalInt_shl32_lit (bas := .b) 7 7 rfl (by decide) S.ht111, show (2 : ℤ) ^ 7 = 128 by decide, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
  have ht113 : evalInt env M₀ t113 = some (((nb - 1 : ℕ) : ℤ) * 128) := by
    unfold t113; rw [evalInt_add32_mod (bas := .s) ht112 (evalInt_const env M₀ 4294967168)]
    apply congrArg some; have h1 : (nb : ℤ) * 128 + 4294967168 = (((nb - 1 : ℕ) : ℤ) * 128) + 1 * 2 ^ 32 := by (have : ((nb - 1 : ℕ) : ℤ) = (nb : ℤ) - 1 := by omega); rw [this]; ring
    rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
  have ht145 : evalInt env M₀ t145 = some (((nb - 1 : ℕ) : ℤ) * 128) :=
    evalInt_cvt_u32_u64 ht113 (by positivity) (by (try dsimp only [nb]); omega)
  rw [hform]
  by_cases h352 : paramInt L 352 .w64 = 0
  · have h146_0 : evalInt env M₀ t146 = some 0 := by simpa [h352] using S.ht146
    by_cases h344 : paramInt L 344 .w64 = 0
    · have h143_1 : evalInt env M₀ t143 = some 1 := by simpa [h352, h344] using S.ht143
      apply evalInt_selp_true h143_1
      have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-(128 - (dr_off : ℤ)))) (eval64_of_mod ht239)
      have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt ht145)
      have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
      exact evalInt_of_evalMod64_eq ha3 (by dsimp only [nb]; omega) (Nat.cast_nonneg _) (by dsimp only [nb]; omega)
    · have h143_0 : evalInt env M₀ t143 = some 0 := by simpa [h344] using S.ht143
      apply evalInt_selp_zero h143_0; apply evalInt_selp_zero h146_0; rw [hdense]
      have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-(256 - (dr_off : ℤ)))) (eval64_of_evalInt S.ht150)
      have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_mod ht239)
      have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
      exact evalInt_of_evalMod64_eq ha3 (by dsimp only [nb]; omega) (Nat.cast_nonneg _) (by dsimp only [nb]; omega)
  · have ⟨hpbs_pos, _, h344_0, _, _, _⟩ := F.h_pbs.2.2 h352
    have h143_0 : evalInt env M₀ t143 = some 0 := by simpa [h352] using S.ht143
    have h146_1 : evalInt env M₀ t146 = some 1 := by simpa [h352, h344_0] using S.ht146
    have ht114 : evalInt env M₀ t114 = some (((nb - 1 : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t114
      have hd := evalInt_div_s32_var ht113 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
      have hq_le := Int.ediv_le_self (paramInt L 368 .w32) (by positivity : (0 : ℤ) ≤ ((nb - 1 : ℕ) : ℤ) * 128)
      exact evalInt_cvt_s32_64_nonneg (sd := false) hd (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos)) (by (try dsimp only [nb] at *); omega)
    have ht221 : evalInt env M₀ t221 = some ((-(iter : ℤ) * 128) % 2 ^ 32) := by
      unfold t221; rw [evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ (-128))]; apply congrArg some; ring_nf
    have ht233 : evalInt env M₀ t233 = some (((nb - 1 - iter : ℕ) : ℤ) * 128) := by
      unfold t233
      rw [evalInt_add32_mod (bas := .s) ht113 ht221, Int.add_emod_emod,
          show ((nb - 1 : ℕ) : ℤ) * 128 + -(iter : ℤ) * 128 = ((nb - 1 - iter : ℕ) : ℤ) * 128 by omega,
          Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
    have ht233_m128 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t233 (.const 4294967168)) = some (((nb - 2 - iter : ℕ) : ℤ) * 128) := by
      rw [evalInt_add32_mod (bas := .s) ht233 (evalInt_const env M₀ 4294967168)]
      apply congrArg some; have h1 : ((nb - 1 - iter : ℕ) : ℤ) * 128 + 4294967168 = (((nb - 2 - iter : ℕ) : ℤ) * 128) + 1 * 2 ^ 32 := by (have : ((nb - 2 - iter : ℕ) : ℤ) = ((nb - 1 - iter : ℕ) : ℤ) - 1 := by omega); rw [this]; ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by (try dsimp only [nb]); omega)]
    have ht240 : evalInt env M₀ t240 = some (((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) := by
      unfold t240
      have hd := evalInt_div_s32_var ht233_m128 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
      have hq_le := Int.ediv_le_self (paramInt L 368 .w32) (by positivity : (0 : ℤ) ≤ ((nb - 2 - iter : ℕ) : ℤ) * 128)
      exact evalInt_cvt_s32_64_nonneg (sd := false) hd (Int.ediv_nonneg (by positivity) (le_of_lt hpbs_pos)) (by dsimp only [nb] at hq_le ⊢; omega)
    have ht241 := evalMod64_mulLo (bas := .s) (eval64_of_evalInt ht240) (eval64_of_evalInt S.ht147)
    have ht242 : EvalMod64 env M₀ t242 ((((nb - 2 - iter : ℕ) : ℤ) * 128 / paramInt L 368 .w32) * paramInt L 368 .w32 * (-1)) := by
      unfold t242; exact evalMod64_mulLo (bas := .s) (eval64_of_mod (evalMod64_mulLo (bas := .s) (eval64_of_evalInt ht240) (eval64_of_evalInt S.ht198))) (eval64_const env M₀ (-1))
    have ht200 := evalMod64_mulLo (bas := .s) (eval64_of_evalInt ht114) (eval64_of_evalInt S.ht198)
    have ht149 : evalInt env M₀ t149 = some (((nb - 1 : ℕ) : ℤ) * 128 % paramInt L 368 .w32) := by
      unfold t149
      have hr := evalInt_rem_s32_var ht113 (evalInt_env_param he M₀ F.hload_368) (by positivity) (by (try dsimp only [nb]); omega) hpbs_pos F.h_pbs.2.1
      exact evalInt_cvt_s32_64_nonneg (sd := false) hr (Int.emod_nonneg _ (by omega)) (lt_trans (Int.emod_lt_of_pos _ hpbs_pos) F.h_pbs.2.1)
    have hdm := Int.emod_add_mul_ediv (((nb - 1 : ℕ) : ℤ) * 128) (paramInt L 368 .w32)
    apply evalInt_selp_zero h143_0; apply evalInt_selp_true h146_1
    have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-(128 - (dr_off : ℤ)))) (eval64_of_evalInt ht149)
    have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_mod ht239)
    have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_mod ht200)
    have ha4 := evalMod64_add (bas := .s) (eval64_of_mod ha3) (eval64_of_mod ht242)
    have ha5 := evalMod64_add (bas := .s) (eval64_of_mod ha4) (eval64_of_evalInt ht40)
    have ha6 := evalMod64_add (bas := .s) (eval64_of_mod ht241) (eval64_of_mod ha5)
    exact evalInt_of_evalMod64_eq ha6 (by dsimp only [nb]; (have : ((nb - 2 - iter : ℕ) : ℤ) = ((nb - 1 : ℕ) : ℤ) - 1 - (iter : ℤ) := by omega); push_cast; linarith) (Nat.cast_nonneg _) (by (try dsimp only [nb]); omega)

/-! ## 8. Unconditional `o_writes_land`, `one_writer`, & Conditional `writes_land_under_safe` / `read_events_land_under_safe` -/

set_option maxHeartbeats 16000000 in
theorem read_events_land_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeSplitKv L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ summary.reads, summary.ReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts r := by
  intro L M₀ sz s i cuts hSafe hL hM _ hpre _ r hr
  have F := launch_pre_facts hL hM hpre
  rw [summary_eq] at hr
  simp only [summaryRec, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial -- R[0] (.memory)
  · trivial -- R[1] (.memory)
  · trivial -- R[2] (.memory)
  · trivial -- R[3] (.memory)
  · -- R[4] Q (row_off=0, d_off=0)
    apply q_read_lands F rfl rfl rfl (row_off := 0) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t120 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t120; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht119) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    obtain ⟨ht115, ht116, ht121⟩ := eval_q_bases F ht he S
    refine ⟨indicesAt_4_eq he.hcy hrow he.hcz hdl, ?_⟩
    unfold t118 t117; exact ((evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod ht116))) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod ht116))))))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- R[5] Q (row_off=0, d_off=64)
    apply q_read_lands F rfl rfl rfl (row_off := 0) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t120 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t120; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht119) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    obtain ⟨ht115, ht116, ht121⟩ := eval_q_bases F ht he S
    refine ⟨indicesAt_4_eq he.hcy hrow he.hcz hdl, ?_⟩
    unfold t118 t117; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod ht116))) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod ht116))))))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- R[6] Q (row_off=16, d_off=0)
    apply q_read_lands F rfl rfl rfl (row_off := 16) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t125 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t125; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht119))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    obtain ⟨ht115, ht116, ht121⟩ := eval_q_bases F ht he S
    refine ⟨indicesAt_4_eq he.hcy hrow he.hcz hdl, ?_⟩
    unfold t124 t123 t122; exact ((evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))))) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))))))))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- R[7] Q (row_off=16, d_off=64)
    apply q_read_lands F rfl rfl rfl (row_off := 16) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t125 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t125; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht119))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    obtain ⟨ht115, ht116, ht121⟩ := eval_q_bases F ht he S
    refine ⟨indicesAt_4_eq he.hcy hrow he.hcz hdl, ?_⟩
    unfold t124 t123 t122; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))))) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))))))))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- R[8] Q (row_off=32, d_off=0)
    apply q_read_lands F rfl rfl rfl (row_off := 32) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t129 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t129; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht119))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    obtain ⟨ht115, ht116, ht121⟩ := eval_q_bases F ht he S
    refine ⟨indicesAt_4_eq he.hcy hrow he.hcz hdl, ?_⟩
    unfold t128 t127 t126 t122; exact ((evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))) (eval64_of_mod ht121))))) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))) (eval64_of_mod ht121))))))))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- R[9] Q (row_off=32, d_off=64)
    apply q_read_lands F rfl rfl rfl (row_off := 32) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t129 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t129; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht119))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    obtain ⟨ht115, ht116, ht121⟩ := eval_q_bases F ht he S
    refine ⟨indicesAt_4_eq he.hcy hrow he.hcz hdl, ?_⟩
    unfold t128 t127 t126 t122; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))) (eval64_of_mod ht121))))) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))) (eval64_of_mod ht121))))))))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- R[10] Q (row_off=48, d_off=0)
    apply q_read_lands F rfl rfl rfl (row_off := 48) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t132 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t132; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht119))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    obtain ⟨ht115, ht116, ht121⟩ := eval_q_bases F ht he S
    refine ⟨indicesAt_4_eq he.hcy hrow he.hcz hdl, ?_⟩
    unfold t131 t130 t126 t122; exact ((evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))) (eval64_of_mod ht121))) (eval64_of_mod ht121))))) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))) (eval64_of_mod ht121))) (eval64_of_mod ht121))))))))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- R[11] Q (row_off=48, d_off=64)
    apply q_read_lands F rfl rfl rfl (row_off := 48) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t132 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t132; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht119))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    obtain ⟨ht115, ht116, ht121⟩ := eval_q_bases F ht he S
    refine ⟨indicesAt_4_eq he.hcy hrow he.hcz hdl, ?_⟩
    unfold t131 t130 t126 t122; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_0) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))) (eval64_of_mod ht121))) (eval64_of_mod ht121))))) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht115) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht116) (eval64_of_mod ht121))) (eval64_of_mod ht121))) (eval64_of_mod ht121))))))))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- R[12] K last (row_off=0, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 0) (by decide) t151 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 0 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact (hkv_b).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[13] K last (row_off=0, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 0) (by decide) t151 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 0 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact ((evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[14] K last (row_off=16, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 16) (by decide) t155 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 16 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[15] K last (row_off=16, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 16) (by decide) t155 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 16 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[16] K last (row_off=32, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 32) (by decide) t157 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 32 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t156 t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[17] K last (row_off=32, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 32) (by decide) t157 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 32 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t156 t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[18] K last (row_off=48, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 48) (by decide) t159 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 48 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t158 t156 t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[19] K last (row_off=48, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 48) (by decide) t159 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 48 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t158 t156 t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[20] K last (row_off=64, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 64) (by decide) t161 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 64 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t160 t158 t156 t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[21] K last (row_off=64, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 64) (by decide) t161 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 64 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t160 t158 t156 t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[22] K last (row_off=80, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 80) (by decide) t163 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 80 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t162 t160 t158 t156 t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[23] K last (row_off=80, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 80) (by decide) t163 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 80 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t162 t160 t158 t156 t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[24] K last (row_off=96, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 96) (by decide) t165 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 96 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t164 t162 t160 t158 t156 t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[25] K last (row_off=96, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 96) (by decide) t165 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 1, 96 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t164 t162 t160 t158 t156 t154; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[26] K last (row_off=112, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 112) (by decide) t169 rfl
      have hs16 : EvalMod64 env M₀ t166 (signedBits .w64 (paramInt L 56 .w64) * 16) := by
        unfold t166; exact evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hs_h1 := evalMod64_add (bas := .s) (eval64_of_mod hs16) (eval64_of_mod hk_off)
      have hs_h2 := evalMod64_add (bas := .s) (eval64_of_mod hs_h1) (eval64_of_mod hs16)
      have hs_h3 := evalMod64_add (bas := .s) (eval64_of_mod hs_h2) (eval64_of_mod hs16)
      have hs_h4 := evalMod64_add (bas := .s) (eval64_of_mod hs_h3) (eval64_of_mod hs16)
      have hs_h5 := evalMod64_add (bas := .s) (eval64_of_mod hs_h4) (eval64_of_mod hs16)
      have hs_h6 := evalMod64_add (bas := .s) (eval64_of_mod hs_h5) (eval64_of_mod hs16)
      have hsum7 := evalMod64_add (bas := .s) (eval64_of_mod hs_h6) (eval64_of_mod hs16)
      change EvalMod64 env M₀ t167 _ at hsum7
      have ha112 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hsum7) (eval64_of_mod hsum7)))
      change EvalMod64 env M₀ t168 _ at ha112
      refine ⟨sz.Cap / 128 - 1, 112 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact ha112.trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[27] K last (row_off=112, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 112) (by decide) t169 rfl
      have hs16 : EvalMod64 env M₀ t166 (signedBits .w64 (paramInt L 56 .w64) * 16) := by
        unfold t166; exact evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hs_h1 := evalMod64_add (bas := .s) (eval64_of_mod hs16) (eval64_of_mod hk_off)
      have hs_h2 := evalMod64_add (bas := .s) (eval64_of_mod hs_h1) (eval64_of_mod hs16)
      have hs_h3 := evalMod64_add (bas := .s) (eval64_of_mod hs_h2) (eval64_of_mod hs16)
      have hs_h4 := evalMod64_add (bas := .s) (eval64_of_mod hs_h3) (eval64_of_mod hs16)
      have hs_h5 := evalMod64_add (bas := .s) (eval64_of_mod hs_h4) (eval64_of_mod hs16)
      have hs_h6 := evalMod64_add (bas := .s) (eval64_of_mod hs_h5) (eval64_of_mod hs16)
      have hsum7 := evalMod64_add (bas := .s) (eval64_of_mod hs_h6) (eval64_of_mod hs16)
      change EvalMod64 env M₀ t167 _ at hsum7
      have ha112 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hsum7) (eval64_of_mod hsum7)))
      change EvalMod64 env M₀ t168 _ at ha112
      refine ⟨sz.Cap / 128 - 1, 112 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact (evalMod64_add (bas := .s) (eval64_of_mod ha112) (eval64_const env M₀ 128)).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[28] V last (row_off=0, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 0) (by decide) t151 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 0 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact (hkv_b).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[29] V last (row_off=0, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 0) (by decide) t151 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 0 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact ((evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[30] V last (row_off=16, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 16) (by decide) t155 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 16 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[31] V last (row_off=16, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 16) (by decide) t155 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 16 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[32] V last (row_off=32, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 32) (by decide) t157 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 32 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t175 t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[33] V last (row_off=32, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 32) (by decide) t157 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 32 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t175 t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[34] V last (row_off=48, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 48) (by decide) t159 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 48 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t176 t175 t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[35] V last (row_off=48, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 48) (by decide) t159 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 48 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t176 t175 t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[36] V last (row_off=64, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 64) (by decide) t161 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 64 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t177 t176 t175 t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[37] V last (row_off=64, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 64) (by decide) t161 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 64 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t177 t176 t175 t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[38] V last (row_off=80, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 80) (by decide) t163 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 80 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t178 t177 t176 t175 t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[39] V last (row_off=80, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 80) (by decide) t163 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 80 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t178 t177 t176 t175 t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[40] V last (row_off=96, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 96) (by decide) t165 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 96 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t179 t178 t177 t176 t175 t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[41] V last (row_off=96, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 96) (by decide) t165 rfl
      have hkv_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_off) (eval64_of_mod hv_off)))
      change EvalMod64 env M₀ t172 _ at hkv_b
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 1, 96 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t179 t178 t177 t176 t175 t174; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hkv_b) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[42] V last (row_off=112, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 112) (by decide) t169 rfl
      have hs16 : EvalMod64 env M₀ t180 (signedBits .w64 (paramInt L 64 .w64) * 16) := by
        unfold t180; exact evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      have hs_h1 := evalMod64_add (bas := .s) (eval64_of_mod hs16) (eval64_of_mod hv_off)
      have hs_h2 := evalMod64_add (bas := .s) (eval64_of_mod hs_h1) (eval64_of_mod hs16)
      have hs_h3 := evalMod64_add (bas := .s) (eval64_of_mod hs_h2) (eval64_of_mod hs16)
      have hs_h4 := evalMod64_add (bas := .s) (eval64_of_mod hs_h3) (eval64_of_mod hs16)
      have hs_h5 := evalMod64_add (bas := .s) (eval64_of_mod hs_h4) (eval64_of_mod hs16)
      have hs_h6 := evalMod64_add (bas := .s) (eval64_of_mod hs_h5) (eval64_of_mod hs16)
      have hsum7 := evalMod64_add (bas := .s) (eval64_of_mod hs_h6) (eval64_of_mod hs16)
      change EvalMod64 env M₀ t181 _ at hsum7
      have ha112 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hsum7) (eval64_of_mod hsum7)))
      change EvalMod64 env M₀ t182 _ at ha112
      refine ⟨sz.Cap / 128 - 1, 112 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact ha112.trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[43] V last (row_off=112, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      have hcap_pos : 0 < sz.Cap := holdsIn_of_evalInt_ite S.ht12 hgd
      have hnb_pos : 1 ≤ sz.Cap / 128 := by have := F.h_even_mn.2.2.2.2.1; have := F.h_cap.1; omega
      obtain ⟨hk_off, hv_off, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_kv_last_row F ht he S hcap_pos (dr_off := 112) (by decide) t169 rfl
      have hs16 : EvalMod64 env M₀ t180 (signedBits .w64 (paramInt L 64 .w64) * 16) := by
        unfold t180; exact evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      have hs_h1 := evalMod64_add (bas := .s) (eval64_of_mod hs16) (eval64_of_mod hv_off)
      have hs_h2 := evalMod64_add (bas := .s) (eval64_of_mod hs_h1) (eval64_of_mod hs16)
      have hs_h3 := evalMod64_add (bas := .s) (eval64_of_mod hs_h2) (eval64_of_mod hs16)
      have hs_h4 := evalMod64_add (bas := .s) (eval64_of_mod hs_h3) (eval64_of_mod hs16)
      have hs_h5 := evalMod64_add (bas := .s) (eval64_of_mod hs_h4) (eval64_of_mod hs16)
      have hs_h6 := evalMod64_add (bas := .s) (eval64_of_mod hs_h5) (eval64_of_mod hs16)
      have hsum7 := evalMod64_add (bas := .s) (eval64_of_mod hs_h6) (eval64_of_mod hs16)
      change EvalMod64 env M₀ t181 _ at hsum7
      have ha112 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_16) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hsum7) (eval64_of_mod hsum7)))
      change EvalMod64 env M₀ t182 _ at ha112
      refine ⟨sz.Cap / 128 - 1, 112 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact (evalMod64_add (bas := .s) (eval64_of_mod ha112) (eval64_const env M₀ 128)).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · trivial -- R[44] (.memory)
  · trivial -- R[45] (.memory)
  · -- R[46] K prev (row_off=0, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 0) (by decide) (t_dense := t201) rfl t202 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := hk_b0
      change EvalMod64 env M₀ t142 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 0 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t196; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[47] K prev (row_off=0, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 0) (by decide) (t_dense := t201) rfl t202 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := hk_b0
      change EvalMod64 env M₀ t142 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 0 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t196; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195))) (eval64_const env M₀ 128)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[48] K prev (row_off=16, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 16) (by decide) (t_dense := t204) rfl t205 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t154 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 16 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t203; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[49] K prev (row_off=16, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 16) (by decide) (t_dense := t204) rfl t205 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t154 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 16 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t203; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195))) (eval64_const env M₀ 128)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[50] K prev (row_off=32, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 32) (by decide) (t_dense := t207) rfl t208 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t156 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 32 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t206; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[51] K prev (row_off=32, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 32) (by decide) (t_dense := t207) rfl t208 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t156 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 32 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t206; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195))) (eval64_const env M₀ 128)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[52] K prev (row_off=48, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 48) (by decide) (t_dense := t210) rfl t211 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t158 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 48 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t209; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[53] K prev (row_off=48, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 48) (by decide) (t_dense := t210) rfl t211 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t158 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 48 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t209; exact (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195))) (eval64_const env M₀ 128)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[54] K prev (row_off=64, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 64) (by decide) (t_dense := t212) rfl t213 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t160 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 64 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[55] K prev (row_off=64, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 64) (by decide) (t_dense := t212) rfl t213 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t160 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 64 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t214; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht195) (eval64_const env M₀ 128)))).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[56] K prev (row_off=80, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 80) (by decide) (t_dense := t215) rfl t216 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t162 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 80 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[57] K prev (row_off=80, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 80) (by decide) (t_dense := t215) rfl t216 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t162 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 80 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t214; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht195) (eval64_const env M₀ 128)))).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[58] K prev (row_off=96, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 96) (by decide) (t_dense := t217) rfl t218 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t164 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 96 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[59] K prev (row_off=96, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 96) (by decide) (t_dense := t217) rfl t218 rfl
      have hk_b0 := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))
      change EvalMod64 env M₀ t142 _ at hk_b0
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hrow_b := (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_b0) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))
      change EvalMod64 env M₀ t164 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 96 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t214; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht195) (eval64_const env M₀ 128)))).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[60] K prev (row_off=112, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 112) (by decide) (t_dense := t219) rfl t220 rfl
      have hs16 : EvalMod64 env M₀ t166 (signedBits .w64 (paramInt L 56 .w64) * 16) := by
        unfold t166; exact evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hs_h1 := evalMod64_add (bas := .s) (eval64_of_mod hs16) (eval64_of_mod hk_off)
      have hs_h2 := evalMod64_add (bas := .s) (eval64_of_mod hs_h1) (eval64_of_mod hs16)
      have hs_h3 := evalMod64_add (bas := .s) (eval64_of_mod hs_h2) (eval64_of_mod hs16)
      have hs_h4 := evalMod64_add (bas := .s) (eval64_of_mod hs_h3) (eval64_of_mod hs16)
      have hs_h5 := evalMod64_add (bas := .s) (eval64_of_mod hs_h4) (eval64_of_mod hs16)
      have hs_h6 := evalMod64_add (bas := .s) (eval64_of_mod hs_h5) (eval64_of_mod hs16)
      have hsum7 := evalMod64_add (bas := .s) (eval64_of_mod hs_h6) (eval64_of_mod hs16)
      change EvalMod64 env M₀ t167 _ at hsum7
      have hrow_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hsum7) (eval64_of_mod hsum7)))
      change EvalMod64 env M₀ t168 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 112 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod ht195)).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · -- R[61] K prev (row_off=112, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · exact fun _ _ _ => trivial
    · intro cid t iter hcx hcy hcz ht hiter hgd; subst hiter
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t none 0
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
      have S := eval_spine F b rfl he hcx hcy hcz
      obtain ⟨hnb_ge2, -⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hgd
      have hcap_pos : 0 < sz.Cap := by omega
      obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases F b rfl ht he S hcap_pos
      obtain ⟨ht194, -, -⟩ := eval_k_prev_step F hSafe b rfl ht he S hnb_ge2
      have ht195 := evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)
      change EvalMod64 env M₀ t195 _ at ht195
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hrow := eval_k_prev_row F ht he S hnb_ge2 (dr_off := 112) (by decide) (t_dense := t219) rfl t220 rfl
      have hs16 : EvalMod64 env M₀ t166 (signedBits .w64 (paramInt L 56 .w64) * 16) := by
        unfold t166; exact evalMod64_shl (bas := .b) 4 4 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      have hs_h1 := evalMod64_add (bas := .s) (eval64_of_mod hs16) (eval64_of_mod hk_off)
      have hs_h2 := evalMod64_add (bas := .s) (eval64_of_mod hs_h1) (eval64_of_mod hs16)
      have hs_h3 := evalMod64_add (bas := .s) (eval64_of_mod hs_h2) (eval64_of_mod hs16)
      have hs_h4 := evalMod64_add (bas := .s) (eval64_of_mod hs_h3) (eval64_of_mod hs16)
      have hs_h5 := evalMod64_add (bas := .s) (eval64_of_mod hs_h4) (eval64_of_mod hs16)
      have hs_h6 := evalMod64_add (bas := .s) (eval64_of_mod hs_h5) (eval64_of_mod hs16)
      have hsum7 := evalMod64_add (bas := .s) (eval64_of_mod hs_h6) (eval64_of_mod hs16)
      change EvalMod64 env M₀ t167 _ at hsum7
      have hrow_b := evalMod64_add (bas := .s) (eval64_param he M₀ F.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hsum7) (eval64_of_mod hsum7)))
      change EvalMod64 env M₀ t168 _ at hrow_b
      have hnb_sub : ((sz.Cap / 128 - 2 : ℕ) : ℤ) = ((sz.Cap / 128 - 1 : ℕ) : ℤ) - 1 := by omega
      refine ⟨sz.Cap / 128 - 2, 112 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t214; exact (evalMod64_add (bas := .s) (eval64_of_mod hrow_b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ht195) (eval64_const env M₀ 128)))).trans (by by_cases h352 : paramInt L 352 .w64 = 0; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; rw [hnb_sub]; ring }; { simp only [h352, ↓reduceIte]; apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring })
  · trivial -- R[62] (.memory)
  · trivial -- R[63] (.memory)
  · -- R[64] V loop (row_off=0, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 0) (by decide) (t_dense := t201) rfl t243 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 0 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact (hv_lp).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[65] V loop (row_off=0, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 0) (by decide) (t_dense := t201) rfl t243 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 0 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact ((evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[66] V loop (row_off=16, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 16) (by decide) (t_dense := t204) rfl t245 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 16 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[67] V loop (row_off=16, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 16) (by decide) (t_dense := t204) rfl t245 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 16 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[68] V loop (row_off=32, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 32) (by decide) (t_dense := t207) rfl t247 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 32 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[69] V loop (row_off=32, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 32) (by decide) (t_dense := t207) rfl t247 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 32 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[70] V loop (row_off=48, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 48) (by decide) (t_dense := t210) rfl t249 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 48 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t248 t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[71] V loop (row_off=48, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 48) (by decide) (t_dense := t210) rfl t249 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 48 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t248 t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[72] V loop (row_off=64, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 64) (by decide) (t_dense := t212) rfl t251 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 64 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t250 t248 t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[73] V loop (row_off=64, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 64) (by decide) (t_dense := t212) rfl t251 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 64 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t250 t248 t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[74] V loop (row_off=80, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 80) (by decide) (t_dense := t215) rfl t253 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 80 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t252 t250 t248 t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[75] V loop (row_off=80, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 80) (by decide) (t_dense := t215) rfl t253 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 80 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t252 t250 t248 t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[76] V loop (row_off=96, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 96) (by decide) (t_dense := t217) rfl t255 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 96 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t254 t252 t250 t248 t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[77] V loop (row_off=96, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 96) (by decide) (t_dense := t217) rfl t255 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 96 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t254 t252 t250 t248 t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[78] V loop (row_off=112, d_off=0)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 112) (by decide) (t_dense := t219) rfl t257 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 112 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t256 t254 t252 t250 t248 t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[79] V loop (row_off=112, d_off=64)
    apply kv_read_lands_core F (vw := 16) (Or.inr rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hgd
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hv_lp := eval_v_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_le
      have hrow := eval_v_loop_row F ht he rfl S hnb_ge2 hiter_le (dr_off := 112) (by decide) (t_dense := t219) rfl t257 rfl
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t173 (signedBits .w64 (paramInt L 64 .w64) * 32) := by
        unfold t173; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_64)
      refine ⟨sz.Cap / 128 - 2 - iter, 112 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t256 t254 t252 t250 t248 t246 t244; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hv_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · trivial -- R[80] (.memory)
  · trivial -- R[81] (.memory)
  · -- R[82] K loop (row_off=0, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t270 = some (((sz.Cap / 128 - 3 - iter) * 128 + (0 + t / 8) : ℕ) : ℤ) := by
        unfold t270
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-384)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 0 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact (hk_lp).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[83] K loop (row_off=0, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t270 = some (((sz.Cap / 128 - 3 - iter) * 128 + (0 + t / 8) : ℕ) : ℤ) := by
        unfold t270
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-384)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 0 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; exact ((evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[84] K loop (row_off=16, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t272 = some (((sz.Cap / 128 - 3 - iter) * 128 + (16 + t / 8) : ℕ) : ℤ) := by
        unfold t272
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-368)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 16 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[85] K loop (row_off=16, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t272 = some (((sz.Cap / 128 - 3 - iter) * 128 + (16 + t / 8) : ℕ) : ℤ) := by
        unfold t272
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-368)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 16 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[86] K loop (row_off=32, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t274 = some (((sz.Cap / 128 - 3 - iter) * 128 + (32 + t / 8) : ℕ) : ℤ) := by
        unfold t274
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-352)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 32 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[87] K loop (row_off=32, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t274 = some (((sz.Cap / 128 - 3 - iter) * 128 + (32 + t / 8) : ℕ) : ℤ) := by
        unfold t274
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-352)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 32 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[88] K loop (row_off=48, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t276 = some (((sz.Cap / 128 - 3 - iter) * 128 + (48 + t / 8) : ℕ) : ℤ) := by
        unfold t276
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-336)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 48 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t275 t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[89] K loop (row_off=48, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t276 = some (((sz.Cap / 128 - 3 - iter) * 128 + (48 + t / 8) : ℕ) : ℤ) := by
        unfold t276
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-336)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 48 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t275 t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[90] K loop (row_off=64, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t278 = some (((sz.Cap / 128 - 3 - iter) * 128 + (64 + t / 8) : ℕ) : ℤ) := by
        unfold t278
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-320)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 64 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t277 t275 t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[91] K loop (row_off=64, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t278 = some (((sz.Cap / 128 - 3 - iter) * 128 + (64 + t / 8) : ℕ) : ℤ) := by
        unfold t278
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-320)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 64 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t277 t275 t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[92] K loop (row_off=80, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t280 = some (((sz.Cap / 128 - 3 - iter) * 128 + (80 + t / 8) : ℕ) : ℤ) := by
        unfold t280
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-304)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 80 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t279 t277 t275 t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[93] K loop (row_off=80, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t280 = some (((sz.Cap / 128 - 3 - iter) * 128 + (80 + t / 8) : ℕ) : ℤ) := by
        unfold t280
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-304)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 80 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t279 t277 t275 t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[94] K loop (row_off=96, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t282 = some (((sz.Cap / 128 - 3 - iter) * 128 + (96 + t / 8) : ℕ) : ℤ) := by
        unfold t282
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-288)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 96 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t281 t279 t277 t275 t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[95] K loop (row_off=96, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t282 = some (((sz.Cap / 128 - 3 - iter) * 128 + (96 + t / 8) : ℕ) : ℤ) := by
        unfold t282
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-288)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 96 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t281 t279 t277 t275 t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[96] K loop (row_off=112, d_off=0)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 0) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t284 = some (((sz.Cap / 128 - 3 - iter) * 128 + (112 + t / 8) : ℕ) : ℤ) := by
        unfold t284
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-272)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 112 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t283 t281 t279 t277 t275 t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))
  · -- R[97] K loop (row_off=112, d_off=64)
    apply kv_read_lands_core F (vw := 15) (Or.inl rfl) rfl rfl (d_off := 64) (by decide)
    · intro cid t hgrid
      let b : Fin sz.B := ⟨cid.y, by rw [summary_ntid] at hgrid; rw [← F.hgy]; exact hgrid.2.1⟩
      exact (eval_kv_loop F (cuts := cuts) hgrid b rfl).1
    · intro cid t iter hcx hcy hcz ht hiter hgd
      let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
      let env := cutIterEnv cuts L cid t (some kvReadLoop) iter
      have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t (some kvReadLoop) iter
      have S := eval_spine F b rfl he hcx hcy hcz
      have hent_it : HoldsIn env M₀ t183 := holdsIn_and_left hgd
      have hent_th : HoldsIn (cutThreadEnv cuts L cid t) M₀ t183 := (holdsIn_iter_eq (l := kvReadLoop) rfl (by decide)).mp hent_it
      obtain ⟨hnb_ge2, htrips⟩ := (eval_kv_loop F (cuts := cuts) ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩ b rfl).2 hent_th
      obtain ⟨n_tr, htr_ev, hiter_lt_n⟩ := hiter
      rw [htrips, Option.some.injEq] at htr_ev; subst htr_ev
      have hiter_le : iter ≤ sz.Cap / 128 - 2 := by omega
      have hit_ev : evalInt env M₀ (.var (.iter 0)) = some (iter : ℤ) := by simp [evalInt, SymTerm.evalVal, env, cutIterEnv, LoopSummary.envAt, kvReadLoop]
      have hiter_lt : iter + 1 ≤ sz.Cap / 128 - 2 := by
        have ht258_h : HoldsIn env M₀ t258 := holdsIn_and_right hgd
        unfold t258 at ht258_h
        have hsub1 := evalInt_sub32_mod (bas := .s) (evalInt_const env M₀ 1) S.ht10
        have hmul1 := evalInt_mulLo32_mod (bas := .s) hit_ev (evalInt_const env M₀ 1)
        have hadd1 := evalInt_add32_mod (bas := .s) hsub1 hmul1
        have hadd2 := evalInt_add32_mod (bas := .s) hadd1 (evalInt_const env M₀ 1)
        have hmod_eq : (((1 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32 + ((iter : ℤ) * 1) % 2 ^ 32) % 2 ^ 32 + 1) % 2 ^ 32 =
            (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) := by omega
        rw [hmod_eq] at hadd2
        have hsp := evalInt_setp_s32 (c := .eq) hadd2 (evalInt_const env M₀ 0)
        have hcap_le := F.h_cap.2
        have hts0 : toSigned .w32 (((iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ)) % 2 ^ 32) = (iter : ℤ) + 2 - ((sz.Cap / 128 : ℕ) : ℤ) := by
          unfold toSigned; rw [show Width.w32.bits = 32 from rfl]; split_ifs <;> omega
        simp only [Cmp.eval, hts0, show toSigned .w32 0 = 0 by decide, decide_eq_true_eq] at hsp
        have hne := holdsIn_of_evalInt_ite (evalInt_pnot_ite hsp) ht258_h; omega
      have hk_lp := eval_k_loop_base F hSafe b rfl ht he rfl S hnb_ge2 hiter_lt
      have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have ht239 : EvalMod64 env M₀ t239 ((iter : ℤ) * (-128)) := by
        unfold t239; exact evalMod64_mulLo (bas := .s) (eval64_of_evalInt hit_ev) (eval64_const env M₀ (-128))
      have hrow : evalInt env M₀ t284 = some (((sz.Cap / 128 - 3 - iter) * 128 + (112 + t / 8) : ℕ) : ℤ) := by
        unfold t284
        have ha1 := evalMod64_add (bas := .s) (eval64_const env M₀ (-272)) (eval64_of_mod ht239)
        have ha2 := evalMod64_add (bas := .s) (eval64_of_mod ha1) (eval64_of_evalInt S.ht269)
        have ha3 := evalMod64_add (bas := .s) (eval64_of_mod ha2) (eval64_of_evalInt ht40)
        exact evalInt_of_evalMod64_eq ha3 (by have := F.h_cap.2; omega) (Nat.cast_nonneg _) (by have := F.h_cap.2; omega)
      have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
      have hkv_st : EvalMod64 env M₀ t153 (signedBits .w64 (paramInt L 56 .w64) * 32) := by
        unfold t153; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_56)
      refine ⟨sz.Cap / 128 - 3 - iter, 112 + t / 8, by omega, by omega, indicesAt_4_eq S.ht144 hrow S.ht152 hdl, ?_⟩
      dsimp only; unfold t283 t281 t279 t277 t275 t273 t271; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_lp) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_of_mod hkv_st))) (eval64_const env M₀ 128))).trans (by by_cases h352 : paramInt L 352 .w64 = 0 <;> simp only [h352, ↓reduceIte] <;> (apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring))

set_option maxHeartbeats 16000000 in
theorem o_writes_land :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes, w.elem.view = 0 → summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  intro L M₀ sz s i cuts hL hM _ hpre _ w hw hvw
  have F := launch_pre_facts hL hM hpre
  rw [summary_eq] at hw
  simp only [summaryRec, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hvw -- W[0] LSE
  · simp at hvw -- W[1] LSE
  · -- W[2] O normal (row_off=0, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    exact (ho_b).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[3] O normal (row_off=0, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t57; exact ((evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[4] O normal (row_off=0, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t63; exact ((evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[5] O normal (row_off=0, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t69 t63; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[6] O normal (row_off=16, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[7] O normal (row_off=16, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t79 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[8] O normal (row_off=16, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t80 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[9] O normal (row_off=16, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t81 t80 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[10] O normal (row_off=32, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t82 t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[11] O normal (row_off=32, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t85 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[12] O normal (row_off=32, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t86 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[13] O normal (row_off=32, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t87 t86 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[14] O normal (row_off=48, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t88 t82 t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[15] O normal (row_off=48, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t91 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[16] O normal (row_off=48, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t92 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[17] O normal (row_off=48, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t93 t92 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[18] O early-exit (row_off=0, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    exact (ho_b).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[19] O early-exit (row_off=0, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t57; exact ((evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[20] O early-exit (row_off=0, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t63; exact ((evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[21] O early-exit (row_off=0, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t69 t63; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[22] O early-exit (row_off=16, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[23] O early-exit (row_off=16, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t79 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[24] O early-exit (row_off=16, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t80 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[25] O early-exit (row_off=16, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t81 t80 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[26] O early-exit (row_off=32, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t82 t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[27] O early-exit (row_off=32, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t85 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[28] O early-exit (row_off=32, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t86 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[29] O early-exit (row_off=32, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t87 t86 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[30] O early-exit (row_off=48, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t88 t82 t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[31] O early-exit (row_off=48, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t91 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[32] O early-exit (row_off=48, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t92 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[33] O early-exit (row_off=48, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t93 t92 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · simp at hvw -- W[34] LSE
  · simp at hvw -- W[35] LSE
  · simp at hvw -- W[36] LSE
  · simp at hvw -- W[37] LSE

set_option maxHeartbeats 16000000 in
theorem writes_land_under_safe :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeSplitKv L M₀ sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).Specialized L →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ w ∈ summary.writes, summary.WriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  intro L M₀ sz s i cuts hSafe hL hM _ hpre _ w hw
  have F := launch_pre_facts hL hM hpre
  rw [summary_eq] at hw
  simp only [summaryRec, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- W[0] LSE normal (k_off=0)
    apply lse_write_lands F rfl rfl rfl rfl
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have hlse_b := eval_lse_base_nm F hSafe b rfl ht hcy hcz he S
    have hgx := F.hgx; have hp180 := F.h_p180 b.pos; rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    have hq_eq := (F.h_batch b).hq_eq
    have hrow_lt : 64 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 0) < sz.seqlen_q b := by have := F.h_even_mn.2.2.2.2.2; omega
    have ht23 := evalInt_tidOnly_of_all (M₀ := M₀) t23 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have ht24 := evalInt_tidOnly_of_all (M₀ := M₀) t24 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hidx3 : evalInt env M₀ _ = some ((64 * cid.x + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ) :=
      evalInt_of_evalMod64_eq
        (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht22) (eval64_of_evalInt ht23))) (eval64_of_evalInt ht24))
        (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    refine ⟨64 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 0), hrow_lt, indicesAt_3_eq S.ht20 S.ht21 hidx3, ?_⟩
    exact (hlse_b).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[1] LSE normal (k_off=8)
    apply lse_write_lands F rfl rfl rfl rfl
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have hlse_b := eval_lse_base_nm F hSafe b rfl ht hcy hcz he S
    have hgx := F.hgx; have hp180 := F.h_p180 b.pos; rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    have hq_eq := (F.h_batch b).hq_eq
    have hrow_lt : 64 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) < sz.seqlen_q b := by have := F.h_even_mn.2.2.2.2.2; omega
    have ht23 := evalInt_tidOnly_of_all (M₀ := M₀) t23 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have ht24 := evalInt_tidOnly_of_all (M₀ := M₀) t24 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hidx3 : evalInt env M₀ _ = some ((64 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ) :=
      evalInt_of_evalMod64_eq
        (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 8) (eval64_of_evalInt S.ht22))) (eval64_of_evalInt ht23))) (eval64_of_evalInt ht24))
        (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    refine ⟨64 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8), hrow_lt, indicesAt_3_eq S.ht20 S.ht21 hidx3, ?_⟩
    exact ((evalMod64_add (bas := .b) (eval64_of_mod hlse_b) (eval64_const env M₀ 32))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[2] O normal (row_off=0, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    exact (ho_b).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[3] O normal (row_off=0, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t57; exact ((evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[4] O normal (row_off=0, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t63; exact ((evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[5] O normal (row_off=0, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t69 t63; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[6] O normal (row_off=16, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[7] O normal (row_off=16, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t79 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[8] O normal (row_off=16, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t80 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[9] O normal (row_off=16, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t81 t80 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[10] O normal (row_off=32, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t82 t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[11] O normal (row_off=32, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t85 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[12] O normal (row_off=32, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t86 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[13] O normal (row_off=32, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t87 t86 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[14] O normal (row_off=48, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t88 t82 t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[15] O normal (row_off=48, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t91 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[16] O normal (row_off=48, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t92 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[17] O normal (row_off=48, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t93 t92 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[18] O early-exit (row_off=0, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    exact (ho_b).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[19] O early-exit (row_off=0, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t57; exact ((evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[20] O early-exit (row_off=0, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t63; exact ((evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[21] O early-exit (row_off=0, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 0) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by
      unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t69 t63; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod ho_b) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[22] O early-exit (row_off=16, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[23] O early-exit (row_off=16, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t79 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[24] O early-exit (row_off=16, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t80 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[25] O early-exit (row_off=16, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 16) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by
      unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t81 t80 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[26] O early-exit (row_off=32, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t82 t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[27] O early-exit (row_off=32, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t85 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[28] O early-exit (row_off=32, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t86 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[29] O early-exit (row_off=32, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 32) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
      unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t87 t86 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[30] O early-exit (row_off=48, d_off=0)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 0) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t88 t82 t76; exact ((evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[31] O early-exit (row_off=48, d_off=4)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 4) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t91 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[32] O early-exit (row_off=48, d_off=64)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 64) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t92 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[33] O early-exit (row_off=48, d_off=68)
    apply o_write_lands F rfl rfl rfl rfl (row_off := 48) (d_off := 68) (by decide) (by decide)
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by
      unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have ho_b := eval_o_base F ht he S
    have ho_st : EvalMod64 env M₀ t75 (signedBits .w64 (paramInt L 136 .w64) * 32) := by
      unfold t75; exact evalMod64_shl (bas := .b) 5 5 rfl (by decide) (eval64_stride he M₀ F.hload_136)
    refine ⟨indicesAt_5_eq (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl, ?_⟩
    unfold t93 t92 t88 t82 t76; exact ((evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .b) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod ho_b) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_of_mod ho_st))) (eval64_const env M₀ 128))) (eval64_const env M₀ 8))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[34] LSE early-exit (row_off=0)
    apply lse_write_lands F rfl rfl rfl rfl
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have hlse_ee := eval_lse_base_ee F hSafe b rfl ht hcy hcz he S
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ _ = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht22) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have hgx := F.hgx; have hp180 := F.h_p180 b.pos; rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    have hq_eq := (F.h_batch b).hq_eq
    have hrow_lt : 64 * cid.x + 0 + t / 8 < sz.seqlen_q b := by have := F.h_even_mn.2.2.2.2.2; omega
    refine ⟨64 * cid.x + 0 + t / 8, hrow_lt, indicesAt_3_eq S.ht20 S.ht21 hrow, ?_⟩
    exact (hlse_ee).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[35] LSE early-exit (row_off=16)
    apply lse_write_lands F rfl rfl rfl rfl
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have hlse_ee := eval_lse_base_ee F hSafe b rfl ht hcy hcz he S
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ _ = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht22))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have hgx := F.hgx; have hp180 := F.h_p180 b.pos; rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    have hq_eq := (F.h_batch b).hq_eq
    have hrow_lt : 64 * cid.x + 16 + t / 8 < sz.seqlen_q b := by have := F.h_even_mn.2.2.2.2.2; omega
    refine ⟨64 * cid.x + 16 + t / 8, hrow_lt, indicesAt_3_eq S.ht20 S.ht21 hrow, ?_⟩
    exact ((evalMod64_add (bas := .b) (eval64_of_mod hlse_ee) (eval64_const env M₀ 64))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[36] LSE early-exit (row_off=32)
    apply lse_write_lands F rfl rfl rfl rfl
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have hlse_ee := eval_lse_base_ee F hSafe b rfl ht hcy hcz he S
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ _ = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht22))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have hgx := F.hgx; have hp180 := F.h_p180 b.pos; rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    have hq_eq := (F.h_batch b).hq_eq
    have hrow_lt : 64 * cid.x + 32 + t / 8 < sz.seqlen_q b := by have := F.h_even_mn.2.2.2.2.2; omega
    refine ⟨64 * cid.x + 32 + t / 8, hrow_lt, indicesAt_3_eq S.ht20 S.ht21 hrow, ?_⟩
    exact ((evalMod64_add (bas := .b) (eval64_of_mod hlse_ee) (eval64_const env M₀ 128))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)
  · -- W[37] LSE early-exit (row_off=48)
    apply lse_write_lands F rfl rfl rfl rfl
    intro cid t hcx hcy hcz ht hgd
    let b : Fin sz.B := ⟨cid.y, by rw [← F.hgy]; exact hcy⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b rfl he hcx hcy hcz
    have hlse_ee := eval_lse_base_ee F hSafe b rfl ht hcy hcz he S
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hrow : evalInt env M₀ _ = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht22))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
    have hgx := F.hgx; have hp180 := F.h_p180 b.pos; rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    have hq_eq := (F.h_batch b).hq_eq
    have hrow_lt : 64 * cid.x + 48 + t / 8 < sz.seqlen_q b := by have := F.h_even_mn.2.2.2.2.2; omega
    refine ⟨64 * cid.x + 48 + t / 8, hrow_lt, indicesAt_3_eq S.ht20 S.ht21 hrow, ?_⟩
    exact ((evalMod64_add (bas := .b) (eval64_of_mod hlse_ee) (eval64_const env M₀ 192))).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); push_cast; ring)

private def WriteAligned {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] (w : WriteEventSummary) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (cuts : CutVal) (cid : Dim3) (t iter : Nat) (idx : List ℤ),
    InGrid L summary.ntid cid t →
    w.elem.indicesAt (cutIterEnv cuts L cid t w.loop iter) M₀ = some idx →
    idx ≠ [] ∧ (w.span : ℤ) ∣ idx.getLastD 0

set_option maxHeartbeats 8000000 in
private theorem write_aligned (w : WriteEventSummary) (hw : w ∈ summary.writes) :
    WriteAligned (𝕜 := 𝕜) w := by
  rw [summary_eq] at hw
  simp only [summaryRec, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ _ _ _ _ _ _ h => idx_aligned_1_of_cons h -- W[0] LSE (span 1)
  · exact fun _ _ _ _ _ _ _ _ h => idx_aligned_1_of_cons h -- W[1] LSE (span 1)
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[2] O (span 4, d_off=0)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 0, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[3] O (span 4, d_off=4)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 1, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[4] O (span 4, d_off=64)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 16, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[5] O (span 4, d_off=68)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 17, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[6] O (span 4, d_off=0)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 0, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[7] O (span 4, d_off=4)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 1, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[8] O (span 4, d_off=64)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 16, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[9] O (span 4, d_off=68)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 17, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[10] O (span 4, d_off=0)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 0, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[11] O (span 4, d_off=4)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 1, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[12] O (span 4, d_off=64)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 16, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[13] O (span 4, d_off=68)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 17, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[14] O (span 4, d_off=0)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 0, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[15] O (span 4, d_off=4)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 1, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[16] O (span 4, d_off=64)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 16, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[17] O (span 4, d_off=68)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 17, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[18] O (span 4, d_off=0)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 0, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[19] O (span 4, d_off=4)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 1, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[20] O (span 4, d_off=64)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 16, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[21] O (span 4, d_off=68)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 17, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[22] O (span 4, d_off=0)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 0, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[23] O (span 4, d_off=4)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 1, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[24] O (span 4, d_off=64)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 16, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[25] O (span 4, d_off=68)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 17, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[26] O (span 4, d_off=0)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 0, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[27] O (span 4, d_off=4)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 1, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[28] O (span 4, d_off=64)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 16, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[29] O (span 4, d_off=68)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 17, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[30] O (span 4, d_off=0)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 0, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[31] O (span 4, d_off=4)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 1, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[32] O (span 4, d_off=64)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 16, by push_cast; ring⟩ hidx
  · intro L M₀ cuts cid t iter idx hgrid hidx -- W[33] O (span 4, d_off=68)
    have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) (envAgrees_cutIterEnv cuts L cid t none iter).htid (by rw [summary_ntid] at hgrid; exact hgrid.2.2.2)
    exact idx_aligned_k_of_5 (k := 4) hdl ⟨2 * (t % 8 : ℤ) + 17, by push_cast; ring⟩ hidx
  · exact fun _ _ _ _ _ _ _ _ h => idx_aligned_1_of_cons h -- W[34] LSE (span 1)
  · exact fun _ _ _ _ _ _ _ _ h => idx_aligned_1_of_cons h -- W[35] LSE (span 1)
  · exact fun _ _ _ _ _ _ _ _ h => idx_aligned_1_of_cons h -- W[36] LSE (span 1)
  · exact fun _ _ _ _ _ _ _ _ h => idx_aligned_1_of_cons h -- W[37] LSE (span 1)

/-- Unconditional `OneWriter` (`summary.OneWriter`): every write is aligned to its span (`4` on `O`,
`1` on `LSE`), and every output view has `hasBuffer = false`. -/
theorem one_writer : summary.OneWriter (memSpec (𝕜 := 𝕜)) := by
  apply summary.oneWriter_of_elems (memSpec (𝕜 := 𝕜))
  · intro sz; dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec]; cases sz.appends <;> cases decide (1 < sz.Nsplit) <;> exact ⟨_, rfl⟩
  · intro n₁ n₂ h₁ h₂ _ L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay o ho hvw
      cid cid' t t' iter₁ iter₂ hgrid hgrid' _ _ _ _ idx₁ hidx₁ _ idx₂ hidx₂ _ k₁ hk₁ k₂ hk₂ hbump
    set w₁ := summary.writes[n₁]
    set w₂ := summary.writes[n₂]
    have hw₁ : w₁ ∈ summary.writes := List.getElem_mem h₁
    have hw₂ : w₂ ∈ summary.writes := List.getElem_mem h₂
    have hbytes : w₂.bytes = w₁.bytes ∧ w₂.span = w₁.span := by
      have hall : ∀ w ∈ summary.writes,
          (w.elem.view = 0 ∧ w.bytes = 8 ∧ w.span = 4) ∨ (w.elem.view = 1 ∧ w.bytes = 4 ∧ w.span = 1) := by
        intro w hw; rw [summary_eq] at hw
        simp only [summaryRec, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl⟩
      rcases hall w₁ hw₁ with ⟨hv1, hb1, hs1⟩ | ⟨hv1, hb1, hs1⟩ <;>
        rcases hall w₂ hw₂ with ⟨hv2, hb2, hs2⟩ | ⟨hv2, hb2, hs2⟩ <;> omega
    obtain ⟨hbytes_eq, hspan_eq⟩ := hbytes
    obtain ⟨hne₁, hdvd₁⟩ := write_aligned (𝕜 := 𝕜) w₁ hw₁ L M₀ cuts cid t iter₁ idx₁ hgrid hidx₁
    obtain ⟨hne₂, hdvd₂⟩ := write_aligned (𝕜 := 𝕜) w₂ hw₂ L M₀ cuts cid' t' iter₂ idx₂ hgrid' hidx₂
    rw [hspan_eq] at hdvd₂ hk₂
    have heq : idx₂ = idx₁ := by
      have hk_eq : k₁ = k₂ := by
        have hlast := congrArg (fun l => l.getLastD 0) hbump
        have hgl_cons : ∀ (a : ℤ) (l : List ℤ), l ≠ [] → (a :: l).getLastD 0 = l.getLastD 0 := by
          intro a l h; cases l with | nil => exact absurd rfl h | cons _ _ => rfl
        have hgl : ∀ (l : List ℤ) (k : ℕ), l ≠ [] → (bumpLast l k).getLastD 0 = l.getLastD 0 + (k : ℤ) := by
          intro l k hl
          induction l with
          | nil => exact absurd rfl hl
          | cons a rest ih =>
            cases rest with
            | nil => simp [bumpLast]
            | cons b rs =>
              have hne_b : bumpLast (b :: rs) k ≠ [] := by cases rs <;> simp [bumpLast]
              simp only [bumpLast]; rw [hgl_cons a _ hne_b, hgl_cons a (b :: rs) (List.cons_ne_nil _ _)]
              exact ih (List.cons_ne_nil _ _)
        rw [hgl idx₁ k₁ hne₁, hgl idx₂ k₂ hne₂] at hlast
        obtain ⟨q₁, hq₁⟩ := hdvd₁; obtain ⟨q₂, hq₂⟩ := hdvd₂
        have : ((w₁.span : ℤ) * q₁ + (k₁ : ℤ)) % (w₁.span : ℤ) = ((w₁.span : ℤ) * q₂ + (k₂ : ℤ)) % (w₁.span : ℤ) := by
          rw [← hq₁, ← hq₂, hlast]
        rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hk₁),
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hk₂)] at this
        exact_mod_cast this
      subst hk_eq
      have hinj : ∀ (l₁ l₂ : List ℤ) (k : ℕ), bumpLast l₁ k = bumpLast l₂ k → l₁ = l₂ := by
        intro l₁; induction l₁ with
        | nil => intro l₂ k h; cases l₂ with | nil => rfl | cons a rs => cases rs <;> simp [bumpLast] at h
        | cons a₁ rs₁ ih =>
          intro l₂ k h
          cases l₂ with
          | nil => cases rs₁ <;> simp [bumpLast] at h
          | cons a₂ rs₂ =>
            cases rs₁ with
            | nil =>
              cases rs₂ with
              | nil => simp only [bumpLast, List.cons.injEq, and_true] at h; congr 1; omega
              | cons _ rs₂' => simp only [bumpLast, List.cons.injEq] at h; cases rs₂' <;> simp [bumpLast] at h
            | cons _ rs₁' =>
              cases rs₂ with
              | nil => simp only [bumpLast, List.cons.injEq] at h; cases rs₁' <;> simp [bumpLast] at h
              | cons _ _ => simp only [bumpLast, List.cons.injEq] at h; exact congrArg₂ List.cons h.1 (ih _ k h.2)
      exact (hinj idx₁ idx₂ k₁ hbump).symm
    exact ⟨heq, hspan_eq, hbytes_eq⟩
  · intro n₁ n₂ h₁ h₂ _ L M₀ sz s i cuts _ _ _ _ _ hplaced layout hlay o₁ ho₁ _ _
      cid _ t _ iter₁ _ _ _ hg _ hit₁ _ hg₁ _ _ _ idx₁ hi₁ hpad₁ _ _ _ _
    obtain ⟨o', ho', _, _, idx', hi', _, _, hsp, _, hrun⟩ :=
      (hplaced.2.2.2 _ (List.getElem_mem h₁) cid t hg).2 iter₁ hit₁ hg₁ layout hlay
    rw [ho₁, Option.some.injEq] at ho'; subst ho'
    rw [hi₁, Option.some.injEq] at hi'; subst hi'
    rcases hrun with hin | ⟨hbuf, -⟩
    · exact absurd (hin 0 hsp).1 (hpad₁ 0 hsp)
    · have hnb := hasBuffer_false_of_output L hlay ho₁
      rw [hnb] at hbuf; exact Bool.noConfusion hbuf

/-! ## 9. Unconditional `elements_written` & `AllStructuralUnder` Bundle -/

private theorem writerAt_o {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {idx : List ℤ}
    {wcx wcy wcz wth : SymTerm} {cx cy cz t : Nat}
    (hcx : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wcx = some (cx : ℤ))
    (hcy : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wcy = some (cy : ℤ))
    (hcz : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wcz = some (cz : ℤ))
    (hth : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wth = some (t : ℤ))
    {site : Nat} {guard addr : SymTerm} {bytes span : Nat} {elem : ViewElem} {wd : List SymTerm} :
    WriteEventSummary.writerAt
      { site := site, guard := guard, addr := addr, bytes := bytes, span := span, elem := elem,
        loop := none, atomic := false,
        writerCta := [(.sreg .ctaidX, wcx), (.sreg .ctaidY, wcy), (.sreg .ctaidZ, wcz)],
        writerThread := wth, writerInst := [], writerDomain := wd } L M₀ cuts idx =
      some (⟨cx, cy, cz⟩, t, 0) := by
  have hx1 : (Var.sreg SReg.ctaidX == Var.sreg SReg.ctaidX) = true := by decide
  have hy1 : (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidX) = false := by decide
  have hy2 : (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidY) = true := by decide
  have hz1 : (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidX) = false := by decide
  have hz2 : (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidY) = false := by decide
  have hz3 : (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidZ) = true := by decide
  simp only [WriteEventSummary.writerAt, List.lookup, hx1, hy1, hy2, hz1, hz2, hz3,
    hcx, hcy, hcz, hth, Option.map_some, Option.bind_some, Option.pure_def, Int.toNat_natCast]
  rfl

private theorem writerAt_lse {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {idx : List ℤ}
    {wcz wcy wcx wth : SymTerm} {cx cy cz t : Nat}
    (hcz : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wcz = some (cz : ℤ))
    (hcy : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wcy = some (cy : ℤ))
    (hcx : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wcx = some (cx : ℤ))
    (hth : evalInt (withCutVal cuts (atIndices (launchEnv L) idx)) M₀ wth = some (t : ℤ))
    {site : Nat} {guard addr : SymTerm} {bytes span : Nat} {elem : ViewElem} {wd : List SymTerm} :
    WriteEventSummary.writerAt
      { site := site, guard := guard, addr := addr, bytes := bytes, span := span, elem := elem,
        loop := none, atomic := false,
        writerCta := [(.sreg .ctaidZ, wcz), (.sreg .ctaidY, wcy), (.sreg .ctaidX, wcx)],
        writerThread := wth, writerInst := [], writerDomain := wd } L M₀ cuts idx =
      some (⟨cx, cy, cz⟩, t, 0) := by
  have hx1 : (Var.sreg SReg.ctaidX == Var.sreg SReg.ctaidZ) = false := by decide
  have hx2 : (Var.sreg SReg.ctaidX == Var.sreg SReg.ctaidY) = false := by decide
  have hx3 : (Var.sreg SReg.ctaidX == Var.sreg SReg.ctaidX) = true := by decide
  have hy1 : (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidZ) = false := by decide
  have hy2 : (Var.sreg SReg.ctaidY == Var.sreg SReg.ctaidY) = true := by decide
  have hz1 : (Var.sreg SReg.ctaidZ == Var.sreg SReg.ctaidZ) = true := by decide
  simp only [WriteEventSummary.writerAt, List.lookup, hx1, hx2, hx3, hy1, hy2, hz1,
    hcx, hcy, hcz, hth, Option.map_some, Option.bind_some, Option.pure_def, Int.toNat_natCast]
  rfl

private theorem eval_o_t50 {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {sz : Sizes}
    (b : Fin sz.B) (h : Fin (sz.Hk * sz.G)) (i : Fin (sz.seqlen_q b)) (d : Fin sz.D)
    (hi_lt : (i.1 : ℤ) < 2 ^ 31) :
    let wenv := withCutVal cuts (atIndices (launchEnv L) [0, (b.1 : ℤ), (h.1 : ℤ), (i.1 : ℤ), (d.1 : ℤ)])
    evalInt wenv M₀ t50 = some (((i.1 % 16) * 8 : ℕ) : ℤ) := by
  intro wenv
  have ho3 : evalInt wenv M₀ (.var (.outIndex 3)) = some (i.1 : ℤ) := rfl
  have ht44 : evalInt wenv M₀ t44 = some (2 * (i.1 : ℤ)) := by
    unfold t44; rw [evalInt_mulLo64 (bas := .s) ho3 (evalInt_const wenv M₀ 2), show (i.1 : ℤ) * 2 = 2 * (i.1 : ℤ) by ring, Int.emod_eq_of_lt (by omega) (by omega)]
  have ht49 : evalInt wenv M₀ t49 = some ((2 * (i.1 % 64) : ℕ) : ℤ) := by
    unfold t49; rw [evalInt_rem_u64 128 ht44 (by omega) (by decide) (by decide)]; congr 1; omega
  have hsh1 := evalInt_shr_u64 1 1 rfl (by decide) ht49 (Nat.cast_nonneg _) (by omega)
  rw [show ((2 * (i.1 % 64) : ℕ) : ℤ) / 2 ^ 1 = ((i.1 % 64 : ℕ) : ℤ) by omega] at hsh1
  have ha15 := evalInt_and_u64 15 hsh1 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
  rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 by decide, nat_and_15_eq_mod, show (i.1 % 64) % 16 = i.1 % 16 by omega] at ha15
  unfold t50
  rw [evalInt_shl64_lit (bas := .u) 3 3 rfl (by decide) ha15, Int.emod_eq_of_lt (by positivity) (by omega)]
  apply congrArg some; push_cast; ring

private theorem eval_o_wt_core {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {sz : Sizes}
    (b : Fin sz.B) (h : Fin (sz.Hk * sz.G)) (i : Fin (sz.seqlen_q b)) (d : Fin sz.D)
    (hi_lt : (i.1 : ℤ) < 2 ^ 31) (hd_lt : d.1 < 128)
    {t_sub : SymTerm} {cs : Nat}
    (hsub : evalInt (withCutVal cuts (atIndices (launchEnv L) [0, (b.1 : ℤ), (h.1 : ℤ), (i.1 : ℤ), (d.1 : ℤ)])) M₀ t_sub =
      some ((((d.1 % 64) / 8 : ℕ) : ℤ) * 16)) :
    let wenv := withCutVal cuts (atIndices (launchEnv L) [0, (b.1 : ℤ), (h.1 : ℤ), (i.1 : ℤ), (d.1 : ℤ)])
    evalInt wenv M₀
      (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.u, width := Width.w64 })
        (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.u, width := Width.w64 })
          (SymTerm.app2 (Fn2.ibin IBin.or { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0)
            (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 })
              (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.u, width := Width.w64 })
                (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) t_sub (SymTerm.const 4)) (SymTerm.const 7)) (SymTerm.const 0))) t50)
        (SymTerm.const 0)) =
      some (((i.1 % 16) * 8 + (d.1 % 64) / 8 : ℕ) : ℤ) := by
  intro wenv
  have ht50 := eval_o_t50 (L := L) (M₀ := M₀) (cuts := cuts) b h i d hi_lt
  have hsh4 := evalInt_shr_u64 4 4 rfl (by decide) hsub (by positivity) (by omega)
  rw [show (((d.1 % 64) / 8 : ℕ) : ℤ) * 16 / 2 ^ 4 = (((d.1 % 64) / 8 : ℕ) : ℤ) by omega] at hsh4
  have ha7 := evalInt_and_u64 7 hsh4 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
  rw [Int.toNat_natCast, show (7 : ℤ).toNat = 7 by decide, nat_and_7_eq_mod, Nat.mod_eq_of_lt (by omega : (d.1 % 64) / 8 < 8)] at ha7
  have hsh0 := evalInt_shl64_lit (bas := .u) 0 0 rfl (by decide) ha7
  rw [pow_zero, mul_one, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at hsh0
  have ho1 := evalInt_or_u64 (evalInt_const wenv M₀ 0) hsh0 (by decide) (by decide) (Nat.cast_nonneg _) (by omega)
  simp only [show (0 : ℤ).toNat = 0 by decide, Int.toNat_natCast, Nat.zero_or] at ho1
  have ho2 := evalInt_or_u64 ho1 ht50 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
  simp only [Int.toNat_natCast] at ho2
  have hor_eq : ((d.1 % 64) / 8 ||| (i.1 % 16) * 8) = (i.1 % 16) * 8 + (d.1 % 64) / 8 := by
    have hlt8 : (d.1 % 64) / 8 < 8 := by omega
    have hlt16 : i.1 % 16 < 16 := Nat.mod_lt _ (by decide)
    generalize (d.1 % 64) / 8 = x at hlt8
    generalize i.1 % 16 = y at hlt16
    revert x y; decide
  rw [hor_eq] at ho2
  exact evalInt_or_zero_right ho2 (by omega)

private theorem eval_o_wt_0 {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {sz : Sizes}
    {b : Fin sz.B} {h : Fin (sz.Hk * sz.G)} {i : Fin (sz.seqlen_q b)} {d : Fin sz.D}
    (hcs : (if d.1 < 64 then 0 else 2) + (d.1 % 8) / 4 = 0)
    (hi_lt : (i.1 : ℤ) < 2 ^ 31 := by omega) (hd_lt : d.1 < 128 := by omega) :
    evalInt (withCutVal cuts (atIndices (launchEnv L) [0, (b.1 : ℤ), (h.1 : ℤ), (i.1 : ℤ), (d.1 : ℤ)])) M₀ t51 =
      some (((i.1 % 16) * 8 + (d.1 % 64) / 8 : ℕ) : ℤ) := by
  unfold t51
  exact eval_o_wt_core b h i d hi_lt hd_lt (cs := 0)
    (evalInt_outIdx4_cond t48 0 (fun x => (((x % 64) / 8 : ℕ) : ℤ) * 16) (by decide) rfl hd_lt hcs)

private theorem eval_o_wt_1 {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {sz : Sizes}
    {b : Fin sz.B} {h : Fin (sz.Hk * sz.G)} {i : Fin (sz.seqlen_q b)} {d : Fin sz.D}
    (hcs : (if d.1 < 64 then 0 else 2) + (d.1 % 8) / 4 = 1)
    (hi_lt : (i.1 : ℤ) < 2 ^ 31 := by omega) (hd_lt : d.1 < 128 := by omega) :
    evalInt (withCutVal cuts (atIndices (launchEnv L) [0, (b.1 : ℤ), (h.1 : ℤ), (i.1 : ℤ), (d.1 : ℤ)])) M₀ t60 =
      some (((i.1 % 16) * 8 + (d.1 % 64) / 8 : ℕ) : ℤ) := by
  unfold t60
  exact eval_o_wt_core b h i d hi_lt hd_lt (cs := 1)
    (evalInt_outIdx4_cond t59 1 (fun x => (((x % 64) / 8 : ℕ) : ℤ) * 16) (by decide) rfl hd_lt hcs)

private theorem eval_o_wt_2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {sz : Sizes}
    {b : Fin sz.B} {h : Fin (sz.Hk * sz.G)} {i : Fin (sz.seqlen_q b)} {d : Fin sz.D}
    (hcs : (if d.1 < 64 then 0 else 2) + (d.1 % 8) / 4 = 2)
    (hi_lt : (i.1 : ℤ) < 2 ^ 31 := by omega) (hd_lt : d.1 < 128 := by omega) :
    evalInt (withCutVal cuts (atIndices (launchEnv L) [0, (b.1 : ℤ), (h.1 : ℤ), (i.1 : ℤ), (d.1 : ℤ)])) M₀ t66 =
      some (((i.1 % 16) * 8 + (d.1 % 64) / 8 : ℕ) : ℤ) := by
  unfold t66
  exact eval_o_wt_core b h i d hi_lt hd_lt (cs := 2)
    (evalInt_outIdx4_cond t65 2 (fun x => (((x % 64) / 8 : ℕ) : ℤ) * 16) (by decide) rfl hd_lt hcs)

private theorem eval_o_wt_3 {L : Launch 𝕜} {M₀ : Mem 𝕜} {cuts : CutVal} {sz : Sizes}
    {b : Fin sz.B} {h : Fin (sz.Hk * sz.G)} {i : Fin (sz.seqlen_q b)} {d : Fin sz.D}
    (hcs : (if d.1 < 64 then 0 else 2) + (d.1 % 8) / 4 = 3)
    (hi_lt : (i.1 : ℤ) < 2 ^ 31 := by omega) (hd_lt : d.1 < 128 := by omega) :
    evalInt (withCutVal cuts (atIndices (launchEnv L) [0, (b.1 : ℤ), (h.1 : ℤ), (i.1 : ℤ), (d.1 : ℤ)])) M₀ t72 =
      some (((i.1 % 16) * 8 + (d.1 % 64) / 8 : ℕ) : ℤ) := by
  unfold t72
  exact eval_o_wt_core b h i d hi_lt hd_lt (cs := 3)
    (evalInt_outIdx4_cond t71 3 (fun x => (((x % 64) / 8 : ℕ) : ℤ) * 16) (by decide) rfl hd_lt hcs)

set_option maxHeartbeats 16000000 in
theorem o_elements_written : summary.ElementsWrittenOn (memSpec (𝕜 := 𝕜)) 0 := by
  intro L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  dsimp only [MemSpec.of, memSpec] at sz s i
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec] at hlay
  rw [F.h_appends, show decide (1 < sz.Nsplit) = false by rw [F.h_nsplit]; decide] at hlay; dsimp only at hlay
  injection hlay with hl; subst hl
  simp only [List.cons_append, List.nil_append, List.append_nil] at hview; have hveq := Option.some.inj hview; subst hveq
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] at idx ⊢
  rcases idx with ⟨s_f, b_f, h_f, i_f, d_f, u⟩
  have hto : Spec.Shape.Index.toInts (shape := Spec.Shape.dim sz.Nsplit (fun _ => Spec.Shape.dim sz.B (fun b => Spec.Shape.dim (sz.Hk * sz.G)
      (fun _ => Spec.Shape.dim (sz.seqlen_q b) (fun _ => Spec.Shape.dim sz.D (fun _ => Spec.Shape.scalar))))))
      ⟨s_f, b_f, h_f, i_f, d_f, u⟩ =
      [(s_f.1 : ℤ), (b_f.1 : ℤ), (h_f.1 : ℤ), (i_f.1 : ℤ), (d_f.1 : ℤ)] := rfl
  have hs0 : s_f.1 = 0 := by have h1 := s_f.2; have h2 := F.h_nsplit; omega
  rw [hto, hs0, Nat.cast_zero]
  have hp180 := F.h_p180 b_f.pos
  have hq_eq := (F.h_batch b_f).hq_eq
  have hi_lt : (i_f.1 : ℤ) < 2 ^ 31 := by have := i_f.2; omega
  have hd_lt : d_f.1 < 128 := by rw [← F.h_d]; exact d_f.2
  let cid : Dim3 := ⟨i_f.1 / 64, b_f.1, h_f.1⟩
  let t : Nat := (i_f.1 % 16) * 8 + (d_f.1 % 64) / 8
  have hcx : cid.x < L.nctaid.x := by
    have hgx := F.hgx; rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    have := i_f.2; dsimp only [cid]; omega
  have hcy : cid.y < L.nctaid.y := by rw [F.hgy]; exact b_f.2
  have hcz : cid.z < L.nctaid.z := by rw [F.hgz]; exact h_f.2
  have ht : t < 128 := by dsimp only [t]; omega
  have hgrid : InGrid L summary.ntid cid t := ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩
  let env := cutIterEnv cuts L cid t none 0
  have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
  have S := eval_spine F b_f rfl he hcx hcy hcz
  have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
  let wenv := withCutVal cuts (atIndices (launchEnv L) [0, (b_f.1 : ℤ), (h_f.1 : ℤ), (i_f.1 : ℤ), (d_f.1 : ℤ)])
  have hcx_w : evalInt wenv M₀ t45 = some (cid.x : ℤ) := by
    unfold t45 t44
    have hm := evalInt_mulLo64 (bas := .s) (show evalInt wenv M₀ (.var (.outIndex 3)) = some (i_f.1 : ℤ) from rfl) (evalInt_const wenv M₀ 2)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
    rw [evalInt_div_u64 128 hm (by omega) (by omega) (by decide)]; congr 1; dsimp only [cid]; omega
  have hcy_w : evalInt wenv M₀ t46 = some (cid.y : ℤ) := by
    unfold t46
    have hm := evalInt_mulLo64 (bas := .s) (show evalInt wenv M₀ (.var (.outIndex 1)) = some (b_f.1 : ℤ) from rfl) (evalInt_const wenv M₀ 2)
    rw [Int.emod_eq_of_lt (by omega) (by have := F.h_b; have := b_f.2; omega)] at hm
    rw [evalInt_div_u64 2 hm (by omega) (by have := F.h_b; have := b_f.2; omega) (by decide)]; congr 1; dsimp only [cid]; omega
  have hcz_w : evalInt wenv M₀ t47 = some (cid.z : ℤ) := by
    unfold t47
    have hm := evalInt_mulLo64 (bas := .s) (show evalInt wenv M₀ (.var (.outIndex 2)) = some (h_f.1 : ℤ) from rfl) (evalInt_const wenv M₀ 2)
    rw [Int.emod_eq_of_lt (by omega) (by have := F.h_h.2; have := h_f.2; omega)] at hm
    rw [evalInt_div_u64 2 hm (by omega) (by have := F.h_h.2; have := h_f.2; omega) (by decide)]; congr 1; dsimp only [cid]; omega
  let rb : Nat := (i_f.1 % 64) / 16
  let cs : Nat := (if d_f.1 < 64 then 0 else 2) + (d_f.1 % 8) / 4
  have hrb_lt : rb < 4 := by dsimp only [rb]; omega
  have hcs_lt : cs < 4 := by dsimp only [cs]; split_ifs <;> omega
  have hpos : runPos [0, (b_f.1 : ℤ), (h_f.1 : ℤ), (i_f.1 : ℤ), (d_f.1 : ℤ)] 4 = d_f.1 % 4 := by
    simp [runPos]; omega
  by_cases hcap : 0 < sz.Cap
  · have hgd_nm : HoldsIn env M₀ t12 := holdsIn_mk_evalInt_ite S.ht12 hcap
    have hcase : rb * 4 + cs < 16 := by omega
    match hidx16 : rb * 4 + cs with
    | 0 => -- O normal W[2] (rb=0, cs=0)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 2) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_0 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 1 => -- O normal W[3] (rb=0, cs=1)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 3) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_1 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 2 => -- O normal W[4] (rb=0, cs=2)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 4) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_2 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 3 => -- O normal W[5] (rb=0, cs=3)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 5) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_3 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 4 => -- O normal W[6] (rb=1, cs=0)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 6) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_0 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 5 => -- O normal W[7] (rb=1, cs=1)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 7) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_1 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 6 => -- O normal W[8] (rb=1, cs=2)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 8) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_2 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 7 => -- O normal W[9] (rb=1, cs=3)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 9) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_3 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 8 => -- O normal W[10] (rb=2, cs=0)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 10) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_0 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 9 => -- O normal W[11] (rb=2, cs=1)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 11) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_1 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 10 => -- O normal W[12] (rb=2, cs=2)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 12) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_2 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 11 => -- O normal W[13] (rb=2, cs=3)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 13) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_3 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 12 => -- O normal W[14] (rb=3, cs=0)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 14) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_0 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 13 => -- O normal W[15] (rb=3, cs=1)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 15) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_1 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 14 => -- O normal W[16] (rb=3, cs=2)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 16) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_2 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 15 => -- O normal W[17] (rb=3, cs=3)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 17) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_3 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_nm, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | n + 16 => omega
  · have hcap0 : sz.Cap = 0 := by omega
    have hgd_ee : HoldsIn env M₀ t94 := holdsIn_mk_evalInt_ite S.ht94 hcap0
    have hcase : rb * 4 + cs < 16 := by omega
    match hidx16 : rb * 4 + cs with
    | 0 => -- O early-exit W[18] (rb=0, cs=0)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 18) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_0 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 1 => -- O early-exit W[19] (rb=0, cs=1)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 19) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_1 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 2 => -- O early-exit W[20] (rb=0, cs=2)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 20) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_2 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 3 => -- O early-exit W[21] (rb=0, cs=3)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 21) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_3 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t43 = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := by unfold t43; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht35) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 4 => -- O early-exit W[22] (rb=1, cs=0)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 22) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_0 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 5 => -- O early-exit W[23] (rb=1, cs=1)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 23) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_1 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 6 => -- O early-exit W[24] (rb=1, cs=2)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 24) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_2 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 7 => -- O early-exit W[25] (rb=1, cs=3)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 25) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_3 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t77 = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := by unfold t77; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 8 => -- O early-exit W[26] (rb=2, cs=0)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 26) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_0 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 9 => -- O early-exit W[27] (rb=2, cs=1)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 27) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_1 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 10 => -- O early-exit W[28] (rb=2, cs=2)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 28) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_2 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 11 => -- O early-exit W[29] (rb=2, cs=3)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 29) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_3 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t83 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by unfold t83; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 12 => -- O early-exit W[30] (rb=3, cs=0)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 30) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_0 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t36 (fun u => (((u % 8) * 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 13 => -- O early-exit W[31] (rb=3, cs=1)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 31) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_1 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t58 (fun u => (((u % 8) * 8 + 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 14 => -- O early-exit W[32] (rb=3, cs=2)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 32) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_2 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t64 (fun u => (((u % 8) * 8 + 64 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | 15 => -- O early-exit W[33] (rb=3, cs=3)
        obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
          ⟨_, List.mem_of_getElem? (i := 33) (by rw [summary_eq]; rfl), rfl⟩
        subst hw_eq
        have hth := eval_o_wt_3 (L := L) (M₀ := M₀) (cuts := cuts) (b := b_f) (h := h_f) (i := i_f) (d := d_f) (by dsimp only [cs] at hidx16; omega)
        have hdl := evalInt_tidOnly_of_all (M₀ := M₀) t70 (fun u => (((u % 8) * 8 + 68 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
        have hrow : evalInt env M₀ t89 = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := by unfold t89; exact evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht35))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
        have hidx_ev := indicesAt_5_eq (v := 0) (evalInt_const env M₀ 0) he.hcy he.hcz hrow hdl
        refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_o hcx_w hcy_w hcz_w hth, hgrid, rfl, hgd_ee, by dsimp only; rw [hpos]; omega, ?_⟩
        change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev, hpos]
        simp only [Option.map_some, Option.some.injEq, bumpLast, List.cons.injEq, and_true, true_and]
        refine ⟨rfl, rfl, by dsimp only [cid, t, rb] at *; omega, by dsimp only [cid, t, rb, cs] at *; split_ifs at * <;> omega⟩
    | n + 16 => omega

set_option maxHeartbeats 16000000 in
theorem lse_elements_written : summary.ElementsWrittenOn (memSpec (𝕜 := 𝕜)) 1 := by
  intro L M₀ sz s i cuts hL hM _ hpre _ layout hlay view hview idx
  dsimp only [MemSpec.of, memSpec] at sz s i
  have F := launch_pre_facts hL hM hpre
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec] at hlay
  rw [F.h_appends, show decide (1 < sz.Nsplit) = false by rw [F.h_nsplit]; decide] at hlay; dsimp only at hlay
  injection hlay with hl; subst hl
  simp only [List.cons_append, List.nil_append, List.append_nil] at hview; have hveq := Option.some.inj hview; subst hveq
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] at idx ⊢
  rcases idx with ⟨b_f, h_f, i_f, u⟩
  have hto : Spec.Shape.Index.toInts (shape := Spec.Shape.dim sz.B (fun b => Spec.Shape.dim (sz.Hk * sz.G)
      (fun _ => Spec.Shape.dim (sz.seqlen_q b) (fun _ => Spec.Shape.scalar))))
      ⟨b_f, h_f, i_f, u⟩ =
      [(b_f.1 : ℤ), (h_f.1 : ℤ), (i_f.1 : ℤ)] := rfl
  rw [hto]
  have hp180 := F.h_p180 b_f.pos
  have hq_eq := (F.h_batch b_f).hq_eq
  have hi_lt : (i_f.1 : ℤ) < 2 ^ 31 := by have := i_f.2; omega
  let cid : Dim3 := ⟨i_f.1 / 64, b_f.1, h_f.1⟩
  have hcx : cid.x < L.nctaid.x := by
    have hgx := F.hgx; rw [signedBits_w32_of_lt hp180.2, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx
    have := i_f.2; dsimp only [cid]; omega
  have hcy : cid.y < L.nctaid.y := by rw [F.hgy]; exact b_f.2
  have hcz : cid.z < L.nctaid.z := by rw [F.hgz]; exact h_f.2
  let wenv := withCutVal cuts (atIndices (launchEnv L) [(b_f.1 : ℤ), (h_f.1 : ℤ), (i_f.1 : ℤ)])
  have ht27 : evalInt wenv M₀ t27 = some (4 * (i_f.1 : ℤ)) := by
    unfold t27
    rw [evalInt_mulLo64 (bas := .s) (show evalInt wenv M₀ (.var (.outIndex 2)) = some (i_f.1 : ℤ) from rfl) (evalInt_const wenv M₀ 4),
        show (i_f.1 : ℤ) * 4 = 4 * (i_f.1 : ℤ) by ring, Int.emod_eq_of_lt (by omega) (by omega)]
  have hcx_w : evalInt wenv M₀ t28 = some (cid.x : ℤ) := by
    unfold t28; rw [evalInt_div_u64 256 ht27 (by omega) (by omega) (by decide)]; congr 1; dsimp only [cid]; omega
  have hcy_w : evalInt wenv M₀ t26 = some (cid.y : ℤ) := by
    unfold t26
    have hm := evalInt_mulLo64 (bas := .s) (show evalInt wenv M₀ (.var (.outIndex 0)) = some (b_f.1 : ℤ) from rfl) (evalInt_const wenv M₀ 4)
    rw [Int.emod_eq_of_lt (by omega) (by have := F.h_b; have := b_f.2; omega)] at hm
    rw [evalInt_div_u64 4 hm (by omega) (by have := F.h_b; have := b_f.2; omega) (by decide)]; congr 1; dsimp only [cid]; omega
  have hcz_w : evalInt wenv M₀ t25 = some (cid.z : ℤ) := by
    unfold t25
    have hm := evalInt_mulLo64 (bas := .s) (show evalInt wenv M₀ (.var (.outIndex 1)) = some (h_f.1 : ℤ) from rfl) (evalInt_const wenv M₀ 4)
    rw [Int.emod_eq_of_lt (by omega) (by have := F.h_h.2; have := h_f.2; omega)] at hm
    rw [evalInt_div_u64 4 hm (by omega) (by have := F.h_h.2; have := h_f.2; omega) (by decide)]; congr 1; dsimp only [cid]; omega
  have ht29 : evalInt wenv M₀ t29 = some ((4 * (i_f.1 % 64) : ℕ) : ℤ) := by
    unfold t29; rw [evalInt_rem_u64 256 ht27 (by omega) (by decide) (by decide)]; congr 1; omega
  have ht30 : evalInt wenv M₀ t30 = some ((i_f.1 % 64 : ℕ) : ℤ) := by
    unfold t30; rw [evalInt_shr_u64 2 2 rfl (by decide) ht29 (Nat.cast_nonneg _) (by omega)]; congr 1; omega
  by_cases hcap : 0 < sz.Cap
  · let t : Nat := ((i_f.1 % 64) / 16) * 32 + (i_f.1 % 8) * 4
    have ht : t < 128 := by dsimp only [t]; omega
    have hgrid : InGrid L summary.ntid cid t := ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b_f rfl he hcx hcy hcz
    have ht23 := evalInt_tidOnly_of_all (M₀ := M₀) t23 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have ht24 := evalInt_tidOnly_of_all (M₀ := M₀) t24 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hth_nm : evalInt wenv M₀ t31 = some (t : ℤ) := by
      unfold t31
      have ha7 := evalInt_and_u64 7 ht30 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
      rw [Int.toNat_natCast, show (7 : ℤ).toNat = 7 by decide, nat_and_7_eq_mod, show (i_f.1 % 64) % 8 = i_f.1 % 8 by omega] at ha7
      have hs2 := evalInt_shl64_lit (bas := .u) 2 2 rfl (by decide) ha7
      rw [Int.emod_eq_of_lt (by positivity) (by omega)] at hs2
      have ho1 := evalInt_or_u64 (evalInt_const wenv M₀ 0) hs2 (by decide) (by decide) (by positivity) (by omega)
      simp only [show (0 : ℤ).toNat = 0 by decide, Int.toNat_natCast, Nat.zero_or] at ho1
      have hs6 := evalInt_shr_u64 6 6 rfl (by decide) ht29 (Nat.cast_nonneg _) (by omega)
      rw [show ((4 * (i_f.1 % 64) : ℕ) : ℤ) / 2 ^ 6 = (((i_f.1 % 64) / 16 : ℕ) : ℤ) by omega] at hs6
      have ha3 := evalInt_and_u64 3 hs6 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
      rw [Int.toNat_natCast, show (3 : ℤ).toNat = 3 by decide, nat_and_3_eq_mod, Nat.mod_eq_of_lt (by omega : (i_f.1 % 64) / 16 < 4)] at ha3
      have hs5 := evalInt_shl64_lit (bas := .u) 5 5 rfl (by decide) ha3
      rw [Int.emod_eq_of_lt (by positivity) (by omega)] at hs5
      have ho2 := evalInt_or_u64 ho1 hs5 (by positivity) (by omega) (by positivity) (by omega)
      have hor_eq : ((i_f.1 % 8) * 4 ||| ((i_f.1 % 64) / 16) * 32) = ((i_f.1 % 64) / 16) * 32 + (i_f.1 % 8) * 4 := by
        have hx : i_f.1 % 8 < 8 := Nat.mod_lt _ (by decide)
        have hy : (i_f.1 % 64) / 16 < 4 := by omega
        generalize i_f.1 % 8 = x at hx; generalize (i_f.1 % 64) / 16 = y at hy
        revert x y; decide
      have h1 : (((i_f.1 % 8 : ℕ) : ℤ) * 2 ^ 2).toNat = (i_f.1 % 8) * 4 := by omega
      have h2 : ((((i_f.1 % 64) / 16 : ℕ) : ℤ) * 2 ^ 5).toNat = ((i_f.1 % 64) / 16) * 32 := by omega
      rw [Int.toNat_natCast, h1, h2, hor_eq] at ho2
      exact evalInt_or_zero_right ho2 (by omega)
    have ht13_ev : evalInt env M₀ t13 = some (if 0 < sz.Cap ∧ t % 4 = 0 then 1 else 0) := by
      unfold t13
      exact evalInt_and_ite S.ht12 (evalInt_tidOnly_of_all (M₀ := M₀)
        (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (SymTerm.var Var.tid) (SymTerm.const 3)) (SymTerm.const 0)))
        (fun u => if u % 4 = 0 then (1 : ℤ) else 0) rfl (by rfl) he.htid ht)
    by_cases hq8 : (i_f.1 % 16) < 8
    · -- W[0]
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 0) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hge := evalInt_setp_ge32 (evalInt_tidOnly_of_all (M₀ := M₀) t16 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.ht17 (by omega) (by omega)
      have hgd : HoldsIn env M₀ _ := holdsIn_mk_evalInt_ite (evalInt_and_ite ht13_ev (evalInt_pnot_ite hge)) (by dsimp only [cid, t] at *; have := i_f.2; omega)
      have hidx3 : evalInt env M₀ _ = some ((64 * cid.x + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ) :=
        evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht22) (eval64_of_evalInt ht23))) (eval64_of_evalInt ht24)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
      have hidx_ev := indicesAt_3_eq (v := 1) S.ht20 S.ht21 hidx3
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_lse hcz_w hcy_w hcx_w hth_nm, hgrid, rfl, hgd, by simp [runPos], ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, List.cons.injEq, and_true, true_and]
      dsimp only [cid, t] at *; omega
    · -- W[1]
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 1) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hge := evalInt_setp_ge32 (evalInt_tidOnly_of_all (M₀ := M₀) (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t16 (SymTerm.const 8)) (fun u => (((u / 32) * 16 + (u % 32) / 4 + 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.ht17 (by omega) (by omega)
      have hgd : HoldsIn env M₀ _ := holdsIn_mk_evalInt_ite (evalInt_and_ite ht13_ev (evalInt_pnot_ite hge)) (by dsimp only [cid, t] at *; have := i_f.2; omega)
      have hidx3 : evalInt env M₀ _ = some ((64 * cid.x + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ) :=
        evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 8) (eval64_of_evalInt S.ht22))) (eval64_of_evalInt ht23))) (eval64_of_evalInt ht24)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
      have hidx_ev := indicesAt_3_eq (v := 1) S.ht20 S.ht21 hidx3
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_lse hcz_w hcy_w hcx_w hth_nm, hgrid, rfl, hgd, by simp [runPos], ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, List.cons.injEq, and_true, true_and]
      dsimp only [cid, t] at *; omega
  · have hcap0 : sz.Cap = 0 := by omega
    let t : Nat := (i_f.1 % 16) * 8
    have ht : t < 128 := by dsimp only [t]; omega
    have hgrid : InGrid L summary.ntid cid t := ⟨hcx, hcy, hcz, by rw [summary_ntid]; exact ht⟩
    let env := cutIterEnv cuts L cid t none 0
    have he : EnvAgrees L cid t env := envAgrees_cutIterEnv cuts L cid t none 0
    have S := eval_spine F b_f rfl he hcx hcy hcz
    have ht40 := evalInt_tidOnly_of_all (M₀ := M₀) t40 (fun u => ((u / 8 : ℕ) : ℤ)) rfl (by rfl) he.htid ht
    have hth_ee : evalInt wenv M₀ t97 = some (t : ℤ) := by
      unfold t97
      have ha15 := evalInt_and_u64 15 ht30 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
      rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 by decide, nat_and_15_eq_mod, show (i_f.1 % 64) % 16 = i_f.1 % 16 by omega] at ha15
      have hs3 := evalInt_shl64_lit (bas := .u) 3 3 rfl (by decide) ha15
      rw [Int.emod_eq_of_lt (by positivity) (by omega)] at hs3
      have ho1 := evalInt_or_u64 (evalInt_const wenv M₀ 0) hs3 (by decide) (by decide) (by positivity) (by omega)
      simp only [show (0 : ℤ).toNat = 0 by decide, Int.toNat_natCast, Nat.zero_or] at ho1
      exact evalInt_or_zero_right (ho1.trans (congrArg some (by dsimp only [t]; omega))) (by omega)
    let rb : Nat := (i_f.1 % 64) / 16
    have hrb_lt : rb < 4 := by dsimp only [rb]; omega
    match hrb : rb with
    | 0 => -- LSE early-exit W[34] (rb=0)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 34) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hge_ev := evalInt_setp_ge32 (evalInt_tidOnly_of_all (M₀ := M₀) t39 (fun u => ((u / 8 + 0 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.ht17 (by omega) (by have := F.h_p180 b_f.pos; omega)
      have h95_ev := evalInt_tidOnly_of_all (M₀ := M₀) t95 (fun u => if u % 8 = 0 then (0 : ℤ) else 1) rfl (by rfl) he.htid ht
      have h95_ite : evalInt env M₀ t95 = some (if ¬ (t % 8 = 0) then 1 else 0) := by
        rw [h95_ev]; split_ifs <;> first | rfl | omega
      have hgd : HoldsIn env M₀ _ :=
        holdsIn_mk_evalInt_ite (evalInt_and_ite S.ht94 (evalInt_pnot_ite (evalInt_or_ite h95_ite hge_ev)))
          (by dsimp only [cid, t, rb] at *; have := (F.h_batch b_f).hq_eq; have := i_f.2; omega)
      have hrow : evalInt env M₀ _ = some ((64 * cid.x + 0 + t / 8 : ℕ) : ℤ) := evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht22) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
      have hidx_ev := indicesAt_3_eq (v := 1) S.ht20 S.ht21 hrow
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_lse hcz_w hcy_w hcx_w hth_ee, hgrid, rfl, hgd, by simp [runPos], ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, List.cons.injEq, and_true, true_and]
      dsimp only [cid, t, rb] at *; omega
    | 1 => -- LSE early-exit W[35] (rb=1)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 35) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hge_ev := evalInt_setp_ge32 (evalInt_tidOnly_of_all (M₀ := M₀) (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t39 (SymTerm.const 16)) (fun u => ((u / 8 + 16 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.ht17 (by omega) (by have := F.h_p180 b_f.pos; omega)
      have h95_ev := evalInt_tidOnly_of_all (M₀ := M₀) t95 (fun u => if u % 8 = 0 then (0 : ℤ) else 1) rfl (by rfl) he.htid ht
      have h95_ite : evalInt env M₀ t95 = some (if ¬ (t % 8 = 0) then 1 else 0) := by
        rw [h95_ev]; split_ifs <;> first | rfl | omega
      have hgd : HoldsIn env M₀ _ :=
        holdsIn_mk_evalInt_ite (evalInt_and_ite S.ht94 (evalInt_pnot_ite (evalInt_or_ite h95_ite hge_ev)))
          (by dsimp only [cid, t, rb] at *; have := (F.h_batch b_f).hq_eq; have := i_f.2; omega)
      have hrow : evalInt env M₀ _ = some ((64 * cid.x + 16 + t / 8 : ℕ) : ℤ) := evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 16) (eval64_of_evalInt S.ht22))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
      have hidx_ev := indicesAt_3_eq (v := 1) S.ht20 S.ht21 hrow
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_lse hcz_w hcy_w hcx_w hth_ee, hgrid, rfl, hgd, by simp [runPos], ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, List.cons.injEq, and_true, true_and]
      dsimp only [cid, t, rb] at *; omega
    | 2 => -- LSE early-exit W[36] (rb=2)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 36) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hge_ev := evalInt_setp_ge32 (evalInt_tidOnly_of_all (M₀ := M₀) (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t39 (SymTerm.const 32)) (fun u => ((u / 8 + 32 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.ht17 (by omega) (by have := F.h_p180 b_f.pos; omega)
      have h95_ev := evalInt_tidOnly_of_all (M₀ := M₀) t95 (fun u => if u % 8 = 0 then (0 : ℤ) else 1) rfl (by rfl) he.htid ht
      have h95_ite : evalInt env M₀ t95 = some (if ¬ (t % 8 = 0) then 1 else 0) := by
        rw [h95_ev]; split_ifs <;> first | rfl | omega
      have hgd : HoldsIn env M₀ _ :=
        holdsIn_mk_evalInt_ite (evalInt_and_ite S.ht94 (evalInt_pnot_ite (evalInt_or_ite h95_ite hge_ev)))
          (by dsimp only [cid, t, rb] at *; have := (F.h_batch b_f).hq_eq; have := i_f.2; omega)
      have hrow : evalInt env M₀ _ = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 32) (eval64_of_evalInt S.ht22))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
      have hidx_ev := indicesAt_3_eq (v := 1) S.ht20 S.ht21 hrow
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_lse hcz_w hcy_w hcx_w hth_ee, hgrid, rfl, hgd, by simp [runPos], ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, List.cons.injEq, and_true, true_and]
      dsimp only [cid, t, rb] at *; omega
    | 3 => -- LSE early-exit W[37] (rb=3)
      obtain ⟨w_ev, hw_mem, hw_eq⟩ : ∃ w ∈ summary.writes, w = _ :=
        ⟨_, List.mem_of_getElem? (i := 37) (by rw [summary_eq]; rfl), rfl⟩
      subst hw_eq
      have hge_ev := evalInt_setp_ge32 (evalInt_tidOnly_of_all (M₀ := M₀) (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 }) t39 (SymTerm.const 48)) (fun u => ((u / 8 + 48 : ℕ) : ℤ)) rfl (by rfl) he.htid ht) S.ht17 (by omega) (by have := F.h_p180 b_f.pos; omega)
      have h95_ev := evalInt_tidOnly_of_all (M₀ := M₀) t95 (fun u => if u % 8 = 0 then (0 : ℤ) else 1) rfl (by rfl) he.htid ht
      have h95_ite : evalInt env M₀ t95 = some (if ¬ (t % 8 = 0) then 1 else 0) := by
        rw [h95_ev]; split_ifs <;> first | rfl | omega
      have hgd : HoldsIn env M₀ _ :=
        holdsIn_mk_evalInt_ite (evalInt_and_ite S.ht94 (evalInt_pnot_ite (evalInt_or_ite h95_ite hge_ev)))
          (by dsimp only [cid, t, rb] at *; have := (F.h_batch b_f).hq_eq; have := i_f.2; omega)
      have hrow : evalInt env M₀ _ = some ((64 * cid.x + 48 + t / 8 : ℕ) : ℤ) := evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_const env M₀ 48) (eval64_of_evalInt S.ht22))) (eval64_of_evalInt ht40)) (by omega) (Nat.cast_nonneg _) (by have := F.hcx_lim; omega)
      have hidx_ev := indicesAt_3_eq (v := 1) S.ht20 S.ht21 hrow
      refine ⟨_, hw_mem, rfl, cid, t, 0, writerAt_lse hcz_w hcy_w hcx_w hth_ee, hgrid, rfl, hgd, by simp [runPos], ?_⟩
      change (ViewElem.indicesAt _ env M₀).map _ = _; rw [hidx_ev]
      simp only [Option.map_some, Option.some.injEq, runPos, bumpLast, Nat.cast_one, Int.emod_one, Int.toNat_zero, Nat.cast_zero, add_zero, List.cons.injEq, and_true, true_and]
      dsimp only [cid, t, rb] at *; omega
    | n + 4 => omega

theorem elements_written : summary.ElementsWritten (memSpec (𝕜 := 𝕜)) := by
  intro k _ L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
  have F := launch_pre_facts hL hM hpre
  rcases k with _ | _ | k
  · exact o_elements_written L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
  · exact lse_elements_written L M₀ sz s i cuts hL hM hS hpre hcuts layout hlay view hview idx
  · dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec] at hlay
    rw [F.h_appends, show decide (1 < sz.Nsplit) = false by rw [F.h_nsplit]; decide] at hlay; dsimp only at hlay
    injection hlay with hl'; subst hl'
    simp only [List.cons_append, List.nil_append, List.append_nil, List.getElem?_cons_succ, List.getElem?_nil] at hview
    nomatch hview

theorem all_structural_under_safe :
    summary.AllStructuralUnder (memSpec (𝕜 := 𝕜)) SafeSplitKv where
  view_forms := view_forms
  output_places := fun L M₀ M₁ sz s i cuts _ => output_places L M₀ M₁ sz s i cuts
  cuts_hold := fun L M₀ sz s i cuts _ => cuts_hold L M₀ sz s i cuts
  writes_land := writes_land_under_safe
  read_events_land := read_events_land_under_safe
  one_writer := fun L M₀ sz s i cuts _ => one_writer L M₀ sz s i cuts
  elements_written := fun k hk L M₀ sz s i cuts _ => elements_written k hk L M₀ sz s i cuts


end StructuralProofs

/-! ## 10. Concrete Upstream Bug Disproofs (`not_writes_land_issue3162` & `not_read_events_land_issue3096`) -/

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
    · have hab : a = b := beq_iff_eq.mp h
      subst hab; simp only [beq_self_eq_true, Mem.rd_wr_eq]
    · have hba : b ≠ a := fun heq => h (beq_iff_eq.mpr heq.symm)
      have hfalse : (a == b) = false := Bool.eq_false_iff.mpr h
      rw [hfalse, Mem.rd_wr_ne _ _ hba, rd_writeParams_lookup rest a]

private theorem memIntFits_of_rd_bf16_zero {m : Mem ℝ}
    (hrd_num : ∀ (b : Addr) (c : Cell ℝ), m.rd b = some c →
      c = ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩) :
    MemIntFits m := by
  intro a w z hload
  unfold MemRead.load at hload
  have hor_split : ∀ {o1 o2 : Option (Val ℝ)}, (o1 <|> o2) = some (.int z) → o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases hrd : m.rd a with
    | none => simp [hrd] at h1
    | some c => obtain rfl := hrd_num a c hrd; simp [hrd] at h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2; simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2; cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? m a hw' <;> simp only [hlo, Option.bind_some, Option.bind_none, reduceCtorEq] at h3
          cases hhi : MemRead.cellAt? m (a + hw'.bytes) hw' <;> simp [hhi] at h3
      · rcases hor_split h45 with h4 | h5
        · obtain ⟨_, ⟨d, cw⟩, _, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp h4
          have hmem_w : (d, cw) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : ∃ d', d = d' + 1 := by
            cases w <;> simp only [Width.wider, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_w <;>
              rcases hmem_w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
          obtain ⟨d', rfl⟩ := hd_pos
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn; rw [Mem.memRead_rd] at hfn
          cases hrd : m.rd (a - a % cw.bytes) with
          | none => simp [hrd] at hfn
          | some c => obtain rfl := hrd_num _ c hrd; by_cases hcw : Width.w16 = cw <;> simp [hrd, hcw, Val.partAt, Val.intSliceAt] at hfn
        · have h5_unfold : MemRead.loadParts m 4 a w =
              (do let hw' ← w.half?
                  let v1 ← MemRead.cellAt? m a hw' <|> MemRead.loadParts m 3 a hw'
                  let v2 ← MemRead.cellAt? m (a + hw'.bytes) hw' <|> MemRead.loadParts m 3 (a + hw'.bytes) hw'
                  pure (v1.pair v2)) := rfl
          rw [h5_unfold] at h5
          cases hw : w.half? with
          | none => simp [hw] at h5
          | some hw' =>
            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h5
            cases hp1 : (MemRead.cellAt? m a hw' <|> MemRead.loadParts m 3 a hw') <;>
              simp only [hp1, Option.bind_some, Option.bind_none, reduceCtorEq] at h5
            cases hp2 : (MemRead.cellAt? m (a + hw'.bytes) hw' <|> MemRead.loadParts m 3 (a + hw'.bytes) hw') <;>
              simp [hp2] at h5


private def sz_ce1 : Sizes :=
  { B := 2, Hk := 32768, G := 1, D := 128, seqlen_q := fun _ => 65536, Ln := 0, Cap := 128,
    Ro := 0, R2 := 0, Nsplit := 1, appends := false }

private noncomputable def L_ce1 : Launch ℝ where
  nctaid := ⟨1024, 2, 32768⟩
  ntid := some ⟨128, 1, 1⟩
  param := writeParams [
  (0, ⟨.w64, .int (0)⟩),
  (8, ⟨.w64, .int (0)⟩),
  (16, ⟨.w64, .int (0)⟩),
  (24, ⟨.w64, .int (0)⟩),
  (32, ⟨.w64, .int (0)⟩),
  (40, ⟨.w64, .int (0)⟩),
  (48, ⟨.w64, .int (0)⟩),
  (56, ⟨.w64, .int (0)⟩),
  (64, ⟨.w64, .int (0)⟩),
  (72, ⟨.w64, .int (0)⟩),
  (80, ⟨.w64, .int (0)⟩),
  (88, ⟨.w64, .int (0)⟩),
  (96, ⟨.w32, .int (32768)⟩),
  (100, ⟨.w32, .int (32768)⟩),
  (104, ⟨.w32, .int (1)⟩),
  (112, ⟨.w64, .int (0)⟩),
  (120, ⟨.w64, .int (0)⟩),
  (128, ⟨.w64, .int (0)⟩),
  (136, ⟨.w64, .int (0)⟩),
  (144, ⟨.w64, .int (0)⟩),
  (152, ⟨.w64, .int (0)⟩),
  (160, ⟨.w64, .int (1099511627776)⟩),
  (176, ⟨.w32, .int (2)⟩),
  (180, ⟨.w32, .int (65536)⟩),
  (184, ⟨.w32, .int (128)⟩),
  (188, ⟨.w32, .int (0)⟩),
  (192, ⟨.w32, .int (128)⟩),
  (196, ⟨.w32, .int (65536)⟩),
  (200, ⟨.w32, .int (128)⟩),
  (204, ⟨.w32, .int (128)⟩),
  (208, ⟨.w32, .int (0)⟩),
  (212, ⟨.w32, .int (0)⟩),
  (224, ⟨.w64, .int (0)⟩),
  (232, ⟨.w64, .int (0)⟩),
  (240, ⟨.w64, .int (0)⟩),
  (248, ⟨.w64, .int (0)⟩),
  (256, ⟨.w64, .int (0)⟩),
  (264, ⟨.w64, .int (0)⟩),
  (272, ⟨.w64, .int (0)⟩),
  (280, ⟨.w64, .int (0)⟩),
  (288, ⟨.w64, .int (0)⟩),
  (296, ⟨.w64, .int (0)⟩),
  (304, ⟨.w64, .int (0)⟩),
  (312, ⟨.w64, .int (0)⟩),
  (320, ⟨.w64, .int (0)⟩),
  (328, ⟨.w64, .int (0)⟩),
  (336, ⟨.w64, .int (0)⟩),
  (344, ⟨.w64, .int (0)⟩),
  (352, ⟨.w64, .int (0)⟩),
  (360, ⟨.w64, .int (0)⟩),
  (368, ⟨.w32, .int (1)⟩),
  (376, ⟨.w8, .int (255)⟩),
  (388, ⟨.w32, .int (4294967295)⟩),
  (392, ⟨.w32, .int (4294967295)⟩),
  (432, ⟨.w64, .int (0)⟩),
  (440, ⟨.w8, .int (1)⟩),
  (441, ⟨.w8, .int (0)⟩),
  (442, ⟨.w8, .int (1)⟩),
  (444, ⟨.w32, .int (1)⟩),
  (464, ⟨.w8, .int (0)⟩),
  (465, ⟨.w8, .int (0)⟩),
  (216, ⟨.w32, .num .fp32 1⟩),
  (220, ⟨.w32, .num .fp32 ((1 : ℝ) / Real.log 2 : ℝ)⟩),
  (372, ⟨.w32, .num .fp32 1⟩),
  (380, ⟨.w32, .num .fp32 1⟩),
  (384, ⟨.w32, .num .fp32 1⟩),
  (396, ⟨.w32, .num .fp32 0⟩),
  (168, ⟨.w64, .int 0⟩)
  ]

private noncomputable def st_ce1 : (memSpec (𝕜 := ℝ)).State sz_ce1 :=
  { k := fun _ _ _ _ => 0, v := fun _ _ _ _ => 0 }

private noncomputable def in_ce1 : (memSpec (𝕜 := ℝ)).In sz_ce1 :=
  { q := fun _ _ _ _ => 0, cache_seqlens := fun _ => 128, leftpad_k := fun _ => 0,
    block_table := fun _ _ => 0, scale_softmax := 1, window_size_left := -1, window_size_right := -1,
    softcap := 0, alibi_slopes := none, knew := fun _ _ _ _ => 0, vnew := fun _ _ _ _ => 0,
    rotary := none, splitLen := 128 }

private theorem exists_M_ce1 :
    ∃ M : Mem ℝ, MemIntFits M ∧ ∀ (d : Nat), d < 128 → MemRead.load M (d * 2) .w16 = some (.num .bf16 0) := by
  refine ⟨writeRange Mem.empty 0 2 ⟨.w16, .num .bf16 0⟩ 128, ?_, fun d hd => ?_⟩
  · apply memIntFits_of_rd_bf16_zero; intro a c hc
    rcases rd_writeRange_cases Mem.empty 0 2 ⟨.w16, .num .bf16 0⟩ 128 a with h | h
    · rw [h] at hc; exact Option.some.inj hc.symm
    · rw [h, Mem.rd_empty] at hc; nomatch hc
  · exact load_of_rd_some (by simpa using rd_writeRange_hit Mem.empty 0 2 ⟨.w16, .num .bf16 0⟩ (by decide) 128 d hd)

private theorem launchFits_ce1 : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_ce1 := by
  have mkp : ∀ {o : Nat} {w : Width} {z : ℤ}, L_ce1.param.rd o = some ⟨w, .int z⟩ → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L_ce1 o w ∧ 0 ≤ paramInt L_ce1 o w ∧ paramInt L_ce1 o w < 2 ^ w.bits := by
    intro o w z hrd h0 h1
    have hload := load_of_rd_some hrd
    have hpf : ParamFits L_ce1 o w := by simp [ParamFits, MemRead.intAt?, hload]
    have hp : paramInt L_ce1 o w = z := by unfold paramInt; simp [Mem.intAt?, MemRead.intAt?, hload]
    rw [hp]; exact ⟨hpf, h0, h1⟩
  have r0 : L_ce1.param.rd 0 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r8 : L_ce1.param.rd 8 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r16 : L_ce1.param.rd 16 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r24 : L_ce1.param.rd 24 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r32 : L_ce1.param.rd 32 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r40 : L_ce1.param.rd 40 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r48 : L_ce1.param.rd 48 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r56 : L_ce1.param.rd 56 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r64 : L_ce1.param.rd 64 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r72 : L_ce1.param.rd 72 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r80 : L_ce1.param.rd 80 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r88 : L_ce1.param.rd 88 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r96 : L_ce1.param.rd 96 = some ⟨.w32, .int (32768)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r100 : L_ce1.param.rd 100 = some ⟨.w32, .int (32768)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r104 : L_ce1.param.rd 104 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r112 : L_ce1.param.rd 112 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r120 : L_ce1.param.rd 120 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r128 : L_ce1.param.rd 128 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r136 : L_ce1.param.rd 136 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r144 : L_ce1.param.rd 144 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r152 : L_ce1.param.rd 152 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r160 : L_ce1.param.rd 160 = some ⟨.w64, .int (1099511627776)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r176 : L_ce1.param.rd 176 = some ⟨.w32, .int (2)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r180 : L_ce1.param.rd 180 = some ⟨.w32, .int (65536)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r184 : L_ce1.param.rd 184 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r188 : L_ce1.param.rd 188 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r192 : L_ce1.param.rd 192 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r196 : L_ce1.param.rd 196 = some ⟨.w32, .int (65536)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r200 : L_ce1.param.rd 200 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r204 : L_ce1.param.rd 204 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r208 : L_ce1.param.rd 208 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r212 : L_ce1.param.rd 212 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r224 : L_ce1.param.rd 224 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r232 : L_ce1.param.rd 232 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r240 : L_ce1.param.rd 240 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r248 : L_ce1.param.rd 248 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r256 : L_ce1.param.rd 256 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r264 : L_ce1.param.rd 264 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r272 : L_ce1.param.rd 272 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r280 : L_ce1.param.rd 280 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r288 : L_ce1.param.rd 288 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r296 : L_ce1.param.rd 296 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r304 : L_ce1.param.rd 304 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r312 : L_ce1.param.rd 312 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r320 : L_ce1.param.rd 320 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r328 : L_ce1.param.rd 328 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r336 : L_ce1.param.rd 336 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r344 : L_ce1.param.rd 344 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r352 : L_ce1.param.rd 352 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r360 : L_ce1.param.rd 360 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r368 : L_ce1.param.rd 368 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r376 : L_ce1.param.rd 376 = some ⟨.w8, .int (255)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r388 : L_ce1.param.rd 388 = some ⟨.w32, .int (4294967295)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r392 : L_ce1.param.rd 392 = some ⟨.w32, .int (4294967295)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r432 : L_ce1.param.rd 432 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r440 : L_ce1.param.rd 440 = some ⟨.w8, .int (1)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r441 : L_ce1.param.rd 441 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r442 : L_ce1.param.rd 442 = some ⟨.w8, .int (1)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r444 : L_ce1.param.rd 444 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r464 : L_ce1.param.rd 464 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r465 : L_ce1.param.rd 465 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r168 : L_ce1.param.rd 168 = some ⟨.w64, .int 0⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r216 : MemRead.load L_ce1.param 216 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  have r220 : MemRead.load L_ce1.param 220 .w32 = some (.num .fp32 ((1 : ℝ) / Real.log 2 : ℝ)) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  have r372 : MemRead.load L_ce1.param 372 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  have r380 : MemRead.load L_ce1.param 380 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  have r384 : MemRead.load L_ce1.param 384 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  have r396 : MemRead.load L_ce1.param 396 .w32 = some (.num .fp32 0) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  refine ⟨rfl, rfl, by decide, by decide, by decide, fun p hp => ?_⟩
  rw [summary_eq] at hp
  simp only [summaryRec, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (mkp r240 (by decide) (by decide))
  · exact Or.inl (mkp r248 (by decide) (by decide))
  · exact Or.inl (mkp r180 (by decide) (by decide))
  · exact Or.inl (mkp r184 (by decide) (by decide))
  · exact Or.inl (mkp r264 (by decide) (by decide))
  · exact Or.inl (mkp r188 (by decide) (by decide))
  · exact Or.inl (mkp r344 (by decide) (by decide))
  · exact Or.inl (mkp r352 (by decide) (by decide))
  · exact Or.inl (mkp r360 (by decide) (by decide))
  · exact Or.inl (mkp r368 (by decide) (by decide))
  · exact Or.inl (mkp r0 (by decide) (by decide))
  · exact Or.inl (mkp r24 (by decide) (by decide))
  · exact Or.inl (mkp r72 (by decide) (by decide))
  · exact Or.inl (mkp r48 (by decide) (by decide))
  · exact Or.inl (mkp r8 (by decide) (by decide))
  · exact Or.inl (mkp r32 (by decide) (by decide))
  · exact Or.inl (mkp r56 (by decide) (by decide))
  · exact Or.inl (mkp r80 (by decide) (by decide))
  · exact Or.inl (mkp r104 (by decide) (by decide))
  · exact Or.inl (mkp r16 (by decide) (by decide))
  · exact Or.inl (mkp r40 (by decide) (by decide))
  · exact Or.inl (mkp r64 (by decide) (by decide))
  · exact Or.inl (mkp r88 (by decide) (by decide))
  · exact Or.inl (mkp r160 (by decide) (by decide))
  · exact Or.inl (mkp r464 (by decide) (by decide))
  · exact Or.inl (mkp r212 (by decide) (by decide))
  · exact Or.inl (mkp r96 (by decide) (by decide))
  · exact Or.inl (mkp r112 (by decide) (by decide))
  · exact Or.inl (mkp r136 (by decide) (by decide))
  · exact Or.inl (mkp r128 (by decide) (by decide))
  · exact Or.inl (mkp r144 (by decide) (by decide))
  · exact Or.inl (mkp r224 (by decide) (by decide))
  · exact Or.inl (mkp r280 (by decide) (by decide))
  · exact Or.inl (mkp r296 (by decide) (by decide))
  · exact Or.inl (mkp r312 (by decide) (by decide))
  · exact Or.inl (mkp r272 (by decide) (by decide))
  · exact Or.inl (mkp r288 (by decide) (by decide))
  · exact Or.inl (mkp r304 (by decide) (by decide))
  · exact Or.inl (mkp r320 (by decide) (by decide))
  · exact Or.inl (mkp r328 (by decide) (by decide))
  · exact Or.inl (mkp r208 (by decide) (by decide))
  · exact Or.inl (mkp r336 (by decide) (by decide))
  · exact Or.inl (mkp r232 (by decide) (by decide))
  · exact Or.inl (mkp r442 (by decide) (by decide))
  · exact Or.inl (mkp r465 (by decide) (by decide))
  · exact Or.inl (mkp r176 (by decide) (by decide))

set_option maxHeartbeats 16000000 in
private theorem pre_ce1 {M : Mem ℝ}
    (hM_bf : ∀ d : Nat, d < 128 → MemRead.load M (d * 2) .w16 = some (.num .bf16 0)) :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz_ce1) params binding L_ce1).pre st_ce1 in_ce1 M := by
  have r0 : L_ce1.param.rd 0 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r8 : L_ce1.param.rd 8 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r16 : L_ce1.param.rd 16 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r24 : L_ce1.param.rd 24 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r32 : L_ce1.param.rd 32 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r40 : L_ce1.param.rd 40 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r48 : L_ce1.param.rd 48 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r56 : L_ce1.param.rd 56 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r64 : L_ce1.param.rd 64 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r72 : L_ce1.param.rd 72 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r80 : L_ce1.param.rd 80 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r88 : L_ce1.param.rd 88 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r96 : L_ce1.param.rd 96 = some ⟨.w32, .int (32768)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r100 : L_ce1.param.rd 100 = some ⟨.w32, .int (32768)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r104 : L_ce1.param.rd 104 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r112 : L_ce1.param.rd 112 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r120 : L_ce1.param.rd 120 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r128 : L_ce1.param.rd 128 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r136 : L_ce1.param.rd 136 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r144 : L_ce1.param.rd 144 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r152 : L_ce1.param.rd 152 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r160 : L_ce1.param.rd 160 = some ⟨.w64, .int (1099511627776)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r176 : L_ce1.param.rd 176 = some ⟨.w32, .int (2)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r180 : L_ce1.param.rd 180 = some ⟨.w32, .int (65536)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r184 : L_ce1.param.rd 184 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r188 : L_ce1.param.rd 188 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r192 : L_ce1.param.rd 192 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r196 : L_ce1.param.rd 196 = some ⟨.w32, .int (65536)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r200 : L_ce1.param.rd 200 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r204 : L_ce1.param.rd 204 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r208 : L_ce1.param.rd 208 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r212 : L_ce1.param.rd 212 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r224 : L_ce1.param.rd 224 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r232 : L_ce1.param.rd 232 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r240 : L_ce1.param.rd 240 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r248 : L_ce1.param.rd 248 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r256 : L_ce1.param.rd 256 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r264 : L_ce1.param.rd 264 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r272 : L_ce1.param.rd 272 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r280 : L_ce1.param.rd 280 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r288 : L_ce1.param.rd 288 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r296 : L_ce1.param.rd 296 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r304 : L_ce1.param.rd 304 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r312 : L_ce1.param.rd 312 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r320 : L_ce1.param.rd 320 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r328 : L_ce1.param.rd 328 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r336 : L_ce1.param.rd 336 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r344 : L_ce1.param.rd 344 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r352 : L_ce1.param.rd 352 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r360 : L_ce1.param.rd 360 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r368 : L_ce1.param.rd 368 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r376 : L_ce1.param.rd 376 = some ⟨.w8, .int (255)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r388 : L_ce1.param.rd 388 = some ⟨.w32, .int (4294967295)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r392 : L_ce1.param.rd 392 = some ⟨.w32, .int (4294967295)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r432 : L_ce1.param.rd 432 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r440 : L_ce1.param.rd 440 = some ⟨.w8, .int (1)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r441 : L_ce1.param.rd 441 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r442 : L_ce1.param.rd 442 = some ⟨.w8, .int (1)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r444 : L_ce1.param.rd 444 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r464 : L_ce1.param.rd 464 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r465 : L_ce1.param.rd 465 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r168 : L_ce1.param.rd 168 = some ⟨.w64, .int 0⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
  have r216 : MemRead.load L_ce1.param 216 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  have r220 : MemRead.load L_ce1.param 220 .w32 = some (.num .fp32 ((1 : ℝ) / Real.log 2 : ℝ)) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  have r372 : MemRead.load L_ce1.param 372 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  have r380 : MemRead.load L_ce1.param 380 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  have r384 : MemRead.load L_ce1.param 384 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  have r396 : MemRead.load L_ce1.param 396 .w32 = some (.num .fp32 0) := load_of_rd_some (by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl)
  have i0 := (intAt?_of_rd_int r0).2
  have i8 := (intAt?_of_rd_int r8).2
  have i16 := (intAt?_of_rd_int r16).2
  have i24 := (intAt?_of_rd_int r24).2
  have i32 := (intAt?_of_rd_int r32).2
  have i40 := (intAt?_of_rd_int r40).2
  have i48 := (intAt?_of_rd_int r48).2
  have i56 := (intAt?_of_rd_int r56).2
  have i64 := (intAt?_of_rd_int r64).2
  have i72 := (intAt?_of_rd_int r72).2
  have i80 := (intAt?_of_rd_int r80).2
  have i88 := (intAt?_of_rd_int r88).2
  have i96 := (intAt?_of_rd_int r96).2
  have i100 := (intAt?_of_rd_int r100).2
  have i104 := (intAt?_of_rd_int r104).2
  have i112 := (intAt?_of_rd_int r112).2
  have i120 := (intAt?_of_rd_int r120).2
  have i128 := (intAt?_of_rd_int r128).2
  have i136 := (intAt?_of_rd_int r136).2
  have i144 := (intAt?_of_rd_int r144).2
  have i152 := (intAt?_of_rd_int r152).2
  have i160 := (intAt?_of_rd_int r160).2
  have i176 := (intAt?_of_rd_int r176).2
  have i180 := (intAt?_of_rd_int r180).2
  have i184 := (intAt?_of_rd_int r184).2
  have i188 := (intAt?_of_rd_int r188).2
  have i192 := (intAt?_of_rd_int r192).2
  have i196 := (intAt?_of_rd_int r196).2
  have i200 := (intAt?_of_rd_int r200).2
  have i204 := (intAt?_of_rd_int r204).2
  have i208 := (intAt?_of_rd_int r208).2
  have i212 := (intAt?_of_rd_int r212).2
  have i224 := (intAt?_of_rd_int r224).2
  have i232 := (intAt?_of_rd_int r232).2
  have i240 := (intAt?_of_rd_int r240).2
  have i248 := (intAt?_of_rd_int r248).2
  have i256 := (intAt?_of_rd_int r256).2
  have i264 := (intAt?_of_rd_int r264).2
  have i272 := (intAt?_of_rd_int r272).2
  have i280 := (intAt?_of_rd_int r280).2
  have i288 := (intAt?_of_rd_int r288).2
  have i296 := (intAt?_of_rd_int r296).2
  have i304 := (intAt?_of_rd_int r304).2
  have i312 := (intAt?_of_rd_int r312).2
  have i320 := (intAt?_of_rd_int r320).2
  have i328 := (intAt?_of_rd_int r328).2
  have i336 := (intAt?_of_rd_int r336).2
  have i344 := (intAt?_of_rd_int r344).2
  have i352 := (intAt?_of_rd_int r352).2
  have i360 := (intAt?_of_rd_int r360).2
  have i368 := (intAt?_of_rd_int r368).2
  have i376 := (intAt?_of_rd_int r376).2
  have i388 := (intAt?_of_rd_int r388).2
  have i392 := (intAt?_of_rd_int r392).2
  have i432 := (intAt?_of_rd_int r432).2
  have i440 := (intAt?_of_rd_int r440).2
  have i441 := (intAt?_of_rd_int r441).2
  have i442 := (intAt?_of_rd_int r442).2
  have i444 := (intAt?_of_rd_int r444).2
  have i464 := (intAt?_of_rd_int r464).2
  have i465 := (intAt?_of_rd_int r465).2
  have i168 := (intAt?_of_rd_int r168).2
  have hgx_ce1 : L_ce1.nctaid.x = 1024 := rfl
  have hgy_ce1 : L_ce1.nctaid.y = 2 := rfl
  have hgz_ce1 : L_ce1.nctaid.z = 32768 := rfl
  have hnt_ce1 : L_ce1.ntid = some ⟨128, 1, 1⟩ := rfl
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_kernel_spec, Spec.Lowering.lower, sz_ce1]
  rw [show decide (1 < 1) = false by decide]; dsimp only
  refine ⟨?_, ?_⟩
  · refine ⟨fun b => ⟨by dsimp [in_ce1]; decide +revert, by dsimp [in_ce1]; decide +revert, fun r hr => by dsimp [in_ce1] at hr; cases hr⟩,
      ⟨by decide, by decide⟩, fun _ _ _ _ => by simp [in_ce1, sigmaRange],
      fun _ _ _ _ => by simp [st_ce1, sigmaRange], fun _ _ _ _ => by simp [st_ce1, sigmaRange],
      fun _ _ _ _ => by simp [in_ce1, sigmaRange], fun _ _ _ _ => by simp [in_ce1, sigmaRange],
      ⟨by simp [in_ce1]; norm_num, by simp [in_ce1]⟩,
      ⟨by simp [in_ce1], by simp [in_ce1]⟩, Or.inl (by simp [in_ce1]),
      (fun _ ha => by dsimp [in_ce1] at ha; cases ha), (fun _ hr => by dsimp [in_ce1] at hr; cases hr), (fun _ hr => by dsimp [in_ce1] at hr; cases hr)⟩
  · refine forall_mem_cons_of (by
      intro ⟨b, i, h, d, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce1, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]
      have hld := hM_bf d.1 d.2; have h1 : ((d.1 : ℤ) * 2).toNat = d.1 * 2 := by omega
      simp [Spec.Lowering.read, show ¬ ((d.1 : ℤ) * 2 < 0) by omega, h1, hld, SrcType.decode]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, ⟨⟩⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, ⟨⟩⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce1, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, ⟨⟩⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce1, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, q, ⟨⟩⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce1, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce1, signedBits, Width.bits, SrcType.decode, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce1, signedBits, Width.bits, SrcType.decode, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce1, signedBits, Width.bits, SrcType.decode, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce1, signedBits, Width.bits, SrcType.decode, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, h, ⟨⟩⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce1, signedBits, Width.bits, Spec.Lowering.absent, Spec.Lowering.srcValue, Spec.Lowering.SrcValue.Same, Spec.HasSpecEntryType.specEntryType, Spec.SpecEntryType.lower, Spec.SpecEntryType.type, Option.entries, Option.bind, Option.isNone, Bool.and_true, ↓reduceDIte, Tensor, HasEntries.entriesOf, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, r, g, d, ⟨⟩⟩; exact Fin.elim0 r) ?_
    refine forall_mem_cons_of (by intro ⟨b, r, g, d, ⟨⟩⟩; exact Fin.elim0 r) ?_
    refine forall_mem_cons_of (by intro ⟨p, r, ⟨⟩⟩; exact Fin.elim0 p) ?_
    refine forall_mem_cons_of (by intro ⟨p, r, ⟨⟩⟩; exact Fin.elim0 p) ?_
    refine forall_mem_cons_of (by intro ⟨⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce1, signedBits, Width.bits, Spec.Lowering.absent, Spec.Lowering.srcValue, Spec.Lowering.SrcValue.Same, Spec.HasSpecEntryType.specEntryType, Spec.SpecEntryType.lower, Spec.SpecEntryType.type, Option.map, Option.bind, Option.isNone, Bool.and_true, ↓reduceDIte, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by
      intro ⟨b, p, g, d, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, st_ce1, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]
      have hld := hM_bf d.1 d.2; have h1 : ((d.1 : ℤ) * 2).toNat = d.1 * 2 := by omega
      simp [Spec.Lowering.read, show ¬ ((d.1 : ℤ) * 2 < 0) by omega, h1, hld, SrcType.decode]; try rfl) ?_
    refine forall_mem_cons_of (by
      intro ⟨b, p, g, d, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, st_ce1, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]
      have hld := hM_bf d.1 d.2; have h1 : ((d.1 : ℤ) * 2).toNat = d.1 * 2 := by omega
      simp [Spec.Lowering.read, show ¬ ((d.1 : ℤ) * 2 < 0) by omega, h1, hld, SrcType.decode]; try rfl) ?_
    repeat (refine forall_mem_cons_of (by
      try intro ⟨⟩
      try intro ⟨b, ⟨⟩⟩
      try intro ⟨b, q, ⟨⟩⟩
      try (fin_cases b)
      all_goals lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce1, st_ce1, Spec.trigger, signedBits, Width.bits, SrcType.decode, Spec.Transcendental.log, hgx_ce1, hgy_ce1, hgz_ce1, hnt_ce1, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]
      all_goals try rfl
      all_goals try norm_num) ?_)
    intro _ h; nomatch h

/-- Concrete counterexample disproof of `summary.WritesLand` (upstream Issue #3162). -/
theorem not_writes_land_issue3162 : ¬ summary.WritesLand (memSpec (𝕜 := ℝ)) := by
  intro hWL
  obtain ⟨M_ce, hM_fit, hM_bf⟩ := exists_M_ce1
  have hpre := pre_ce1 hM_bf
  have hw0_mem : summaryRec.writes[0]'(by decide) ∈ summary.writes := by rw [summary_eq]; exact List.getElem_mem _
  have hland := hWL L_ce1 M_ce sz_ce1 st_ce1 in_ce1 zeroCutVal launchFits_ce1 hM_fit (fun _ h => by cases h)
    hpre (summary.cutValSatisfies_of_nil rfl) _ hw0_mem
  have hgrid : InGrid L_ce1 summary.ntid ⟨0, 1, 0⟩ 0 := ⟨by decide, by decide, by decide, by rw [summary_ntid]; decide⟩
  have hF := launch_pre_facts launchFits_ce1 hM_fit hpre
  let env := cutIterEnv zeroCutVal L_ce1 ⟨0, 1, 0⟩ 0 none 0
  have he : EnvAgrees L_ce1 ⟨0, 1, 0⟩ 0 env := envAgrees_cutIterEnv zeroCutVal L_ce1 ⟨0, 1, 0⟩ 0 none 0
  have S := eval_spine hF ⟨1, by decide⟩ rfl he (by decide) (by decide) (by decide)
  have hgd : HoldsIn env M_ce (summaryRec.writes[0]'(by decide)).guard := by
    change HoldsIn env M_ce (SymTerm.app2 (Fn2.pbin PBin.and) t13 (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ge { basic := Basic.s, width := Width.w32 }) t16 t17)))
    have ht13 : evalInt env M_ce t13 = some 1 := by
      unfold t13
      have h12 : evalInt env M_ce t12 = some 1 := by simpa [sz_ce1] using S.ht12
      have htid := evalInt_tidOnly_of_all (M₀ := M_ce)
        (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.ne { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin IBin.and { basic := Basic.b, width := Width.w32 }) (SymTerm.var Var.tid) (SymTerm.const 3)) (SymTerm.const 0)))
        (fun u => if u % 4 = 0 then (1 : ℤ) else 0) rfl (by rfl) he.htid (by decide)
      simpa using evalInt_pbin_and h12 htid
    have ht16 := evalInt_tidOnly_of_all (M₀ := M_ce) t16 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid (by decide)
    have ht17 : evalInt env M_ce t17 = some 65536 := by
      have hp180 : paramInt L_ce1 180 .w32 = 65536 := by
        have r : L_ce1.param.rd 180 = some ⟨.w32, .int 65536⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
        simp [paramInt, Mem.intAt?, (intAt?_of_rd_int r).2]
      simpa [hp180] using S.ht17
    have hge := evalInt_setp_ge32 ht16 ht17 (by decide) (by decide)
    exact holdsIn_mk_evalInt_ite (evalInt_pbin_and ht13 (evalInt_pnot hge)) (by decide)
  unfold StructuralSummary.WriteEventLands at hland
  dsimp only [summaryRec] at hland
  obtain ⟨layout, hlay⟩ : ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz_ce1).Layout = some layout := ⟨_, rfl⟩
  obtain ⟨view, hvw, f_lay, hfl, idx, hidx, start, hstart, -, -, hcase⟩ := (hland ⟨0, 1, 0⟩ 0 hgrid).2 0 rfl hgd layout hlay
  rcases hcase with hin | ⟨hbuf, -⟩
  · obtain ⟨hins, hcell⟩ := hin 0 (by decide)
    obtain ⟨v_l, hv_l, fl_l, hfl_l, _, hev_l⟩ := eval_lse_out_view hF hlay
    have hvw' : layout.outputs[1]? = some view := hvw
    rw [hv_l] at hvw'; injection hvw' with hveq; subst hveq
    rw [hfl_l] at hfl; injection hfl with hfeq; subst hfeq
    have hidx_eq : idx = [1, 0, 0] := by
      have ht23 := evalInt_tidOnly_of_all (M₀ := M_ce) t23 (fun u => (((u / 32) * 16 : ℕ) : ℤ)) rfl (by rfl) he.htid (by decide)
      have ht24 := evalInt_tidOnly_of_all (M₀ := M_ce) t24 (fun u => (((u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid (by decide)
      have hidx3 : evalInt env M_ce _ = some 0 :=
        evalInt_of_evalMod64_eq (evalMod64_add (bas := .s) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_evalInt S.ht22) (eval64_of_evalInt ht23))) (eval64_of_evalInt ht24)) (by decide) (by decide) (by decide)
      have h0 := indicesAt_3_eq (v := 1) S.ht20 S.ht21 hidx3
      change ({ view := 1, indices := _ } : ViewElem).indicesAt env M_ce = some idx at hidx
      rw [h0] at hidx; exact (Option.some.inj hidx).symm
    subst hidx_eq
    obtain ⟨e, he_e⟩ := hins.exists_toInts
    obtain ⟨p, target, wt, hev_e, htw, _, hst_eq, _⟩ := hcell e he_e
    have hp_spec := hev_l e 1 0 0 (by simpa [bumpLast] using he_e)
    change eval binding params L_ce1 M_ce (v_l.shape.at v_l.var e + v_l.shape.at fl_l e) = _ at hev_e
    rw [hp_spec] at hev_e; injection hev_e with hpe; injection hpe with hp_eq ht_eq; subst hp_eq ht_eq
    have htw' : wt = .w32 := by injection (show some Width.w32 = some wt from htw) with h; exact h.symm
    subst htw'
    have hp160 : paramInt L_ce1 160 .w64 = 2 ^ 40 := by
      have r160 : L_ce1.param.rd 160 = some ⟨.w64, .int (2 ^ 40)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
      simp [paramInt, Mem.intAt?, (intAt?_of_rd_int r160).2]
    have hp180 : paramInt L_ce1 180 .w32 = 65536 := by
      have r180 : L_ce1.param.rd 180 = some ⟨.w32, .int 65536⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
      simp [paramInt, Mem.intAt?, (intAt?_of_rd_int r180).2]
    have hst_kern : evalInt env M_ce t19 = some ((2 ^ 40 - 2 ^ 31 * 4 : ℤ) % 2 ^ 64) := by
      have hp96 : evalInt env M_ce (.var (.param 96 .w32)) = some 32768 := by
        have r96 : L_ce1.param.rd 96 = some ⟨.w32, .int 32768⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
        exact evalInt_env_param he M_ce (load_of_rd_some r96)
      have hp180e : evalInt env M_ce (.var (.param 180 .w32)) = some 65536 := by
        have r180 : L_ce1.param.rd 180 = some ⟨.w32, .int 65536⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
        exact evalInt_env_param he M_ce (load_of_rd_some r180)
      have hp464e : evalInt env M_ce (.var (.param 464 .w8)) = some 0 := by
        have r464 : L_ce1.param.rd 464 = some ⟨.w8, .int 0⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
        exact evalInt_env_param he M_ce (load_of_rd_some r464)
      have hp160e : evalInt env M_ce (.var (.param 160 .w64)) = some (2 ^ 40) := by
        have r160 : L_ce1.param.rd 160 = some ⟨.w64, .int (2 ^ 40)⟩ := by dsimp only [L_ce1]; rw [rd_writeParams_lookup]; rfl
        exact evalInt_env_param he M_ce (load_of_rd_some r160)
      have ht18 : evalInt env M_ce t18 = some 32768 := by
        unfold t18; simpa using evalInt_madLo32_exact (bas := .s) hp96 he.hcy he.hcz (by decide) (by decide)
      have hmul : evalInt env M_ce (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t18 (.var (.param 180 .w32))) = some (2 ^ 31) := by
        simpa using evalInt_mulLo32_exact (bas := .s) ht18 hp180e (by decide) (by decide)
      have h464_0 : evalInt env M_ce (.app2 (.setp .ne ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) (.const 0)) = some 0 := by
        simpa using evalInt_cvt_u8_u16_ne0 hp464e (by decide) (by decide)
      have ht16 := evalInt_tidOnly_of_all (M₀ := M_ce) t16 (fun u => (((u / 32) * 16 + (u % 32) / 4 : ℕ) : ℤ)) rfl (by rfl) he.htid (by decide)
      have hc2 := evalInt_cvt_u32_u64 ht16 (by decide) (by decide)
      have hadd : ∀ u, evalInt env M_ce (.app2 (.ibin .add ⟨.s, .w32⟩) (.app3 .selp _ u _) t0) = some (2 ^ 31) := fun u => by
        simpa using evalInt_add32_exact (bas := .s) (evalInt_selp_zero (a := u) h464_0 hmul) S.ht0 (by decide) (by decide)
      have hcvt : ∀ u, Eval64 env M_ce (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app3 .selp _ u _) t0)) (-(2 ^ 31)) := fun u =>
        eval64_cvt_s32_signed (hadd u) (x := -(2 ^ 31)) (by decide) (by decide) (by decide)
      unfold t19
      exact (evalMod64_add (bas := .s) (eval64_of_evalInt hp160e)
        (eval64_of_mod (evalMod64_shl (bas := .b) 2 2 rfl (by decide)
          (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_evalInt hc2) (hcvt _)))))).trans
        (by apply congrArg (fun z => some (z % 2 ^ 64)); norm_num)
    change evalInt env M_ce t19 = some start at hstart
    rw [hst_kern] at hstart; injection hstart with hs_eq
    rw [← hs_eq, hp160, hp180] at hst_eq
    simp only [sz_ce1, Nat.cast_zero, zero_mul, sub_zero, add_zero, one_mul, mul_one] at hst_eq
    norm_num at hst_eq
  · have hnb := hasBuffer_false_of_output L_ce1 hlay hvw
    rw [hnb] at hbuf; exact Bool.noConfusion hbuf

private def sz_ce2 : Sizes :=
  { B := 1, Hk := 1, G := 1, D := 128, seqlen_q := fun _ => 64, Ln := 0, Cap := 256,
    Ro := 0, R2 := 0, Nsplit := 1, appends := false }

private noncomputable def L_ce2 : Launch ℝ where
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨128, 1, 1⟩
  param := writeParams [
  (0, ⟨.w64, .int (0)⟩),
  (8, ⟨.w64, .int (1099511627776)⟩),
  (16, ⟨.w64, .int (0)⟩),
  (24, ⟨.w64, .int (0)⟩),
  (32, ⟨.w64, .int (0)⟩),
  (40, ⟨.w64, .int (0)⟩),
  (48, ⟨.w64, .int (0)⟩),
  (56, ⟨.w64, .int (16777224)⟩),
  (64, ⟨.w64, .int (0)⟩),
  (72, ⟨.w64, .int (0)⟩),
  (80, ⟨.w64, .int (0)⟩),
  (88, ⟨.w64, .int (0)⟩),
  (96, ⟨.w32, .int (1)⟩),
  (100, ⟨.w32, .int (1)⟩),
  (104, ⟨.w32, .int (1)⟩),
  (112, ⟨.w64, .int (0)⟩),
  (120, ⟨.w64, .int (0)⟩),
  (128, ⟨.w64, .int (0)⟩),
  (136, ⟨.w64, .int (0)⟩),
  (144, ⟨.w64, .int (0)⟩),
  (152, ⟨.w64, .int (0)⟩),
  (160, ⟨.w64, .int (0)⟩),
  (176, ⟨.w32, .int (1)⟩),
  (180, ⟨.w32, .int (64)⟩),
  (184, ⟨.w32, .int (256)⟩),
  (188, ⟨.w32, .int (0)⟩),
  (192, ⟨.w32, .int (128)⟩),
  (196, ⟨.w32, .int (128)⟩),
  (200, ⟨.w32, .int (256)⟩),
  (204, ⟨.w32, .int (128)⟩),
  (208, ⟨.w32, .int (0)⟩),
  (212, ⟨.w32, .int (0)⟩),
  (224, ⟨.w64, .int (0)⟩),
  (232, ⟨.w64, .int (0)⟩),
  (240, ⟨.w64, .int (0)⟩),
  (248, ⟨.w64, .int (0)⟩),
  (256, ⟨.w64, .int (0)⟩),
  (264, ⟨.w64, .int (0)⟩),
  (272, ⟨.w64, .int (0)⟩),
  (280, ⟨.w64, .int (0)⟩),
  (288, ⟨.w64, .int (0)⟩),
  (296, ⟨.w64, .int (0)⟩),
  (304, ⟨.w64, .int (0)⟩),
  (312, ⟨.w64, .int (0)⟩),
  (320, ⟨.w64, .int (0)⟩),
  (328, ⟨.w64, .int (0)⟩),
  (336, ⟨.w64, .int (0)⟩),
  (344, ⟨.w64, .int (0)⟩),
  (352, ⟨.w64, .int (0)⟩),
  (360, ⟨.w64, .int (0)⟩),
  (368, ⟨.w32, .int (1)⟩),
  (376, ⟨.w8, .int (255)⟩),
  (388, ⟨.w32, .int (4294967295)⟩),
  (392, ⟨.w32, .int (4294967295)⟩),
  (432, ⟨.w64, .int (0)⟩),
  (440, ⟨.w8, .int (1)⟩),
  (441, ⟨.w8, .int (0)⟩),
  (442, ⟨.w8, .int (1)⟩),
  (444, ⟨.w32, .int (1)⟩),
  (464, ⟨.w8, .int (0)⟩),
  (465, ⟨.w8, .int (0)⟩),
  (216, ⟨.w32, .num .fp32 1⟩),
  (220, ⟨.w32, .num .fp32 ((1 : ℝ) / Real.log 2 : ℝ)⟩),
  (372, ⟨.w32, .num .fp32 1⟩),
  (380, ⟨.w32, .num .fp32 1⟩),
  (384, ⟨.w32, .num .fp32 1⟩),
  (396, ⟨.w32, .num .fp32 0⟩),
  (168, ⟨.w64, .int 0⟩)
  ]

private noncomputable def st_ce2 : (memSpec (𝕜 := ℝ)).State sz_ce2 :=
  { k := fun _ _ _ _ => 0, v := fun _ _ _ _ => 0 }

private noncomputable def in_ce2 : (memSpec (𝕜 := ℝ)).In sz_ce2 :=
  { q := fun _ _ _ _ => 0, cache_seqlens := fun _ => 256, leftpad_k := fun _ => 0,
    block_table := fun _ _ => 0, scale_softmax := 1, window_size_left := -1, window_size_right := -1,
    softcap := 0, alibi_slopes := none, knew := fun _ _ _ _ => 0, vnew := fun _ _ _ _ => 0,
    rotary := none, splitLen := 256 }

private noncomputable def writeKRows (m0 : Mem ℝ) : Nat → Mem ℝ
  | 0 => m0
  | p + 1 => writeRange (writeKRows m0 p) (2 ^ 40 + p * ((2 ^ 24 + 8) * 2)) 2 ⟨.w16, .num .bf16 0⟩ 128

private theorem exists_M_ce2 :
    ∃ M : Mem ℝ, MemIntFits M ∧
      (∀ d : Nat, d < 128 → MemRead.load M (d * 2) .w16 = some (.num .bf16 0)) ∧
      (∀ (p d : Nat), p < 256 → d < 128 →
        MemRead.load M (2 ^ 40 + (p * (2 ^ 24 + 8) + d) * 2) .w16 = some (.num .bf16 0)) := by
  let step : Nat := (2 ^ 24 + 8) * 2
  let m0 := writeRange Mem.empty 0 2 ⟨.w16, .num .bf16 0⟩ 128
  let M := writeKRows m0 256
  have hcases : ∀ n a, (writeKRows m0 n).rd a = some ⟨.w16, .num .bf16 0⟩ ∨ (writeKRows m0 n).rd a = m0.rd a := by
    intro n; induction n with
    | zero => intro a; exact Or.inr rfl
    | succ k ih =>
      intro a; dsimp only [writeKRows]
      rcases rd_writeRange_cases (writeKRows m0 k) (2 ^ 40 + k * step) 2 ⟨.w16, .num .bf16 0⟩ 128 a with h | h
      · exact Or.inl h
      · rw [h]; exact ih a
  have hhit_m0 : ∀ n d, d < 128 → (writeKRows m0 n).rd (d * 2) = some ⟨.w16, .num .bf16 0⟩ := by
    intro n d hd; rcases hcases n (d * 2) with h | h
    · exact h
    · rw [h]; simpa using rd_writeRange_hit Mem.empty 0 2 ⟨.w16, .num .bf16 0⟩ (by decide) 128 d hd
  have hhit_k : ∀ n p d, p < n → d < 128 → (writeKRows m0 n).rd (2 ^ 40 + (p * (2 ^ 24 + 8) + d) * 2) = some ⟨.w16, .num .bf16 0⟩ := by
    intro n; induction n with
    | zero => intro p _ hp; nomatch hp
    | succ k ih =>
      intro p d hp hd; dsimp only [writeKRows]
      by_cases hpk : p = k
      · subst hpk; have ha : 2 ^ 40 + (p * (2 ^ 24 + 8) + d) * 2 = (2 ^ 40 + p * step) + d * 2 := by dsimp only [step]; ring
        rw [ha]; exact rd_writeRange_hit _ _ 2 _ (by decide) 128 d hd
      · rcases rd_writeRange_cases (writeKRows m0 k) (2 ^ 40 + k * step) 2 ⟨.w16, .num .bf16 0⟩ 128 (2 ^ 40 + (p * (2 ^ 24 + 8) + d) * 2) with h | h
        · exact h
        · rw [h]; exact ih p d (by omega) hd
  refine ⟨M, ?_, fun d hd => load_of_rd_some (hhit_m0 256 d hd), fun p d hp hd => load_of_rd_some (hhit_k 256 p d hp hd)⟩
  apply memIntFits_of_rd_bf16_zero; intro a c hc
  rcases hcases 256 a with h | h
  · rw [h] at hc; exact Option.some.inj hc.symm
  · rw [h] at hc
    rcases rd_writeRange_cases Mem.empty 0 2 ⟨.w16, .num .bf16 0⟩ 128 a with h2 | h2
    · rw [h2] at hc; exact Option.some.inj hc.symm
    · rw [h2, Mem.rd_empty] at hc; nomatch hc

private theorem launchFits_ce2 : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_ce2 := by
  have mkp : ∀ {o : Nat} {w : Width} {z : ℤ}, L_ce2.param.rd o = some ⟨w, .int z⟩ → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits L_ce2 o w ∧ 0 ≤ paramInt L_ce2 o w ∧ paramInt L_ce2 o w < 2 ^ w.bits := by
    intro o w z hrd h0 h1
    have hload := load_of_rd_some hrd
    have hpf : ParamFits L_ce2 o w := by simp [ParamFits, MemRead.intAt?, hload]
    have hp : paramInt L_ce2 o w = z := by unfold paramInt; simp [Mem.intAt?, MemRead.intAt?, hload]
    rw [hp]; exact ⟨hpf, h0, h1⟩
  have r0 : L_ce2.param.rd 0 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r8 : L_ce2.param.rd 8 = some ⟨.w64, .int (1099511627776)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r16 : L_ce2.param.rd 16 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r24 : L_ce2.param.rd 24 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r32 : L_ce2.param.rd 32 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r40 : L_ce2.param.rd 40 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r48 : L_ce2.param.rd 48 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r56 : L_ce2.param.rd 56 = some ⟨.w64, .int (16777224)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r64 : L_ce2.param.rd 64 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r72 : L_ce2.param.rd 72 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r80 : L_ce2.param.rd 80 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r88 : L_ce2.param.rd 88 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r96 : L_ce2.param.rd 96 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r100 : L_ce2.param.rd 100 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r104 : L_ce2.param.rd 104 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r112 : L_ce2.param.rd 112 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r120 : L_ce2.param.rd 120 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r128 : L_ce2.param.rd 128 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r136 : L_ce2.param.rd 136 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r144 : L_ce2.param.rd 144 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r152 : L_ce2.param.rd 152 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r160 : L_ce2.param.rd 160 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r176 : L_ce2.param.rd 176 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r180 : L_ce2.param.rd 180 = some ⟨.w32, .int (64)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r184 : L_ce2.param.rd 184 = some ⟨.w32, .int (256)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r188 : L_ce2.param.rd 188 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r192 : L_ce2.param.rd 192 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r196 : L_ce2.param.rd 196 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r200 : L_ce2.param.rd 200 = some ⟨.w32, .int (256)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r204 : L_ce2.param.rd 204 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r208 : L_ce2.param.rd 208 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r212 : L_ce2.param.rd 212 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r224 : L_ce2.param.rd 224 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r232 : L_ce2.param.rd 232 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r240 : L_ce2.param.rd 240 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r248 : L_ce2.param.rd 248 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r256 : L_ce2.param.rd 256 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r264 : L_ce2.param.rd 264 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r272 : L_ce2.param.rd 272 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r280 : L_ce2.param.rd 280 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r288 : L_ce2.param.rd 288 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r296 : L_ce2.param.rd 296 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r304 : L_ce2.param.rd 304 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r312 : L_ce2.param.rd 312 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r320 : L_ce2.param.rd 320 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r328 : L_ce2.param.rd 328 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r336 : L_ce2.param.rd 336 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r344 : L_ce2.param.rd 344 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r352 : L_ce2.param.rd 352 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r360 : L_ce2.param.rd 360 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r368 : L_ce2.param.rd 368 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r376 : L_ce2.param.rd 376 = some ⟨.w8, .int (255)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r388 : L_ce2.param.rd 388 = some ⟨.w32, .int (4294967295)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r392 : L_ce2.param.rd 392 = some ⟨.w32, .int (4294967295)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r432 : L_ce2.param.rd 432 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r440 : L_ce2.param.rd 440 = some ⟨.w8, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r441 : L_ce2.param.rd 441 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r442 : L_ce2.param.rd 442 = some ⟨.w8, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r444 : L_ce2.param.rd 444 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r464 : L_ce2.param.rd 464 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r465 : L_ce2.param.rd 465 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r168 : L_ce2.param.rd 168 = some ⟨.w64, .int 0⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r216 : MemRead.load L_ce2.param 216 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  have r220 : MemRead.load L_ce2.param 220 .w32 = some (.num .fp32 ((1 : ℝ) / Real.log 2 : ℝ)) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  have r372 : MemRead.load L_ce2.param 372 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  have r380 : MemRead.load L_ce2.param 380 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  have r384 : MemRead.load L_ce2.param 384 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  have r396 : MemRead.load L_ce2.param 396 .w32 = some (.num .fp32 0) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  refine ⟨rfl, rfl, by decide, by decide, by decide, fun p hp => ?_⟩
  rw [summary_eq] at hp
  simp only [summaryRec, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (mkp r240 (by decide) (by decide))
  · exact Or.inl (mkp r248 (by decide) (by decide))
  · exact Or.inl (mkp r180 (by decide) (by decide))
  · exact Or.inl (mkp r184 (by decide) (by decide))
  · exact Or.inl (mkp r264 (by decide) (by decide))
  · exact Or.inl (mkp r188 (by decide) (by decide))
  · exact Or.inl (mkp r344 (by decide) (by decide))
  · exact Or.inl (mkp r352 (by decide) (by decide))
  · exact Or.inl (mkp r360 (by decide) (by decide))
  · exact Or.inl (mkp r368 (by decide) (by decide))
  · exact Or.inl (mkp r0 (by decide) (by decide))
  · exact Or.inl (mkp r24 (by decide) (by decide))
  · exact Or.inl (mkp r72 (by decide) (by decide))
  · exact Or.inl (mkp r48 (by decide) (by decide))
  · exact Or.inl (mkp r8 (by decide) (by decide))
  · exact Or.inl (mkp r32 (by decide) (by decide))
  · exact Or.inl (mkp r56 (by decide) (by decide))
  · exact Or.inl (mkp r80 (by decide) (by decide))
  · exact Or.inl (mkp r104 (by decide) (by decide))
  · exact Or.inl (mkp r16 (by decide) (by decide))
  · exact Or.inl (mkp r40 (by decide) (by decide))
  · exact Or.inl (mkp r64 (by decide) (by decide))
  · exact Or.inl (mkp r88 (by decide) (by decide))
  · exact Or.inl (mkp r160 (by decide) (by decide))
  · exact Or.inl (mkp r464 (by decide) (by decide))
  · exact Or.inl (mkp r212 (by decide) (by decide))
  · exact Or.inl (mkp r96 (by decide) (by decide))
  · exact Or.inl (mkp r112 (by decide) (by decide))
  · exact Or.inl (mkp r136 (by decide) (by decide))
  · exact Or.inl (mkp r128 (by decide) (by decide))
  · exact Or.inl (mkp r144 (by decide) (by decide))
  · exact Or.inl (mkp r224 (by decide) (by decide))
  · exact Or.inl (mkp r280 (by decide) (by decide))
  · exact Or.inl (mkp r296 (by decide) (by decide))
  · exact Or.inl (mkp r312 (by decide) (by decide))
  · exact Or.inl (mkp r272 (by decide) (by decide))
  · exact Or.inl (mkp r288 (by decide) (by decide))
  · exact Or.inl (mkp r304 (by decide) (by decide))
  · exact Or.inl (mkp r320 (by decide) (by decide))
  · exact Or.inl (mkp r328 (by decide) (by decide))
  · exact Or.inl (mkp r208 (by decide) (by decide))
  · exact Or.inl (mkp r336 (by decide) (by decide))
  · exact Or.inl (mkp r232 (by decide) (by decide))
  · exact Or.inl (mkp r442 (by decide) (by decide))
  · exact Or.inl (mkp r465 (by decide) (by decide))
  · exact Or.inl (mkp r176 (by decide) (by decide))

set_option maxHeartbeats 16000000 in
private theorem pre_ce2 {M : Mem ℝ}
    (hM_bf : ∀ d : Nat, d < 128 → MemRead.load M (d * 2) .w16 = some (.num .bf16 0))
    (hM_k : ∀ p d : Nat, p < 256 → d < 128 →
      MemRead.load M (2 ^ 40 + (p * (2 ^ 24 + 8) + d) * 2) .w16 = some (.num .bf16 0)) :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz_ce2) params binding L_ce2).pre st_ce2 in_ce2 M := by
  have r0 : L_ce2.param.rd 0 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r8 : L_ce2.param.rd 8 = some ⟨.w64, .int (1099511627776)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r16 : L_ce2.param.rd 16 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r24 : L_ce2.param.rd 24 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r32 : L_ce2.param.rd 32 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r40 : L_ce2.param.rd 40 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r48 : L_ce2.param.rd 48 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r56 : L_ce2.param.rd 56 = some ⟨.w64, .int (16777224)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r64 : L_ce2.param.rd 64 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r72 : L_ce2.param.rd 72 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r80 : L_ce2.param.rd 80 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r88 : L_ce2.param.rd 88 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r96 : L_ce2.param.rd 96 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r100 : L_ce2.param.rd 100 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r104 : L_ce2.param.rd 104 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r112 : L_ce2.param.rd 112 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r120 : L_ce2.param.rd 120 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r128 : L_ce2.param.rd 128 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r136 : L_ce2.param.rd 136 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r144 : L_ce2.param.rd 144 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r152 : L_ce2.param.rd 152 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r160 : L_ce2.param.rd 160 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r176 : L_ce2.param.rd 176 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r180 : L_ce2.param.rd 180 = some ⟨.w32, .int (64)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r184 : L_ce2.param.rd 184 = some ⟨.w32, .int (256)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r188 : L_ce2.param.rd 188 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r192 : L_ce2.param.rd 192 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r196 : L_ce2.param.rd 196 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r200 : L_ce2.param.rd 200 = some ⟨.w32, .int (256)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r204 : L_ce2.param.rd 204 = some ⟨.w32, .int (128)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r208 : L_ce2.param.rd 208 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r212 : L_ce2.param.rd 212 = some ⟨.w32, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r224 : L_ce2.param.rd 224 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r232 : L_ce2.param.rd 232 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r240 : L_ce2.param.rd 240 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r248 : L_ce2.param.rd 248 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r256 : L_ce2.param.rd 256 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r264 : L_ce2.param.rd 264 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r272 : L_ce2.param.rd 272 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r280 : L_ce2.param.rd 280 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r288 : L_ce2.param.rd 288 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r296 : L_ce2.param.rd 296 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r304 : L_ce2.param.rd 304 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r312 : L_ce2.param.rd 312 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r320 : L_ce2.param.rd 320 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r328 : L_ce2.param.rd 328 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r336 : L_ce2.param.rd 336 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r344 : L_ce2.param.rd 344 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r352 : L_ce2.param.rd 352 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r360 : L_ce2.param.rd 360 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r368 : L_ce2.param.rd 368 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r376 : L_ce2.param.rd 376 = some ⟨.w8, .int (255)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r388 : L_ce2.param.rd 388 = some ⟨.w32, .int (4294967295)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r392 : L_ce2.param.rd 392 = some ⟨.w32, .int (4294967295)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r432 : L_ce2.param.rd 432 = some ⟨.w64, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r440 : L_ce2.param.rd 440 = some ⟨.w8, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r441 : L_ce2.param.rd 441 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r442 : L_ce2.param.rd 442 = some ⟨.w8, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r444 : L_ce2.param.rd 444 = some ⟨.w32, .int (1)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r464 : L_ce2.param.rd 464 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r465 : L_ce2.param.rd 465 = some ⟨.w8, .int (0)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r168 : L_ce2.param.rd 168 = some ⟨.w64, .int 0⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
  have r216 : MemRead.load L_ce2.param 216 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  have r220 : MemRead.load L_ce2.param 220 .w32 = some (.num .fp32 ((1 : ℝ) / Real.log 2 : ℝ)) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  have r372 : MemRead.load L_ce2.param 372 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  have r380 : MemRead.load L_ce2.param 380 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  have r384 : MemRead.load L_ce2.param 384 .w32 = some (.num .fp32 1) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  have r396 : MemRead.load L_ce2.param 396 .w32 = some (.num .fp32 0) := load_of_rd_some (by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl)
  have i0 := (intAt?_of_rd_int r0).2
  have i8 := (intAt?_of_rd_int r8).2
  have i16 := (intAt?_of_rd_int r16).2
  have i24 := (intAt?_of_rd_int r24).2
  have i32 := (intAt?_of_rd_int r32).2
  have i40 := (intAt?_of_rd_int r40).2
  have i48 := (intAt?_of_rd_int r48).2
  have i56 := (intAt?_of_rd_int r56).2
  have i64 := (intAt?_of_rd_int r64).2
  have i72 := (intAt?_of_rd_int r72).2
  have i80 := (intAt?_of_rd_int r80).2
  have i88 := (intAt?_of_rd_int r88).2
  have i96 := (intAt?_of_rd_int r96).2
  have i100 := (intAt?_of_rd_int r100).2
  have i104 := (intAt?_of_rd_int r104).2
  have i112 := (intAt?_of_rd_int r112).2
  have i120 := (intAt?_of_rd_int r120).2
  have i128 := (intAt?_of_rd_int r128).2
  have i136 := (intAt?_of_rd_int r136).2
  have i144 := (intAt?_of_rd_int r144).2
  have i152 := (intAt?_of_rd_int r152).2
  have i160 := (intAt?_of_rd_int r160).2
  have i176 := (intAt?_of_rd_int r176).2
  have i180 := (intAt?_of_rd_int r180).2
  have i184 := (intAt?_of_rd_int r184).2
  have i188 := (intAt?_of_rd_int r188).2
  have i192 := (intAt?_of_rd_int r192).2
  have i196 := (intAt?_of_rd_int r196).2
  have i200 := (intAt?_of_rd_int r200).2
  have i204 := (intAt?_of_rd_int r204).2
  have i208 := (intAt?_of_rd_int r208).2
  have i212 := (intAt?_of_rd_int r212).2
  have i224 := (intAt?_of_rd_int r224).2
  have i232 := (intAt?_of_rd_int r232).2
  have i240 := (intAt?_of_rd_int r240).2
  have i248 := (intAt?_of_rd_int r248).2
  have i256 := (intAt?_of_rd_int r256).2
  have i264 := (intAt?_of_rd_int r264).2
  have i272 := (intAt?_of_rd_int r272).2
  have i280 := (intAt?_of_rd_int r280).2
  have i288 := (intAt?_of_rd_int r288).2
  have i296 := (intAt?_of_rd_int r296).2
  have i304 := (intAt?_of_rd_int r304).2
  have i312 := (intAt?_of_rd_int r312).2
  have i320 := (intAt?_of_rd_int r320).2
  have i328 := (intAt?_of_rd_int r328).2
  have i336 := (intAt?_of_rd_int r336).2
  have i344 := (intAt?_of_rd_int r344).2
  have i352 := (intAt?_of_rd_int r352).2
  have i360 := (intAt?_of_rd_int r360).2
  have i368 := (intAt?_of_rd_int r368).2
  have i376 := (intAt?_of_rd_int r376).2
  have i388 := (intAt?_of_rd_int r388).2
  have i392 := (intAt?_of_rd_int r392).2
  have i432 := (intAt?_of_rd_int r432).2
  have i440 := (intAt?_of_rd_int r440).2
  have i441 := (intAt?_of_rd_int r441).2
  have i442 := (intAt?_of_rd_int r442).2
  have i444 := (intAt?_of_rd_int r444).2
  have i464 := (intAt?_of_rd_int r464).2
  have i465 := (intAt?_of_rd_int r465).2
  have i168 := (intAt?_of_rd_int r168).2
  have hgx_ce2 : L_ce2.nctaid.x = 1 := rfl
  have hgy_ce2 : L_ce2.nctaid.y = 1 := rfl
  have hgz_ce2 : L_ce2.nctaid.z = 1 := rfl
  have hnt_ce2 : L_ce2.ntid = some ⟨128, 1, 1⟩ := rfl
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_kernel_spec, Spec.Lowering.lower, sz_ce2]
  rw [show decide (1 < 1) = false by decide]; dsimp only
  refine ⟨?_, ?_⟩
  · refine ⟨fun b => ⟨by dsimp [in_ce2]; decide +revert, by dsimp [in_ce2]; decide +revert, fun r hr => by dsimp [in_ce2] at hr; cases hr⟩,
      ⟨by decide, by decide⟩, fun _ _ _ _ => by simp [in_ce2, sigmaRange],
      fun _ _ _ _ => by simp [st_ce2, sigmaRange], fun _ _ _ _ => by simp [st_ce2, sigmaRange],
      fun _ _ _ _ => by simp [in_ce2, sigmaRange], fun _ _ _ _ => by simp [in_ce2, sigmaRange],
      ⟨by simp [in_ce2]; norm_num, by simp [in_ce2]⟩,
      ⟨by simp [in_ce2], by simp [in_ce2]⟩, Or.inl (by simp [in_ce2]),
      (fun _ ha => by dsimp [in_ce2] at ha; cases ha), (fun _ hr => by dsimp [in_ce2] at hr; cases hr), (fun _ hr => by dsimp [in_ce2] at hr; cases hr)⟩
  · refine forall_mem_cons_of (by
      intro ⟨b, i, h, d, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce2, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]
      have hld := hM_bf d.1 d.2; have h1 : ((d.1 : ℤ) * 2).toNat = d.1 * 2 := by omega
      simp [Spec.Lowering.read, show ¬ ((d.1 : ℤ) * 2 < 0) by omega, h1, hld, SrcType.decode]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, ⟨⟩⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, ⟨⟩⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce2, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, ⟨⟩⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce2, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, q, ⟨⟩⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce2, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce2, signedBits, Width.bits, SrcType.decode, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce2, signedBits, Width.bits, SrcType.decode, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce2, signedBits, Width.bits, SrcType.decode, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce2, signedBits, Width.bits, SrcType.decode, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, h, ⟨⟩⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce2, signedBits, Width.bits, Spec.Lowering.absent, Spec.Lowering.srcValue, Spec.Lowering.SrcValue.Same, Spec.HasSpecEntryType.specEntryType, Spec.SpecEntryType.lower, Spec.SpecEntryType.type, Option.entries, Option.bind, Option.isNone, Bool.and_true, ↓reduceDIte, Tensor, HasEntries.entriesOf, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by intro ⟨b, r, g, d, ⟨⟩⟩; exact Fin.elim0 r) ?_
    refine forall_mem_cons_of (by intro ⟨b, r, g, d, ⟨⟩⟩; exact Fin.elim0 r) ?_
    refine forall_mem_cons_of (by intro ⟨p, r, ⟨⟩⟩; exact Fin.elim0 p) ?_
    refine forall_mem_cons_of (by intro ⟨p, r, ⟨⟩⟩; exact Fin.elim0 p) ?_
    refine forall_mem_cons_of (by intro ⟨⟩; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce2, signedBits, Width.bits, Spec.Lowering.absent, Spec.Lowering.srcValue, Spec.Lowering.SrcValue.Same, Spec.HasSpecEntryType.specEntryType, Spec.SpecEntryType.lower, Spec.SpecEntryType.type, Option.map, Option.bind, Option.isNone, Bool.and_true, ↓reduceDIte, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]; try rfl) ?_
    refine forall_mem_cons_of (by
      intro ⟨b, p, g, d, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, st_ce2, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]
      have hld := hM_k p.1 d.1 p.2 d.2
      simp [Spec.Lowering.read, SrcType.decode]
      refine ⟨by omega, ?_⟩
      rw [show (1099511627776 + ((p.1 : ℤ) * 16777224 + (d.1 : ℤ)) * 2).toNat = 2 ^ 40 + (p.1 * (2 ^ 24 + 8) + d.1) * 2 by omega, hld]
      simp; rfl) ?_
    refine forall_mem_cons_of (by
      intro ⟨b, p, g, d, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, st_ce2, signedBits, Width.bits, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]
      have hld := hM_bf d.1 d.2; have h1 : ((d.1 : ℤ) * 2).toNat = d.1 * 2 := by omega
      simp [Spec.Lowering.read, show ¬ ((d.1 : ℤ) * 2 < 0) by omega, h1, hld, SrcType.decode]; try rfl) ?_
    repeat (refine forall_mem_cons_of (by
      try intro ⟨⟩
      try intro ⟨b, ⟨⟩⟩
      try intro ⟨b, q, ⟨⟩⟩
      try (fin_cases b)
      all_goals lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, in_ce2, st_ce2, Spec.trigger, signedBits, Width.bits, SrcType.decode, Spec.Transcendental.log, hgx_ce2, hgy_ce2, hgz_ce2, hnt_ce2, i0, i8, i16, i24, i32, i40, i48, i56, i64, i72, i80, i88, i96, i100, i104, i112, i120, i128, i136, i144, i152, i160, i176, i180, i184, i188, i192, i196, i200, i204, i208, i212, i224, i232, i240, i248, i256, i264, i272, i280, i288, i296, i304, i312, i320, i328, i336, i344, i352, i360, i368, i376, i388, i392, i432, i440, i441, i442, i444, i464, i465, i168, r216, r220, r372, r380, r384, r396]
      all_goals try rfl
      all_goals try norm_num) ?_)
    intro _ h; nomatch h

/-- Concrete counterexample disproof of `summary.ReadEventsLand` (upstream Issue #3096 on `sm100`). -/
theorem not_read_events_land_issue3096 : ¬ summary.ReadEventsLand (memSpec (𝕜 := ℝ)) := by
  intro hRL
  obtain ⟨M_ce, hM_fit, hM_bf, hM_k⟩ := exists_M_ce2
  have hpre := pre_ce2 hM_bf hM_k
  have hr46_mem : summaryRec.reads[46]'(by decide) ∈ summary.reads := by rw [summary_eq]; exact List.getElem_mem _
  have hland := hRL L_ce2 M_ce sz_ce2 st_ce2 in_ce2 zeroCutVal launchFits_ce2 hM_fit (fun _ h => by cases h)
    hpre (summary.cutValSatisfies_of_nil rfl) _ hr46_mem
  have hgrid : InGrid L_ce2 summary.ntid ⟨0, 0, 0⟩ 0 := ⟨by decide, by decide, by decide, by rw [summary_ntid]; decide⟩
  have hF := launch_pre_facts launchFits_ce2 hM_fit hpre
  let env := cutIterEnv zeroCutVal L_ce2 ⟨0, 0, 0⟩ 0 none 0
  have he : EnvAgrees L_ce2 ⟨0, 0, 0⟩ 0 env := envAgrees_cutIterEnv zeroCutVal L_ce2 ⟨0, 0, 0⟩ 0 none 0
  have S := eval_spine hF ⟨0, by decide⟩ rfl he (by decide) (by decide) (by decide)
  have hgd : HoldsIn env M_ce t183 := by
    unfold t183
    have h12 : evalInt env M_ce t12 = some 1 := by simpa [sz_ce2] using S.ht12
    have heq1 := evalInt_setp_s32 (c := .eq) S.ht10 (evalInt_const env M_ce 1)
    have hneq1 : evalInt env M_ce (SymTerm.app1 Fn1.pnot (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 }) t10 (SymTerm.const 1))) = some 1 := by
      have hp := evalInt_pnot heq1; simpa [sz_ce2, Cmp.eval, toSigned, Width.bits] using hp
    exact holdsIn_mk_evalInt_ite (evalInt_pbin_and h12 hneq1) (by decide)
  unfold StructuralSummary.ReadEventLands at hland
  dsimp only [summaryRec] at hland
  obtain ⟨layout, hlay⟩ : ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz_ce2).Layout = some layout := ⟨_, rfl⟩
  obtain ⟨view, hvw, f_lay, hfl, idx, hidx, start, hstart, -, hall⟩ := (hland ⟨0, 0, 0⟩ 0 hgrid).2 0 rfl hgd layout hlay
  obtain ⟨v_k, hv_k, fl_k, hfl_k, hsh_k, _, hev_k⟩ := eval_kv_in_view hF (s_st := st_ce2) (i_in := in_ce2) 15 (Or.inl rfl) hlay
  rw [hv_k] at hvw; injection hvw with hveq; subst hveq
  rw [hfl_k] at hfl; injection hfl with hfeq; subst hfeq
  have hidx_eq : idx = [0, 0, 0, 0] := by
    have hrow := eval_k_prev_row hF (by decide) he S (by simp [sz_ce2]) (dr_off := 0) (by decide) (t_dense := t201) rfl t202 rfl
    have ht36 := evalInt_tidOnly_of_all (M₀ := M_ce) t36 (fun u => (((u % 8) * 8 : ℕ) : ℤ)) rfl (by rfl) he.htid (by decide)
    have h0 := indicesAt_4_eq (v := 15) S.ht144 hrow S.ht152 ht36
    change ({ view := 15, indices := [t144, t202, t152, t36] } : ViewElem).indicesAt env M_ce = some idx at hidx
    rw [h0] at hidx; injection hidx with h1; simpa [sz_ce2] using h1.symm
  subst hidx_eq
  have hins : Spec.Shape.InShape v_k.shape (bumpLast [0, 0, 0, 0] 0) := by
    simp only [bumpLast, Nat.cast_zero, add_zero]; rw [hsh_k]; simp [sz_ce2]
  obtain ⟨e, he_e⟩ := hins.exists_toInts
  obtain ⟨p, target, wt, hev_e, htw, _, hst_eq, _⟩ := (hall 0 (by decide)).2 e he_e
  have hp_spec := hev_k e 0 0 0 0 (by simpa [bumpLast] using he_e)
  change eval binding params L_ce2 M_ce (v_k.shape.at v_k.var e + v_k.shape.at fl_k e) = _ at hev_e
  rw [hp_spec] at hev_e; injection hev_e with hpe; injection hpe with hp_eq ht_eq; subst hp_eq ht_eq
  have htw' : wt = .w16 := by injection (show some Width.w16 = some wt from htw) with h; exact h.symm
  subst htw'
  obtain ⟨hk_off, -, -, -, -⟩ := eval_kv_last_bases hF ⟨0, by decide⟩ rfl (by decide) he S (by decide)
  have hp8 : paramInt L_ce2 8 .w64 = 2 ^ 40 := by
    have r8 : L_ce2.param.rd 8 = some ⟨.w64, .int (2 ^ 40)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
    simp [paramInt, Mem.intAt?, (intAt?_of_rd_int r8).2]
  have hp352 : paramInt L_ce2 352 .w64 = 0 := by
    have r352 : L_ce2.param.rd 352 = some ⟨.w64, .int 0⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
    simp [paramInt, Mem.intAt?, (intAt?_of_rd_int r352).2]
  have hp344 : paramInt L_ce2 344 .w64 = 0 := by
    have r344 : L_ce2.param.rd 344 = some ⟨.w64, .int 0⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
    simp [paramInt, Mem.intAt?, (intAt?_of_rd_int r344).2]
  have hp32 : paramInt L_ce2 32 .w64 = 0 := by
    have r32 : L_ce2.param.rd 32 = some ⟨.w64, .int 0⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
    simp [paramInt, Mem.intAt?, (intAt?_of_rd_int r32).2]
  have hp56 : paramInt L_ce2 56 .w64 = 2 ^ 24 + 8 := by
    have r56 : L_ce2.param.rd 56 = some ⟨.w64, .int (2 ^ 24 + 8)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
    simp [paramInt, Mem.intAt?, (intAt?_of_rd_int r56).2]
  have hp80 : paramInt L_ce2 80 .w64 = 0 := by
    have r80 : L_ce2.param.rd 80 = some ⟨.w64, .int 0⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
    simp [paramInt, Mem.intAt?, (intAt?_of_rd_int r80).2]
  have ht193 : EvalMod64 env M_ce t193 (2 ^ 31 - 1024) := by
    have hp56e : evalInt env M_ce (.var (.param 56 .w64)) = some (2 ^ 24 + 8) := by
      have r56 : L_ce2.param.rd 56 = some ⟨.w64, .int (2 ^ 24 + 8)⟩ := by dsimp only [L_ce2]; rw [rd_writeParams_lookup]; rfl
      exact evalInt_env_param he M_ce (load_of_rd_some r56)
    have hsh := evalInt_shl64_lit (bas := .b) 39 39 rfl (by decide) hp56e
    have hneg := evalInt_neg_s64 hsh
    have hneg_v := evalVal_of_evalInt hneg
    have hc32 : SymTerm.evalVal env M_ce (.const 32) = some (.int 32) := rfl
    unfold t193; dsimp only [EvalMod64, evalInt]; rw [SymTerm.evalVal]
    simp only [Option.bind_eq_bind, hneg_v, hc32, Option.bind_some, fn2_evalVal_shr, Fn2.eval,
      ITy.read, Width.bits, ↓reduceIte, Int.emod_emod, Option.map_some, Option.some.injEq]
    decide
  have ht184_0 : evalInt env M_ce t184 = some 0 := by simpa [hp352] using S.ht184
  have ht194 : EvalMod64 env M_ce t194 (2 ^ 31 - 1024) := by unfold t194; exact evalMod64_selp_zero ht184_0 ht193
  have ht195 : EvalMod64 env M_ce t195 (2 * (2 ^ 31 - 1024)) := by
    unfold t195; exact (evalMod64_add (bas := .s) (eval64_of_mod ht194) (eval64_of_mod ht194)).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); norm_num)
  have ht142 : EvalMod64 env M_ce t142 (2 ^ 40 + 2 * (128 * (2 ^ 24 + 8))) := by
    unfold t142
    exact (evalMod64_add (bas := .s) (eval64_param he M_ce hF.hload_8) (eval64_of_mod (evalMod64_add (bas := .s) (eval64_of_mod hk_off) (eval64_of_mod hk_off)))).trans
      (by simp only [hp8, hp352, hp344, hp32, hp56, hp80, batchCacheIdx, sz_ce2, ↓reduceIte]
          apply congrArg (fun z => some (z % 2 ^ 64)); norm_num [signedBits, Width.bits])
  have ht196 : EvalMod64 env M_ce t196 ((2 ^ 40 + 2 ^ 33 : ℤ)) := by
    unfold t196; exact (evalMod64_add (bas := .s) (eval64_of_mod ht142) (eval64_of_mod ht195)).trans (by apply congrArg (fun z => some (z % 2 ^ 64)); norm_num)
  change evalInt env M_ce t196 = some start at hstart
  rw [ht196] at hstart; injection hstart with hs_eq
  rw [← hs_eq] at hst_eq
  simp only [hp8, hp352, hp344, hp32, hp56, hp80, batchCacheIdx, ↓reduceIte, Nat.cast_zero, zero_mul, sub_zero, add_zero] at hst_eq
  norm_num [signedBits, Width.bits] at hst_eq

end Counterexamples


/-! ## 11. Axiom Audit -/

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms output_places
#print axioms cuts_hold
#print axioms o_writes_land
#print axioms one_writer
#print axioms o_elements_written
#print axioms lse_elements_written
#print axioms elements_written
#print axioms writes_land_under_safe
#print axioms read_events_land_under_safe
#print axioms all_structural_under_safe
#print axioms not_writes_land_issue3162
#print axioms not_read_events_land_issue3096

end FA_2.flash_fwd_splitkv_kernel.sm100_d50681e4d7.Structural
