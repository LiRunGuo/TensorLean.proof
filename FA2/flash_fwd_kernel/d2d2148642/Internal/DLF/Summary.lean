import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_hdim128_bf16_sm80.sm90.flash_fwd_hdim128_bf16_sm80
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_2.flash_fwd_kernel.d2d2148642.DLF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0)
private def t1 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4)
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (t1)
private def t3 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t2) (SymTerm.const 4))) (SymTerm.app3 (Fn3.selp) (t0) (SymTerm.const 4294967295) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t2))))
private def t4 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)
private def t5 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 232 (Width.w64))) (SymTerm.const 0)
private def t6 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 442 (Width.w8)))) (SymTerm.const 0)
private def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 232 (Width.w64))) (t1)
private def t8 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t7)
private def t9 : SymTerm := SymTerm.app3 (Fn3.selp) (t5) (SymTerm.var (Var.param 184 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t6) (t8) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t7) (SymTerm.const 4))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t5) (t6)) (SymTerm.const 4294967295) (t8))))
private def t10 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (t1)))
private def t11 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t9) (t10)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 264 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.var (Var.param 188 (Width.w32))))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (t1))) (t10))
private def t12 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (t3) (t4))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 1)))
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 29))
private def t14 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 3)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t3) (t4)
private def t16 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t14) (t15)))
private def t17 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t13) (SymTerm.const 4294967288))) (SymTerm.const 3)
private def t18 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t17))) (SymTerm.var (Var.param 192 (Width.w32)))
private def t19 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (t18)
private def t20 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 0) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t21 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 64)) (SymTerm.var (Var.param 192 (Width.w32)))
private def t22 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (t21)
private def t23 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 16)
private def t25 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t24) (t15)))
private def t26 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t25) (t18)
private def t27 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 2) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t28 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t25) (t21)
private def t29 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 3) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t30 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 32)) (t15)))
private def t31 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t30) (t18)
private def t32 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t33 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t30) (t21)
private def t34 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 5) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t35 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 48)) (t15)))
private def t36 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t35) (t18)
private def t37 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 6) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t38 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t35) (t21)
private def t39 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 7) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t40 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 64)) (t15)))
private def t41 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (t18)
private def t42 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 8) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t43 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (t21)
private def t44 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 9) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t45 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 80)) (t15)))
private def t46 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t45) (t18)
private def t47 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 10) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t48 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t45) (t21)
private def t49 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 11) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 96)) (t15)))
private def t51 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (t18)
private def t52 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 12) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t53 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (t21)
private def t54 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 13) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t55 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 112)) (t15)))
private def t56 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t55) (t18)
private def t57 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 14) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t58 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t55) (t21)
private def t59 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 15) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 31)
private def t61 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t60) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t60) (SymTerm.const 31)) (SymTerm.const 27))) (SymTerm.const 5)
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t61) (SymTerm.const 4294967295)) (SymTerm.const 5))
private def t63 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t14) (t62)))
private def t64 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t63) (t18)
private def t65 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 16) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t66 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t63) (t21)
private def t67 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 17) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t68 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t24) (t62)))
private def t69 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t68) (t18)
private def t70 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 18) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t71 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t68) (t21)
private def t72 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 19) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t73 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t14) (t62))
private def t74 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t73) (t18)
private def t75 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 20) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t76 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t73) (t21)
private def t77 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 21) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t78 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t24) (t62))
private def t79 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t78) (t18)
private def t80 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 22) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t81 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t78) (t21)
private def t82 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 23) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t83 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 33)))
private def t84 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t83) (t18)
private def t85 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 24) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t86 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t83) (t21)
private def t87 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 25) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t88 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 26) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t89 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 27) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t61) (SymTerm.const 4294967294)
private def t91 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t90)
private def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t91)
private def t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t92) (SymTerm.const 1)
private def t94 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
private def t95 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t84) (t94)
private def t96 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t86) (t94)
private def t97 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 1) (SymTerm.var (Var.iter 0))
private def t98 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t90) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1))) (SymTerm.const (-1)))) (SymTerm.const 0)
private def t99 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t97) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t83) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t98) (t18)))
private def t100 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 36)
private def t101 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t97) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t83) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t98) (t21)))
private def t102 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t12) (t12)
private def t103 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t102) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))
private def t104 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 36)
private def t105 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t104) (SymTerm.const 28)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t106 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t104) (SymTerm.const 29)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t107 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t104) (SymTerm.const 30)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t108 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t104) (SymTerm.const 31)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t109 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t90) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1)))) (SymTerm.const 0)
private def t110 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t83) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t109) (t18))
private def t111 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t104) (SymTerm.const 32)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t112 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t83) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t109) (t21))
private def t113 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t104) (SymTerm.const 33)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t114 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t104) (SymTerm.const 34)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t115 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t104) (SymTerm.const 35)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))

def summary : DlfSummary :=
  { ntid := 128
    params := [(224, Width.w64), (232, Width.w64), (442, Width.w8), (240, Width.w64), (248, Width.w64), (180, Width.w32), (184, Width.w32), (264, Width.w64), (188, Width.w32), (192, Width.w32), (0, Width.w64), (24, Width.w64), (48, Width.w64), (72, Width.w64), (8, Width.w64), (56, Width.w64), (32, Width.w64), (80, Width.w64), (104, Width.w32), (16, Width.w64), (64, Width.w64), (40, Width.w64), (88, Width.w64), (112, Width.w64), (128, Width.w64), (136, Width.w64), (144, Width.w64), (160, Width.w64), (465, Width.w8), (464, Width.w8), (212, Width.w32), (176, Width.w32), (96, Width.w32)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
      items := [
        .op 195 393 (t19) (SyncOpSym.cpIssue (t20) (t20)) (SymTerm.const 0),
        .op 206 401 (t22) (SyncOpSym.cpIssue (t23) (t23)) (SymTerm.const 0),
        .op 223 414 (t26) (SyncOpSym.cpIssue (t27) (t27)) (SymTerm.const 0),
        .op 234 422 (t28) (SyncOpSym.cpIssue (t29) (t29)) (SymTerm.const 0),
        .op 251 435 (t31) (SyncOpSym.cpIssue (t32) (t32)) (SymTerm.const 0),
        .op 262 443 (t33) (SyncOpSym.cpIssue (t34) (t34)) (SymTerm.const 0),
        .op 279 456 (t36) (SyncOpSym.cpIssue (t37) (t37)) (SymTerm.const 0),
        .op 290 464 (t38) (SyncOpSym.cpIssue (t39) (t39)) (SymTerm.const 0),
        .op 307 477 (t41) (SyncOpSym.cpIssue (t42) (t42)) (SymTerm.const 0),
        .op 318 485 (t43) (SyncOpSym.cpIssue (t44) (t44)) (SymTerm.const 0),
        .op 335 498 (t46) (SyncOpSym.cpIssue (t47) (t47)) (SymTerm.const 0),
        .op 346 506 (t48) (SyncOpSym.cpIssue (t49) (t49)) (SymTerm.const 0),
        .op 363 519 (t51) (SyncOpSym.cpIssue (t52) (t52)) (SymTerm.const 0),
        .op 374 527 (t53) (SyncOpSym.cpIssue (t54) (t54)) (SymTerm.const 0),
        .op 391 540 (t56) (SyncOpSym.cpIssue (t57) (t57)) (SymTerm.const 0),
        .op 402 548 (t58) (SyncOpSym.cpIssue (t59) (t59)) (SymTerm.const 0),
        .op 421 563 (t64) (SyncOpSym.cpIssue (t65) (t65)) (SymTerm.const 0),
        .op 432 571 (t66) (SyncOpSym.cpIssue (t67) (t67)) (SymTerm.const 0),
        .op 446 581 (t69) (SyncOpSym.cpIssue (t70) (t70)) (SymTerm.const 0),
        .op 457 589 (t71) (SyncOpSym.cpIssue (t72) (t72)) (SymTerm.const 0),
        .op 463 594 (t19) (SyncOpSym.cpWait (t20)) (SymTerm.const 0),
        .op 463 594 (t22) (SyncOpSym.cpWait (t23)) (SymTerm.const 0),
        .op 463 594 (t26) (SyncOpSym.cpWait (t27)) (SymTerm.const 0),
        .op 463 594 (t28) (SyncOpSym.cpWait (t29)) (SymTerm.const 0),
        .op 463 594 (t31) (SyncOpSym.cpWait (t32)) (SymTerm.const 0),
        .op 463 594 (t33) (SyncOpSym.cpWait (t34)) (SymTerm.const 0),
        .op 463 594 (t36) (SyncOpSym.cpWait (t37)) (SymTerm.const 0),
        .op 463 594 (t38) (SyncOpSym.cpWait (t39)) (SymTerm.const 0),
        .op 463 594 (t41) (SyncOpSym.cpWait (t42)) (SymTerm.const 0),
        .op 463 594 (t43) (SyncOpSym.cpWait (t44)) (SymTerm.const 0),
        .op 463 594 (t46) (SyncOpSym.cpWait (t47)) (SymTerm.const 0),
        .op 463 594 (t48) (SyncOpSym.cpWait (t49)) (SymTerm.const 0),
        .op 463 594 (t51) (SyncOpSym.cpWait (t52)) (SymTerm.const 0),
        .op 463 594 (t53) (SyncOpSym.cpWait (t54)) (SymTerm.const 0),
        .op 463 594 (t56) (SyncOpSym.cpWait (t57)) (SymTerm.const 0),
        .op 463 594 (t58) (SyncOpSym.cpWait (t59)) (SymTerm.const 0),
        .op 463 594 (t64) (SyncOpSym.cpWait (t65)) (SymTerm.const 0),
        .op 463 594 (t66) (SyncOpSym.cpWait (t67)) (SymTerm.const 0),
        .op 463 594 (t69) (SyncOpSym.cpWait (t70)) (SymTerm.const 0),
        .op 463 594 (t71) (SyncOpSym.cpWait (t72)) (SymTerm.const 0),
        .op 464 10000 (t12) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 477 10604 (t74) (SyncOpSym.cpIssue (t75) (t75)) (SymTerm.const 0),
        .op 492 10612 (t76) (SyncOpSym.cpIssue (t77) (t77)) (SymTerm.const 0),
        .op 508 10626 (t79) (SyncOpSym.cpIssue (t80) (t80)) (SymTerm.const 0),
        .op 523 10634 (t81) (SyncOpSym.cpIssue (t82) (t82)) (SymTerm.const 0),
        .op 743 10856 (t74) (SyncOpSym.cpWait (t75)) (SymTerm.const 0),
        .op 743 10856 (t76) (SyncOpSym.cpWait (t77)) (SymTerm.const 0),
        .op 743 10856 (t79) (SyncOpSym.cpWait (t80)) (SymTerm.const 0),
        .op 743 10856 (t81) (SyncOpSym.cpWait (t82)) (SymTerm.const 0),
        .op 744 20000 (t12) (SyncOpSym.barSync 0 (none)) (t12),
        .op 764 20874 (t84) (SyncOpSym.cpIssue (t85) (t85)) (SymTerm.const 0),
        .op 775 20882 (t86) (SyncOpSym.cpIssue (t87) (t87)) (SymTerm.const 0),
        .op 785 20889 (t84) (SyncOpSym.cpIssue (t88) (t88)) (SymTerm.const 0),
        .op 795 20896 (t86) (SyncOpSym.cpIssue (t89) (t89)) (SymTerm.const 0),
        .op 833 30000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 838 40000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 842 50000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 846 60000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 850 70000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 854 80000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 858 90000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 862 100000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .loop 0 1123 110000 (t83) (t93) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t91) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t92))) (SymTerm.const (-2147483648))) [
          .op 1125 1224 (t95) (SyncOpSym.cpWait (t85)) (SymTerm.const 0),
          .op 1125 1224 (t96) (SyncOpSym.cpWait (t87)) (SymTerm.const 0),
          .op 1125 1224 (t95) (SyncOpSym.cpWait (t88)) (SymTerm.const 0),
          .op 1125 1224 (t96) (SyncOpSym.cpWait (t89)) (SymTerm.const 0),
          .op 1125 1224 (t99) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 32)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1125 1224 (t101) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 33)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1125 1224 (t99) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 34)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1125 1224 (t101) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 35)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1126 10000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (t103),
          .op 1135 11232 (t84) (SyncOpSym.cpIssue (t105) (t105)) (SymTerm.const 0),
          .op 1146 11240 (t86) (SyncOpSym.cpIssue (t106) (t106)) (SymTerm.const 0),
          .op 1157 11248 (t84) (SyncOpSym.cpIssue (t107) (t107)) (SymTerm.const 0),
          .op 1167 11255 (t86) (SyncOpSym.cpIssue (t108) (t108)) (SymTerm.const 0),
          .op 1272 11359 (t84) (SyncOpSym.cpWait (t105)) (SymTerm.const 0),
          .op 1272 11359 (t86) (SyncOpSym.cpWait (t106)) (SymTerm.const 0),
          .op 1272 11359 (t84) (SyncOpSym.cpWait (t107)) (SymTerm.const 0),
          .op 1272 11359 (t86) (SyncOpSym.cpWait (t108)) (SymTerm.const 0),
          .op 1273 20000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t103) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t83) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0)))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t93)))),
          .op 1286 21369 (t110) (SyncOpSym.cpIssue (t111) (t111)) (SymTerm.const 0),
          .op 1296 21376 (t112) (SyncOpSym.cpIssue (t113) (t113)) (SymTerm.const 0),
          .op 1306 21383 (t110) (SyncOpSym.cpIssue (t114) (t114)) (SymTerm.const 0),
          .op 1316 21390 (t112) (SyncOpSym.cpIssue (t115) (t115)) (SymTerm.const 0),
          .op 1361 30000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1366 40000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1370 50000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1374 60000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1378 70000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1382 80000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1386 90000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1390 100000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0)
        ],
        .op 1781 120000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1785 130000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1789 140000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1793 150000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1797 160000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1801 170000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1805 180000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1809 190000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 2203 200000 (t12) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t102) (SymTerm.app3 (Fn3.selp) (t83) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t93) (t93)) (SymTerm.const 0)))
      ] }
  ]
    objects := []
    cutLines := []
    cutFacts := []
    hasDynamicObjects := true }

end FA_2.flash_fwd_kernel.d2d2148642.DLF
