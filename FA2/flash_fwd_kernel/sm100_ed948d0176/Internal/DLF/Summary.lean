import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_hdim128_bf16_sm80.sm100.flash_fwd_hdim128_bf16_sm80
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_2.flash_fwd_kernel.sm100_ed948d0176.DLF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4))
private def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t0) (SymTerm.const 4))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 4294967295) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t0)))
private def t2 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0)) (t1) (SymTerm.var (Var.param 180 (Width.w32)))
private def t3 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)
private def t4 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 442 (Width.w8)))) (SymTerm.const 0)
private def t5 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))) (SymTerm.const 2)
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 232 (Width.w64))) (t5)
private def t7 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t6)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t6) (SymTerm.const 4))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 232 (Width.w64))) (SymTerm.const 0)) (t4)) (SymTerm.const 4294967295) (t7))
private def t9 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (t5)))
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 232 (Width.w64))) (SymTerm.const 0)) (SymTerm.app3 (Fn3.selp) (t4) (t7) (t8)) (SymTerm.var (Var.param 184 (Width.w32)))) (t9)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 264 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.var (Var.param 188 (Width.w32))))
private def t11 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (SymTerm.const 0)) (t10) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (t5))) (t9))
private def t12 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (t2) (t3))) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 0))
private def t13 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t2) (t3)
private def t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t13) (t14)))
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)) (SymTerm.const 56)
private def t17 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t16))) (SymTerm.var (Var.param 192 (Width.w32))))
private def t18 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t17)
private def t19 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 0) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t20 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t16) (SymTerm.const 64)) (SymTerm.var (Var.param 192 (Width.w32))))
private def t21 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t20)
private def t22 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 16)
private def t24 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t23) (t14)))
private def t25 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t24) (t17)
private def t26 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 2) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t27 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t24) (t20)
private def t28 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 3) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t29 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 32)) (t14)))
private def t30 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t29) (t17)
private def t31 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t32 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t29) (t20)
private def t33 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 5) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t34 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 48)) (t14)))
private def t35 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t34) (t17)
private def t36 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 6) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t37 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t34) (t20)
private def t38 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 7) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t39 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 64)) (t14)))
private def t40 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t39) (t17)
private def t41 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 8) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t42 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t39) (t20)
private def t43 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 9) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 80)) (t14)))
private def t45 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (t17)
private def t46 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 10) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t47 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (t20)
private def t48 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 11) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t49 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 96)) (t14)))
private def t50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t49) (t17)
private def t51 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 12) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t52 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t49) (t20)
private def t53 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 13) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t54 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 112)) (t14)))
private def t55 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t54) (t17)
private def t56 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 14) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t57 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t54) (t20)
private def t58 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 15) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 31)
private def t60 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t59) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t59) (SymTerm.const 31)) (SymTerm.const 27))) (SymTerm.const 5)
private def t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t60) (SymTerm.const 4294967295)) (SymTerm.const 5))
private def t62 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t13) (t61)))
private def t63 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t62) (t17)
private def t64 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 16) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t65 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t62) (t20)
private def t66 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 17) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t67 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t23) (t61)))
private def t68 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t67) (t17)
private def t69 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 18) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t70 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t67) (t20)
private def t71 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 19) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t72 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 20) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t73 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 21) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t74 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t23) (t61))
private def t75 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t74) (t17)
private def t76 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 22) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t77 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t74) (t20)
private def t78 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 23) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t79 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t11) (SymTerm.const 33)))
private def t80 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (t17)
private def t81 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 24) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t82 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (t20)
private def t83 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 25) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t84 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 26) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t85 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 27) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t60) (SymTerm.const 4294967294)
private def t87 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t86)
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t87)
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t88) (SymTerm.const 1)
private def t90 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
private def t91 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t80) (t90)
private def t92 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t82) (t90)
private def t93 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 1) (SymTerm.var (Var.iter 0))
private def t94 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t86) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1))) (SymTerm.const (-1)))) (SymTerm.const 0))
private def t95 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t93) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (t17)))
private def t96 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 36)
private def t97 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t93) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (t20)))
private def t98 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t12) (t12)
private def t99 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t98) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))
private def t100 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 36)
private def t101 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 28)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t102 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 29)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t103 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 30)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t104 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 31)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t105 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t86) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1)))) (SymTerm.const 0))
private def t106 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t105) (t17))
private def t107 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 32)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t108 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t105) (t20))
private def t109 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 33)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t110 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 34)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t111 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t100) (SymTerm.const 35)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))

def summary : DlfSummary :=
  { ntid := 128
    params := [(224, Width.w64), (232, Width.w64), (442, Width.w8), (240, Width.w64), (248, Width.w64), (180, Width.w32), (184, Width.w32), (264, Width.w64), (188, Width.w32), (192, Width.w32), (0, Width.w64), (48, Width.w64), (24, Width.w64), (72, Width.w64), (8, Width.w64), (56, Width.w64), (32, Width.w64), (80, Width.w64), (104, Width.w32), (16, Width.w64), (64, Width.w64), (40, Width.w64), (88, Width.w64), (160, Width.w64), (464, Width.w8), (465, Width.w8), (212, Width.w32), (176, Width.w32), (96, Width.w32), (112, Width.w64), (136, Width.w64), (128, Width.w64), (144, Width.w64)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
      items := [
        .op 454 158 (t18) (SyncOpSym.cpIssue (t19) (t19)) (SymTerm.const 0),
        .op 462 164 (t21) (SyncOpSym.cpIssue (t22) (t22)) (SymTerm.const 0),
        .op 481 180 (t25) (SyncOpSym.cpIssue (t26) (t26)) (SymTerm.const 0),
        .op 489 186 (t27) (SyncOpSym.cpIssue (t28) (t28)) (SymTerm.const 0),
        .op 508 202 (t30) (SyncOpSym.cpIssue (t31) (t31)) (SymTerm.const 0),
        .op 516 208 (t32) (SyncOpSym.cpIssue (t33) (t33)) (SymTerm.const 0),
        .op 535 224 (t35) (SyncOpSym.cpIssue (t36) (t36)) (SymTerm.const 0),
        .op 543 230 (t37) (SyncOpSym.cpIssue (t38) (t38)) (SymTerm.const 0),
        .op 562 246 (t40) (SyncOpSym.cpIssue (t41) (t41)) (SymTerm.const 0),
        .op 570 252 (t42) (SyncOpSym.cpIssue (t43) (t43)) (SymTerm.const 0),
        .op 589 268 (t45) (SyncOpSym.cpIssue (t46) (t46)) (SymTerm.const 0),
        .op 597 274 (t47) (SyncOpSym.cpIssue (t48) (t48)) (SymTerm.const 0),
        .op 616 290 (t50) (SyncOpSym.cpIssue (t51) (t51)) (SymTerm.const 0),
        .op 624 296 (t52) (SyncOpSym.cpIssue (t53) (t53)) (SymTerm.const 0),
        .op 643 312 (t55) (SyncOpSym.cpIssue (t56) (t56)) (SymTerm.const 0),
        .op 651 318 (t57) (SyncOpSym.cpIssue (t58) (t58)) (SymTerm.const 0),
        .op 672 336 (t63) (SyncOpSym.cpIssue (t64) (t64)) (SymTerm.const 0),
        .op 680 342 (t65) (SyncOpSym.cpIssue (t66) (t66)) (SymTerm.const 0),
        .op 697 356 (t68) (SyncOpSym.cpIssue (t69) (t69)) (SymTerm.const 0),
        .op 705 362 (t70) (SyncOpSym.cpIssue (t71) (t71)) (SymTerm.const 0),
        .op 711 365 (t18) (SyncOpSym.cpWait (t19)) (SymTerm.const 0),
        .op 711 365 (t21) (SyncOpSym.cpWait (t22)) (SymTerm.const 0),
        .op 711 365 (t25) (SyncOpSym.cpWait (t26)) (SymTerm.const 0),
        .op 711 365 (t27) (SyncOpSym.cpWait (t28)) (SymTerm.const 0),
        .op 711 365 (t30) (SyncOpSym.cpWait (t31)) (SymTerm.const 0),
        .op 711 365 (t32) (SyncOpSym.cpWait (t33)) (SymTerm.const 0),
        .op 711 365 (t35) (SyncOpSym.cpWait (t36)) (SymTerm.const 0),
        .op 711 365 (t37) (SyncOpSym.cpWait (t38)) (SymTerm.const 0),
        .op 711 365 (t40) (SyncOpSym.cpWait (t41)) (SymTerm.const 0),
        .op 711 365 (t42) (SyncOpSym.cpWait (t43)) (SymTerm.const 0),
        .op 711 365 (t45) (SyncOpSym.cpWait (t46)) (SymTerm.const 0),
        .op 711 365 (t47) (SyncOpSym.cpWait (t48)) (SymTerm.const 0),
        .op 711 365 (t50) (SyncOpSym.cpWait (t51)) (SymTerm.const 0),
        .op 711 365 (t52) (SyncOpSym.cpWait (t53)) (SymTerm.const 0),
        .op 711 365 (t55) (SyncOpSym.cpWait (t56)) (SymTerm.const 0),
        .op 711 365 (t57) (SyncOpSym.cpWait (t58)) (SymTerm.const 0),
        .op 711 365 (t63) (SyncOpSym.cpWait (t64)) (SymTerm.const 0),
        .op 711 365 (t65) (SyncOpSym.cpWait (t66)) (SymTerm.const 0),
        .op 711 365 (t68) (SyncOpSym.cpWait (t69)) (SymTerm.const 0),
        .op 711 365 (t70) (SyncOpSym.cpWait (t71)) (SymTerm.const 0),
        .op 712 10000 (t12) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 725 10382 (t63) (SyncOpSym.cpIssue (t72) (t72)) (SymTerm.const 0),
        .op 733 10388 (t65) (SyncOpSym.cpIssue (t73) (t73)) (SymTerm.const 0),
        .op 754 10398 (t75) (SyncOpSym.cpIssue (t76) (t76)) (SymTerm.const 0),
        .op 762 10404 (t77) (SyncOpSym.cpIssue (t78) (t78)) (SymTerm.const 0),
        .op 957 10599 (t63) (SyncOpSym.cpWait (t72)) (SymTerm.const 0),
        .op 957 10599 (t65) (SyncOpSym.cpWait (t73)) (SymTerm.const 0),
        .op 957 10599 (t75) (SyncOpSym.cpWait (t76)) (SymTerm.const 0),
        .op 957 10599 (t77) (SyncOpSym.cpWait (t78)) (SymTerm.const 0),
        .op 958 20000 (t12) (SyncOpSym.barSync 0 (none)) (t12),
        .op 971 20613 (t80) (SyncOpSym.cpIssue (t81) (t81)) (SymTerm.const 0),
        .op 979 20619 (t82) (SyncOpSym.cpIssue (t83) (t83)) (SymTerm.const 0),
        .op 989 20627 (t80) (SyncOpSym.cpIssue (t84) (t84)) (SymTerm.const 0),
        .op 997 20633 (t82) (SyncOpSym.cpIssue (t85) (t85)) (SymTerm.const 0),
        .op 1045 30000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1049 40000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1053 50000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1057 60000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1061 70000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1065 80000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1069 90000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1073 100000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .loop 0 1353 110000 (t79) (t89) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t88))) (SymTerm.const (-2147483648))) [
          .op 1355 987 (t91) (SyncOpSym.cpWait (t81)) (SymTerm.const 0),
          .op 1355 987 (t92) (SyncOpSym.cpWait (t83)) (SymTerm.const 0),
          .op 1355 987 (t91) (SyncOpSym.cpWait (t84)) (SymTerm.const 0),
          .op 1355 987 (t92) (SyncOpSym.cpWait (t85)) (SymTerm.const 0),
          .op 1355 987 (t95) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t96) (SymTerm.const 32)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1355 987 (t97) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t96) (SymTerm.const 33)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1355 987 (t95) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t96) (SymTerm.const 34)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1355 987 (t97) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t96) (SymTerm.const 35)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1356 10000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (t99),
          .op 1364 10997 (t80) (SyncOpSym.cpIssue (t101) (t101)) (SymTerm.const 0),
          .op 1372 11003 (t82) (SyncOpSym.cpIssue (t102) (t102)) (SymTerm.const 0),
          .op 1383 11012 (t80) (SyncOpSym.cpIssue (t103) (t103)) (SymTerm.const 0),
          .op 1390 11017 (t82) (SyncOpSym.cpIssue (t104) (t104)) (SymTerm.const 0),
          .op 1526 11150 (t80) (SyncOpSym.cpWait (t101)) (SymTerm.const 0),
          .op 1526 11150 (t82) (SyncOpSym.cpWait (t102)) (SymTerm.const 0),
          .op 1526 11150 (t80) (SyncOpSym.cpWait (t103)) (SymTerm.const 0),
          .op 1526 11150 (t82) (SyncOpSym.cpWait (t104)) (SymTerm.const 0),
          .op 1527 20000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t99) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0)))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t89)))),
          .op 1543 21167 (t106) (SyncOpSym.cpIssue (t107) (t107)) (SymTerm.const 0),
          .op 1559 21181 (t108) (SyncOpSym.cpIssue (t109) (t109)) (SymTerm.const 0),
          .op 1578 21198 (t106) (SyncOpSym.cpIssue (t110) (t110)) (SymTerm.const 0),
          .op 1596 21214 (t108) (SyncOpSym.cpIssue (t111) (t111)) (SymTerm.const 0),
          .op 1648 30000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1652 40000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1656 50000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1660 60000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1664 70000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1668 80000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1672 90000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1676 100000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0)
        ],
        .op 2065 120000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 2069 130000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 2073 140000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 2077 150000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 2081 160000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 2085 170000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 2089 180000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 2093 190000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 2481 200000 (t12) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t98) (SymTerm.app3 (Fn3.selp) (t79) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t89) (t89)) (SymTerm.const 0)))
      ] }
  ]
    objects := []
    cutLines := []
    cutFacts := []
    hasDynamicObjects := true }

end FA_2.flash_fwd_kernel.sm100_ed948d0176.DLF
