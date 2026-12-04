import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_hdim128_bf16_sm80.sm90.flash_fwd_hdim128_bf16_sm80
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_2.flash_fwd_kernel.e222ebdbde.DLF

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
private def t13 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 29))) (SymTerm.const 3)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t3) (t4)
private def t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t13) (t14)))
private def t16 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 0) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t17 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 16)
private def t19 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t18) (t14)))
private def t20 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 2) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t21 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 3) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t22 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 32)) (t14)))
private def t23 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t24 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 5) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t25 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 48)) (t14)))
private def t26 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 6) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t27 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 7) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t28 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 64)) (t14)))
private def t29 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 8) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t30 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 9) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t31 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 80)) (t14)))
private def t32 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 10) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t33 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 11) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t34 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 96)) (t14)))
private def t35 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 12) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t36 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 13) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t37 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 112)) (t14)))
private def t38 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 14) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t39 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 15) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 31)
private def t41 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 31)) (SymTerm.const 27))) (SymTerm.const 5)
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.const 4294967295)) (SymTerm.const 5))
private def t43 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t13) (t42)))
private def t44 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 16) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t45 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 17) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t46 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t18) (t42)))
private def t47 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 18) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t48 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 19) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t49 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t13) (t42))
private def t50 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 20) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t51 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 21) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t52 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t18) (t42))
private def t53 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 22) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t54 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 23) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t55 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 33)))
private def t56 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 24) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t57 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 25) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t58 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 26) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t59 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 27) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.const 4294967294)
private def t61 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t60)
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t61)
private def t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t62) (SymTerm.const 1)
private def t64 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t55) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0))
private def t65 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t55) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t60) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1))) (SymTerm.const (-1)))) (SymTerm.const 0))
private def t66 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 1) (SymTerm.var (Var.iter 0))) (t65)
private def t67 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 36)
private def t68 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t12) (t12)
private def t69 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t68) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))
private def t70 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 36)
private def t71 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.const 28)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t72 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.const 29)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t73 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.const 30)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t74 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.const 31)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t75 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t55) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t60) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1)))) (SymTerm.const 0))
private def t76 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.const 32)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t77 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.const 33)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t78 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.const 34)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t79 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.const 35)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))

def summary : DlfSummary :=
  { ntid := 128
    params := [(224, Width.w64), (232, Width.w64), (442, Width.w8), (240, Width.w64), (248, Width.w64), (180, Width.w32), (184, Width.w32), (264, Width.w64), (188, Width.w32), (0, Width.w64), (24, Width.w64), (48, Width.w64), (72, Width.w64), (8, Width.w64), (56, Width.w64), (32, Width.w64), (80, Width.w64), (104, Width.w32), (16, Width.w64), (64, Width.w64), (40, Width.w64), (88, Width.w64), (112, Width.w64), (128, Width.w64), (136, Width.w64), (144, Width.w64), (160, Width.w64), (465, Width.w8), (464, Width.w8), (212, Width.w32), (176, Width.w32), (96, Width.w32)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
      items := [
        .op 164 339 (t15) (SyncOpSym.cpIssue (t16) (t16)) (SymTerm.const 0),
        .op 167 342 (t15) (SyncOpSym.cpIssue (t17) (t17)) (SymTerm.const 0),
        .op 181 355 (t19) (SyncOpSym.cpIssue (t20) (t20)) (SymTerm.const 0),
        .op 184 358 (t19) (SyncOpSym.cpIssue (t21) (t21)) (SymTerm.const 0),
        .op 197 370 (t22) (SyncOpSym.cpIssue (t23) (t23)) (SymTerm.const 0),
        .op 200 373 (t22) (SyncOpSym.cpIssue (t24) (t24)) (SymTerm.const 0),
        .op 213 385 (t25) (SyncOpSym.cpIssue (t26) (t26)) (SymTerm.const 0),
        .op 216 388 (t25) (SyncOpSym.cpIssue (t27) (t27)) (SymTerm.const 0),
        .op 229 400 (t28) (SyncOpSym.cpIssue (t29) (t29)) (SymTerm.const 0),
        .op 232 403 (t28) (SyncOpSym.cpIssue (t30) (t30)) (SymTerm.const 0),
        .op 245 415 (t31) (SyncOpSym.cpIssue (t32) (t32)) (SymTerm.const 0),
        .op 248 418 (t31) (SyncOpSym.cpIssue (t33) (t33)) (SymTerm.const 0),
        .op 261 430 (t34) (SyncOpSym.cpIssue (t35) (t35)) (SymTerm.const 0),
        .op 264 433 (t34) (SyncOpSym.cpIssue (t36) (t36)) (SymTerm.const 0),
        .op 277 445 (t37) (SyncOpSym.cpIssue (t38) (t38)) (SymTerm.const 0),
        .op 280 448 (t37) (SyncOpSym.cpIssue (t39) (t39)) (SymTerm.const 0),
        .op 321 488 (t43) (SyncOpSym.cpIssue (t44) (t44)) (SymTerm.const 0),
        .op 324 491 (t43) (SyncOpSym.cpIssue (t45) (t45)) (SymTerm.const 0),
        .op 334 500 (t46) (SyncOpSym.cpIssue (t47) (t47)) (SymTerm.const 0),
        .op 337 503 (t46) (SyncOpSym.cpIssue (t48) (t48)) (SymTerm.const 0),
        .op 340 506 (t15) (SyncOpSym.cpWait (t16)) (SymTerm.const 0),
        .op 340 506 (t15) (SyncOpSym.cpWait (t17)) (SymTerm.const 0),
        .op 340 506 (t19) (SyncOpSym.cpWait (t20)) (SymTerm.const 0),
        .op 340 506 (t19) (SyncOpSym.cpWait (t21)) (SymTerm.const 0),
        .op 340 506 (t22) (SyncOpSym.cpWait (t23)) (SymTerm.const 0),
        .op 340 506 (t22) (SyncOpSym.cpWait (t24)) (SymTerm.const 0),
        .op 340 506 (t25) (SyncOpSym.cpWait (t26)) (SymTerm.const 0),
        .op 340 506 (t25) (SyncOpSym.cpWait (t27)) (SymTerm.const 0),
        .op 340 506 (t28) (SyncOpSym.cpWait (t29)) (SymTerm.const 0),
        .op 340 506 (t28) (SyncOpSym.cpWait (t30)) (SymTerm.const 0),
        .op 340 506 (t31) (SyncOpSym.cpWait (t32)) (SymTerm.const 0),
        .op 340 506 (t31) (SyncOpSym.cpWait (t33)) (SymTerm.const 0),
        .op 340 506 (t34) (SyncOpSym.cpWait (t35)) (SymTerm.const 0),
        .op 340 506 (t34) (SyncOpSym.cpWait (t36)) (SymTerm.const 0),
        .op 340 506 (t37) (SyncOpSym.cpWait (t38)) (SymTerm.const 0),
        .op 340 506 (t37) (SyncOpSym.cpWait (t39)) (SymTerm.const 0),
        .op 340 506 (t43) (SyncOpSym.cpWait (t44)) (SymTerm.const 0),
        .op 340 506 (t43) (SyncOpSym.cpWait (t45)) (SymTerm.const 0),
        .op 340 506 (t46) (SyncOpSym.cpWait (t47)) (SymTerm.const 0),
        .op 340 506 (t46) (SyncOpSym.cpWait (t48)) (SymTerm.const 0),
        .op 341 10000 (t12) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 353 10517 (t49) (SyncOpSym.cpIssue (t50) (t50)) (SymTerm.const 0),
        .op 356 10520 (t49) (SyncOpSym.cpIssue (t51) (t51)) (SymTerm.const 0),
        .op 369 10530 (t52) (SyncOpSym.cpIssue (t53) (t53)) (SymTerm.const 0),
        .op 372 10533 (t52) (SyncOpSym.cpIssue (t54) (t54)) (SymTerm.const 0),
        .op 591 10751 (t49) (SyncOpSym.cpWait (t50)) (SymTerm.const 0),
        .op 591 10751 (t49) (SyncOpSym.cpWait (t51)) (SymTerm.const 0),
        .op 591 10751 (t52) (SyncOpSym.cpWait (t53)) (SymTerm.const 0),
        .op 591 10751 (t52) (SyncOpSym.cpWait (t54)) (SymTerm.const 0),
        .op 592 20000 (t12) (SyncOpSym.barSync 0 (none)) (t12),
        .op 603 20762 (t55) (SyncOpSym.cpIssue (t56) (t56)) (SymTerm.const 0),
        .op 606 20765 (t55) (SyncOpSym.cpIssue (t57) (t57)) (SymTerm.const 0),
        .op 610 20769 (t55) (SyncOpSym.cpIssue (t58) (t58)) (SymTerm.const 0),
        .op 613 20772 (t55) (SyncOpSym.cpIssue (t59) (t59)) (SymTerm.const 0),
        .op 648 30000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 653 40000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 657 50000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 661 60000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 665 70000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 669 80000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 673 90000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 677 100000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .loop 0 939 110000 (t55) (t63) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t61) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t62))) (SymTerm.const (-2147483648))) [
          .op 945 1103 (t64) (SyncOpSym.cpWait (t56)) (SymTerm.const 0),
          .op 945 1103 (t64) (SyncOpSym.cpWait (t57)) (SymTerm.const 0),
          .op 945 1103 (t64) (SyncOpSym.cpWait (t58)) (SymTerm.const 0),
          .op 945 1103 (t64) (SyncOpSym.cpWait (t59)) (SymTerm.const 0),
          .op 945 1103 (t66) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t67) (SymTerm.const 32)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 945 1103 (t66) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t67) (SymTerm.const 33)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 945 1103 (t66) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t67) (SymTerm.const 34)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 945 1103 (t66) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t67) (SymTerm.const 35)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 946 10000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (t69),
          .op 953 11111 (t55) (SyncOpSym.cpIssue (t71) (t71)) (SymTerm.const 0),
          .op 955 11113 (t55) (SyncOpSym.cpIssue (t72) (t72)) (SymTerm.const 0),
          .op 957 11115 (t55) (SyncOpSym.cpIssue (t73) (t73)) (SymTerm.const 0),
          .op 959 11117 (t55) (SyncOpSym.cpIssue (t74) (t74)) (SymTerm.const 0),
          .op 1058 11216 (t55) (SyncOpSym.cpWait (t71)) (SymTerm.const 0),
          .op 1058 11216 (t55) (SyncOpSym.cpWait (t72)) (SymTerm.const 0),
          .op 1058 11216 (t55) (SyncOpSym.cpWait (t73)) (SymTerm.const 0),
          .op 1058 11216 (t55) (SyncOpSym.cpWait (t74)) (SymTerm.const 0),
          .op 1059 20000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t69) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t55) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0)))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t63)))),
          .op 1073 21229 (t75) (SyncOpSym.cpIssue (t76) (t76)) (SymTerm.const 0),
          .op 1075 21231 (t75) (SyncOpSym.cpIssue (t77) (t77)) (SymTerm.const 0),
          .op 1077 21233 (t75) (SyncOpSym.cpIssue (t78) (t78)) (SymTerm.const 0),
          .op 1079 21235 (t75) (SyncOpSym.cpIssue (t79) (t79)) (SymTerm.const 0),
          .op 1121 30000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1126 40000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1130 50000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1134 60000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1138 70000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1142 80000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1146 90000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1150 100000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0)
        ],
        .op 1541 120000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1545 130000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1549 140000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1553 150000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1557 160000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1561 170000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1565 180000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1569 190000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1962 200000 (t12) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t68) (SymTerm.app3 (Fn3.selp) (t55) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t63) (t63)) (SymTerm.const 0)))
      ] }
  ]
    objects := []
    cutLines := []
    cutFacts := []
    hasDynamicObjects := true }

end FA_2.flash_fwd_kernel.e222ebdbde.DLF
