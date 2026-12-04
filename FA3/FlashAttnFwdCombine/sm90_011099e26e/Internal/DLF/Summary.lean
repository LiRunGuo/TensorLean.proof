import Lowered.CUDA.flash_attention_3.src.hopper.flash_fwd_combine.sm90.flash_fwd_combine
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_3.FlashAttnFwdCombine.«011099e26e».DLF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 140737488355328)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 2147483648)) (SymTerm.var (Var.sreg (SReg.ctaidX))))
private def t1 : SymTerm := SymTerm.app2 (Fn2.cutValue 28 (Width.w32)) (t0) (SymTerm.const 0)
private def t2 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.var (Var.param 0 (Width.w32)))
private def t3 : SymTerm := SymTerm.app1 (Fn1.pnot) (t2)
private def t4 : SymTerm := SymTerm.app2 (Fn2.cutValue 46 (Width.w32)) (t0) (SymTerm.const 0)
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.var (Var.param 80 (Width.w32)))
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.const 15)
private def t7 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t6) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t6) (SymTerm.const 31)) (SymTerm.const 28))) (SymTerm.const 4))
private def t8 : SymTerm := SymTerm.app1 (Fn1.pnot) (t7)
private def t9 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.const 0)
private def t10 : SymTerm := SymTerm.app3 (Fn3.selp) (t9) (SymTerm.var (Var.param 84 (Width.w32))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 4))))
private def t11 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 2))
private def t12 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (t8)) (t11)
private def t13 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t4) (SymTerm.const 4)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 28))
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t14) (SymTerm.const 4294967280))
private def t16 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (t15)) (t5)))
private def t17 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 4)
private def t18 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t17) (t10))
private def t19 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 0) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t20 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 16)) (t10))
private def t21 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t22 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 32)) (t10))
private def t23 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 2) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t24 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 48)) (t10))
private def t25 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 3) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t26 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 64)) (t10))
private def t27 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t28 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 80)) (t10))
private def t29 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 5) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t30 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 96)) (t10))
private def t31 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 6) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t32 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 112)) (t10))
private def t33 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 7) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t34 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 128)) (t10))
private def t35 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 8) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t36 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 144)) (t10))
private def t37 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 9) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t38 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 160)) (t10))
private def t39 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 10) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t40 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 176)) (t10))
private def t41 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 11) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t42 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 192)) (t10))
private def t43 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 12) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 208)) (t10))
private def t45 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 13) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t46 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 224)) (t10))
private def t47 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 14) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t48 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 240)) (t10))
private def t49 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 15) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t50 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4)
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t50) (t17)
private def t52 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t51)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t51) (SymTerm.const 4294967296)) (t51)
private def t53 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 176 (Width.w32)))
private def t54 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t52) (t53)
private def t55 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t15) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 20 (Width.w32))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 6)))
private def t56 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (t17)) (t5)) (t54) (SymTerm.const 4294967295)) (SymTerm.const 0)) (t55)
private def t57 : SymTerm := SymTerm.app1 (Fn1.pnot) (t56)
private def t58 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (t57)
private def t59 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 16) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t60 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 17) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t61 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 3)) (t56)))
private def t62 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 18) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t63 : SymTerm := SymTerm.app2 (Fn2.cutValue 687 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t64 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t63) (SymTerm.const 0)))
private def t65 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t63) (SymTerm.const 3)
private def t66 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t64) (SymTerm.app1 (Fn1.pnot) (t65))
private def t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t63) (SymTerm.const 1)
private def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t67) (SymTerm.const 3)
private def t69 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t67) (t68)) (SymTerm.const 4294967292))
private def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.const 4)
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t70) (SymTerm.const 1)
private def t72 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.const 4)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t69) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-4)) (t70))) (SymTerm.const (-2147483648)))
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)
private def t74 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t66) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t73) (SymTerm.const 3)) (t63)) (t56)))
private def t75 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 24)
private def t76 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t75) (SymTerm.const 19)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t77 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
private def t78 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t58) (t77)
private def t79 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 1) (SymTerm.var (Var.iter 0))
private def t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1))) (SymTerm.const 4)
private def t81 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 24)
private def t82 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t75) (SymTerm.const 20)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t83 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t75) (SymTerm.const 21)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t84 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t75) (SymTerm.const 22)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t85 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t64) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t68) (SymTerm.const 0)))
private def t86 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t68) (SymTerm.const 4294967295))
private def t87 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t86) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t86) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t86) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t86))) (SymTerm.const (-2147483648)))
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t65) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (t71) (SymTerm.const 1)) (SymTerm.const 4)) (SymTerm.const 4))) (SymTerm.const 3)
private def t89 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t88)
private def t90 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t89) (SymTerm.var (Var.iter 0)))
private def t91 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t75) (SymTerm.const 23)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t92 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def t93 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)
private def t94 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t66) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (SymTerm.const 0) (t71))
private def t95 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t71) (SymTerm.const 1)
private def t96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t95) (SymTerm.const 4)
private def t97 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t95) (SymTerm.const 24)
private def t98 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t89) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-3))))) (t63))) (t57)
private def t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t14) (SymTerm.const 240)
private def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t99) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 15))
private def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t50) (t15)
private def t102 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t101)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t101) (SymTerm.const 4294967296)) (t101)
private def t103 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t13) (t5)))
private def t104 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.const 1)
private def t105 : SymTerm := SymTerm.app3 (Fn3.selp) (t104) (t13) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t13) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 184 (Width.w32))))
private def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t50)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t50) (SymTerm.const 4294967296)) (t50)) (t53))
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t13) (t106)
private def t108 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t52) (t53)
private def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t15) (SymTerm.const 4)) (SymTerm.const 240)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t109) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t17) (SymTerm.const 15))
private def t111 : SymTerm := SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t112 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 404 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 16)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 405 0)) (SymTerm.const 4286578688)) (t15) (SymTerm.const 4294967295))
private def t113 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 409 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 48)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 407 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 32)) (t112))
private def t114 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 413 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 80)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 411 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 64)) (t113))
private def t115 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 417 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 112)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 415 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 96)) (t114))
private def t116 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 421 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 144)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 419 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 128)) (t115))
private def t117 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 425 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 176)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 423 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 160)) (t116))
private def t118 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 429 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 208)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 427 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 192)) (t117))
private def t119 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 433 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 240)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 431 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 224)) (t118))
private def t120 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t119)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t119) (SymTerm.const 4294967296)) (t119)
private def t121 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4294967296)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 16)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 16))
private def t122 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t5)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t5) (SymTerm.const 4294967296)) (t5)
private def t123 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t121) (t122))
private def t124 : SymTerm := SymTerm.app3 (Fn3.selp) (t9) (SymTerm.var (Var.param 84 (Width.w32))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4))))
private def t125 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t124)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t124) (SymTerm.const 4294967296)) (t124)
private def t126 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 0)
private def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t111) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 8)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (t127)) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t127) (SymTerm.const 8))))
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)
private def t130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t129) (SymTerm.const 4)
private def t131 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (t129)) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t129) (SymTerm.const 8)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (t130)) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t130) (SymTerm.const 8))))
private def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)
private def t133 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t132) (SymTerm.const 4)
private def t134 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (t132)) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t132) (SymTerm.const 8)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (t133)) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t133) (SymTerm.const 8))))
private def t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t132) (SymTerm.const 2)
private def t136 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t135) (SymTerm.const 4)
private def t137 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (t135)) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t135) (SymTerm.const 8)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (t136)) (SymTerm.app2 (Fn2.cutValue 500 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t136) (SymTerm.const 8))))
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t128) (t131)) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t134) (t137))
private def t139 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t138)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t138) (SymTerm.const 4294967296)) (t138)
private def t140 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 0)))
private def t141 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t140) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t50) (t5)))
private def t142 : SymTerm := SymTerm.app2 (Fn2.cutValue 675 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t143 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t140) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t126) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t51) (t5))))
private def t144 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 16)) (SymTerm.app2 (Fn2.zbin (ZBin.tdiv) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 16))
private def t145 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.tmod) (ZTy.int)) (t144) (t53)
private def t146 : SymTerm := SymTerm.app2 (Fn2.cutValue 676 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t147 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.tdiv) (ZTy.int)) (t144) (t53)
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t17) (SymTerm.const 2)) (SymTerm.const 16384)
private def t149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w32 }) (t148) (SymTerm.const 16384)
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t149) (SymTerm.const 2)) (SymTerm.const 1)) (SymTerm.const 4)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t149) (SymTerm.const 3)) (SymTerm.const 1)) (SymTerm.const 5))
private def t151 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w32 }) (t150) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t149) (SymTerm.const 4)) (SymTerm.const 1)) (SymTerm.const 6))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t149) (SymTerm.const 5)) (SymTerm.const 1)) (SymTerm.const 7))
private def t152 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t151) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t151) (SymTerm.const 31)) (SymTerm.const 28))
private def t153 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t151) (SymTerm.const 255)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t151) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t152) (SymTerm.const 4294967280))) (SymTerm.const 0))
private def t154 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (t153))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t151) (SymTerm.const 256))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t152) (SymTerm.const 4)) (SymTerm.const 2)) (SymTerm.const 16384)) (t148))
private def t155 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t12) (t12)) (t3)) (t8)) (t11)) (t154)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t151) (SymTerm.var (Var.tid))) (t154))
private def t156 : SymTerm := SymTerm.app3 (Fn3.selp) (t155) (SymTerm.app2 (Fn2.cutValue 638 (Width.w32)) (t0) (t151)) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t148))
private def t157 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t156)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t156) (SymTerm.const 4294967296)) (t156)
private def t158 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t52) (t122))
private def t159 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t157) (SymTerm.const 1)
private def t160 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t159) (SymTerm.const 4)
private def t161 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t157)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t157) (SymTerm.const 256))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t158) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t157) (t125)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t158) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t160) (t125)))
private def t162 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.sreg (SReg.ctaidZ)))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4294967296)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t163 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t162)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t162) (SymTerm.app1 (Fn1.specElem "sz.B" (SpecElemTy.nat)) (SymTerm.const 0))))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t158) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t52) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app1 (Fn1.specElem "sz.seqlen_q" (SpecElemTy.nat)) (SymTerm.app2 (Fn2.idxCons) (t162) (SymTerm.const 0))) (SymTerm.app1 (Fn1.specElem "sz.H" (SpecElemTy.nat)) (SymTerm.const 0)))))
private def t164 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t73) (SymTerm.const 4)
private def t165 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 31)) (SymTerm.const 28))) (SymTerm.const 4294967280))
private def t166 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t164) (SymTerm.const 4294967168)) (t165)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t164) (SymTerm.const 64))
private def t167 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t164) (SymTerm.const 16)
private def t168 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t167) (SymTerm.const 4294967168)) (t165)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t167) (SymTerm.const 80))
private def t169 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t164) (SymTerm.const 32)
private def t170 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t169) (SymTerm.const 4294967168)) (t165)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t169) (SymTerm.const 96))
private def t171 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t164) (SymTerm.const 48)
private def t172 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t171) (SymTerm.const 4294967168)) (t165)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t171) (SymTerm.const 112))
private def t173 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t90) (SymTerm.const 4)) (SymTerm.const 4294967248)
private def t174 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t173) (SymTerm.const 4294967168)) (t165)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t173) (SymTerm.const 112))
private def t175 : SymTerm := SymTerm.app1 (Fn1.pnot) (t143)
private def t176 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t63)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t63) (SymTerm.const 4294967296)) (t63)
private def t177 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t176) (SymTerm.const 1)
private def t178 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t177) (SymTerm.const 4)
private def t179 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t176)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t176) (SymTerm.const 256))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t158) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t176) (t125)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t158) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t178) (t125)))
private def t180 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t12)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t179) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t158) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t177) (SymTerm.const 4))) (t178)) (t125)))) (t163))

def summary : DlfSummary :=
  { ntid := 256
    params := [(0, Width.w32), (224, Width.w64), (88, Width.w32), (80, Width.w32), (216, Width.w64), (84, Width.w32), (72, Width.w64), (104, Width.w64), (176, Width.w32), (112, Width.w64), (96, Width.w64), (20, Width.w32), (8, Width.w64), (64, Width.w64), (56, Width.w64), (40, Width.w64), (48, Width.w64), (152, Width.w64), (160, Width.w64), (168, Width.w64), (120, Width.w64), (128, Width.w64), (136, Width.w64), (144, Width.w64), (180, Width.w32), (184, Width.w32)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
      items := [
        .op 107 97 (t18) (SyncOpSym.cpIssue (t19) (t19)) (SymTerm.const 0),
        .op 121 108 (t20) (SyncOpSym.cpIssue (t21) (t21)) (SymTerm.const 0),
        .op 135 119 (t22) (SyncOpSym.cpIssue (t23) (t23)) (SymTerm.const 0),
        .op 149 130 (t24) (SyncOpSym.cpIssue (t25) (t25)) (SymTerm.const 0),
        .op 163 141 (t26) (SyncOpSym.cpIssue (t27) (t27)) (SymTerm.const 0),
        .op 177 152 (t28) (SyncOpSym.cpIssue (t29) (t29)) (SymTerm.const 0),
        .op 191 163 (t30) (SyncOpSym.cpIssue (t31) (t31)) (SymTerm.const 0),
        .op 205 174 (t32) (SyncOpSym.cpIssue (t33) (t33)) (SymTerm.const 0),
        .op 219 185 (t34) (SyncOpSym.cpIssue (t35) (t35)) (SymTerm.const 0),
        .op 233 196 (t36) (SyncOpSym.cpIssue (t37) (t37)) (SymTerm.const 0),
        .op 247 207 (t38) (SyncOpSym.cpIssue (t39) (t39)) (SymTerm.const 0),
        .op 261 218 (t40) (SyncOpSym.cpIssue (t41) (t41)) (SymTerm.const 0),
        .op 275 229 (t42) (SyncOpSym.cpIssue (t43) (t43)) (SymTerm.const 0),
        .op 289 240 (t44) (SyncOpSym.cpIssue (t45) (t45)) (SymTerm.const 0),
        .op 303 251 (t46) (SyncOpSym.cpIssue (t47) (t47)) (SymTerm.const 0),
        .op 317 262 (t48) (SyncOpSym.cpIssue (t49) (t49)) (SymTerm.const 0),
        .op 366 308 (t58) (SyncOpSym.cpIssue (t59) (t59)) (SymTerm.const 0),
        .op 376 317 (t58) (SyncOpSym.cpIssue (t60) (t60)) (SymTerm.const 0),
        .op 389 329 (t61) (SyncOpSym.cpIssue (t62) (t62)) (SymTerm.const 0),
        .op 391 331 (t18) (SyncOpSym.cpWait (t19)) (SymTerm.const 0),
        .op 391 331 (t20) (SyncOpSym.cpWait (t21)) (SymTerm.const 0),
        .op 391 331 (t22) (SyncOpSym.cpWait (t23)) (SymTerm.const 0),
        .op 391 331 (t24) (SyncOpSym.cpWait (t25)) (SymTerm.const 0),
        .op 391 331 (t26) (SyncOpSym.cpWait (t27)) (SymTerm.const 0),
        .op 391 331 (t28) (SyncOpSym.cpWait (t29)) (SymTerm.const 0),
        .op 391 331 (t30) (SyncOpSym.cpWait (t31)) (SymTerm.const 0),
        .op 391 331 (t32) (SyncOpSym.cpWait (t33)) (SymTerm.const 0),
        .op 391 331 (t34) (SyncOpSym.cpWait (t35)) (SymTerm.const 0),
        .op 391 331 (t36) (SyncOpSym.cpWait (t37)) (SymTerm.const 0),
        .op 391 331 (t38) (SyncOpSym.cpWait (t39)) (SymTerm.const 0),
        .op 391 331 (t40) (SyncOpSym.cpWait (t41)) (SymTerm.const 0),
        .op 391 331 (t42) (SyncOpSym.cpWait (t43)) (SymTerm.const 0),
        .op 391 331 (t44) (SyncOpSym.cpWait (t45)) (SymTerm.const 0),
        .op 391 331 (t46) (SyncOpSym.cpWait (t47)) (SymTerm.const 0),
        .op 391 331 (t48) (SyncOpSym.cpWait (t49)) (SymTerm.const 0),
        .op 392 10000 (t12) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 439 20000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 443 30000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 447 40000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 452 50000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 502 60000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 504 70000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 506 80000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 508 90000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 578 100000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 582 110000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 586 120000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 590 130000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 685 140000 (t12) (SyncOpSym.barSync 0 (none)) (t12),
        .loop 0 711 140654 (t66) (t71) (t72) [
          .op 734 665 (t74) (SyncOpSym.cpIssue (t76) (t76)) (SymTerm.const 0),
          .op 736 667 (t78) (SyncOpSym.cpWait (t59)) (SymTerm.const 0),
          .op 736 667 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t66) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t80) (SymTerm.const 4)) (t63)) (t56))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t81) (SymTerm.const 20)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 776 705 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t66) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t73) (SymTerm.const 4)) (t63)) (t56)))) (SyncOpSym.cpIssue (t82) (t82)) (SymTerm.const 0),
          .op 778 707 (t78) (SyncOpSym.cpWait (t60)) (SymTerm.const 0),
          .op 778 707 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t66) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t80) (SymTerm.const 5)) (t63)) (t56))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t81) (SymTerm.const 21)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 816 743 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t66) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t73) (SymTerm.const 5)) (t63)) (t56)))) (SyncOpSym.cpIssue (t83) (t83)) (SymTerm.const 0),
          .op 818 745 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t61) (t77)) (SyncOpSym.cpWait (t62)) (SymTerm.const 0),
          .op 818 745 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t66) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t80) (SymTerm.const 6)) (t63)) (t56))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t81) (SymTerm.const 22)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 856 781 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t66) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t73) (SymTerm.const 6)) (t63)) (t56)))) (SyncOpSym.cpIssue (t84) (t84)) (SymTerm.const 0),
          .op 858 783 (t74) (SyncOpSym.cpWait (t76)) (SymTerm.const 0)
        ],
        .loop 0 885 140820 (t85) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t86) (SymTerm.const 1)) (t87) [
          .op 910 830 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t85) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t90) (t63))) (t57))) (SyncOpSym.cpIssue (t91) (t91)) (SymTerm.const 0),
          .op 912 832 (t78) (SyncOpSym.cpWait (t59)) (SymTerm.const 0),
          .op 912 832 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t58) (t92)) (SyncOpSym.cpWait (t60)) (SymTerm.const 0),
          .op 912 832 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t61) (t93)) (SyncOpSym.cpWait (t62)) (SymTerm.const 0),
          .op 912 832 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t66) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t96) (SymTerm.const 4)) (t63)) (t56)))) (t77))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t97) (SymTerm.const 20)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 912 832 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t66) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t96) (SymTerm.const 5)) (t63)) (t56)))) (t92))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t97) (SymTerm.const 21)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 912 832 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t66) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t96) (SymTerm.const 6)) (t63)) (t56)))) (t93))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t97) (SymTerm.const 22)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 912 832 (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 3) (SymTerm.var (Var.iter 0))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t85) (t98))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)) (SymTerm.const 24)) (SymTerm.const 23)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0)
        ]
      ] }
  ]
    objects := []
    cutLines := [
  { site := 28
    width := Width.w32
    call := t1
    runs := SymTerm.const 1
    rawVals := [SymTerm.var (Var.sreg (SReg.ctaidZ))]
    rawHolds := [SymTerm.const 1] },
  { site := 46
    width := Width.w32
    call := t4
    runs := t3
    rawVals := [SymTerm.var (Var.sreg (SReg.ctaidX))]
    rawHolds := [SymTerm.const 1] },
  { site := 73
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t100)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t100) (SymTerm.const 4294967296)) (t100)) (SymTerm.const 4294967296))
    runs := t12
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t100) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t99) (SymTerm.const 4))]
    rawHolds := [] },
  { site := 87
    width := Width.w32
    call := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t102) (t53)
    runs := t103
    rawVals := [t105]
    rawHolds := [] },
  { site := 89
    width := Width.w32
    call := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t102) (t53)
    runs := t103
    rawVals := [t107]
    rawHolds := [] },
  { site := 335
    width := Width.w32
    call := t54
    runs := t12
    rawVals := [t105]
    rawHolds := [] },
  { site := 337
    width := Width.w32
    call := t108
    runs := t12
    rawVals := [t107]
    rawHolds := [] },
  { site := 399
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t110)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t110) (SymTerm.const 4294967296)) (t110)) (SymTerm.const 4294967296))
    runs := t12
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t110) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t109) (SymTerm.const 4))]
    rawHolds := [] },
  { site := 500
    width := Width.w32
    call := t111
    runs := t12
    rawVals := [t119]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t120)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t120) (SymTerm.const 256))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t123) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t120) (t125)))] },
  { site := 638
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 638 (Width.w32)) (t0) (SymTerm.var (Var.tid))
    runs := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 255)) (t126)))
    rawVals := [t138]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t139)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t139) (SymTerm.const 256))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t123) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t139) (t125)))] },
  { site := 669
    width := Width.w32
    call := t54
    runs := t141
    rawVals := [SymTerm.app3 (Fn3.selp) (t104) (t50) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t50) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 184 (Width.w32))))]
    rawHolds := [] },
  { site := 674
    width := Width.w32
    call := t108
    runs := t141
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t50) (t106)]
    rawHolds := [] },
  { site := 675
    width := Width.w32
    call := t142
    runs := t143
    rawVals := [t108]
    rawHolds := [SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t108)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t108) (SymTerm.const 4294967296)) (t108)) (t145)] },
  { site := 676
    width := Width.w32
    call := t146
    runs := t143
    rawVals := [t54]
    rawHolds := [SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t54)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t54) (SymTerm.const 4294967296)) (t54)) (t147)] },
  { site := 687
    width := Width.w32
    call := t63
    runs := t12
    rawVals := [t156]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t161) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t158) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t159) (SymTerm.const 4))) (t160)) (t125)))) (t163)] },
  { site := 718
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t166)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t166) (SymTerm.const 4294967296)) (t166)) (SymTerm.const 4294967296))
    runs := t66
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t166) (SymTerm.const 240)) (SymTerm.const 4)) (t166)]
    rawHolds := [] },
  { site := 763
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t168)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t168) (SymTerm.const 4294967296)) (t168)) (SymTerm.const 4294967296))
    runs := t66
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t168) (SymTerm.const 240)) (SymTerm.const 4)) (t168)]
    rawHolds := [] },
  { site := 802
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t170)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t170) (SymTerm.const 4294967296)) (t170)) (SymTerm.const 4294967296))
    runs := t66
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t170) (SymTerm.const 240)) (SymTerm.const 4)) (t170)]
    rawHolds := [] },
  { site := 842
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t172)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t172) (SymTerm.const 4294967296)) (t172)) (SymTerm.const 4294967296))
    runs := t66
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t172) (SymTerm.const 240)) (SymTerm.const 4)) (t172)]
    rawHolds := [] },
  { site := 894
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t174)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t174) (SymTerm.const 4294967296)) (t174)) (SymTerm.const 4294967296))
    runs := t85
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t174) (SymTerm.const 240)) (SymTerm.const 4)) (t174)]
    rawHolds := [] }
  ]
    cutFacts := [
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t1)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t1) (SymTerm.const 4294967296)),
    SymTerm.const 1,
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t1) (SymTerm.var (Var.sreg (SReg.ctaidZ))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t4)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t4) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t2) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t4) (SymTerm.var (Var.sreg (SReg.ctaidX)))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t146)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t146) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t146)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t146) (SymTerm.const 4294967296)) (t146)) (t147),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t175) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t146) (t54)),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t142)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t142) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t142)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t142) (SymTerm.const 4294967296)) (t142)) (t145),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t175) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t142) (t108)),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t63)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t63) (SymTerm.const 4294967296)),
    t180
  ]
    hasDynamicObjects := true }

end FA_3.FlashAttnFwdCombine.«011099e26e».DLF
