import Lowered.CUDA.flash_attention_3.src.hopper.flash_fwd_combine.sm90.flash_fwd_combine
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_3.FlashAttnFwdCombine.«152a522bf8».DLF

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
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (t17)
private def t27 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4)
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (t17)
private def t29 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t28)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t28) (SymTerm.const 4294967296)) (t28)
private def t30 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 176 (Width.w32)))
private def t31 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t29) (t30)
private def t32 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t15) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 20 (Width.w32))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 6)))
private def t33 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t26) (t5)) (t31) (SymTerm.const 4294967295)) (SymTerm.const 0)) (t32)
private def t34 : SymTerm := SymTerm.app1 (Fn1.pnot) (t33)
private def t35 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (t34)
private def t36 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t37 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 5) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t38 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 3)) (t33)))
private def t39 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 6) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t40 : SymTerm := SymTerm.app2 (Fn2.cutValue 381 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t41 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 0)))
private def t42 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t40) (SymTerm.const 3)
private def t43 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t41) (SymTerm.app1 (Fn1.pnot) (t42))
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 1)
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t44) (SymTerm.const 3)
private def t46 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t44) (t45)) (SymTerm.const 4294967292))
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t46) (SymTerm.const 4)
private def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t47) (SymTerm.const 1)
private def t49 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t46) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t46) (SymTerm.const 4)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t46) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-4)) (t47))) (SymTerm.const (-2147483648)))
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)
private def t51 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t50) (SymTerm.const 3)) (t40)) (t33)))
private def t52 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 12)
private def t53 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t52) (SymTerm.const 7)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t54 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
private def t55 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t35) (t54)
private def t56 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 1) (SymTerm.var (Var.iter 0))
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1))) (SymTerm.const 4)
private def t58 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 12)
private def t59 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t52) (SymTerm.const 8)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t60 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t52) (SymTerm.const 9)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t61 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t52) (SymTerm.const 10)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t62 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t41) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t45) (SymTerm.const 0)))
private def t63 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t45) (SymTerm.const 4294967295))
private def t64 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t63) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t63) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t63) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t63))) (SymTerm.const (-2147483648)))
private def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t42) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (t48) (SymTerm.const 1)) (SymTerm.const 4)) (SymTerm.const 4))) (SymTerm.const 3)
private def t66 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t65)
private def t67 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t66) (SymTerm.var (Var.iter 0)))
private def t68 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t52) (SymTerm.const 11)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t69 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def t70 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)
private def t71 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (SymTerm.const 0) (t48))
private def t72 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t48) (SymTerm.const 1)
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t72) (SymTerm.const 4)
private def t74 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t72) (SymTerm.const 12)
private def t75 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t66) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-3))))) (t40))) (t34)
private def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t14) (SymTerm.const 240)
private def t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t76) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 15))
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (t15)
private def t79 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t78)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t78) (SymTerm.const 4294967296)) (t78)
private def t80 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t13) (t5))
private def t81 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (t80)
private def t82 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.const 1)
private def t83 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t13) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 184 (Width.w32)))
private def t84 : SymTerm := SymTerm.app3 (Fn3.selp) (t82) (t13) (t83)
private def t85 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t27)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t27) (SymTerm.const 4294967296)) (t27)) (t30)
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (t85))
private def t87 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t29) (t30)
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t15) (SymTerm.const 4)) (SymTerm.const 240)
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t88) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t17) (SymTerm.const 15))
private def t90 : SymTerm := SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t91 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 236 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 16)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 237 0)) (SymTerm.const 4286578688)) (t15) (SymTerm.const 4294967295))
private def t92 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 241 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 48)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 239 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 32)) (t91))
private def t93 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t92)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t92) (SymTerm.const 4294967296)) (t92)
private def t94 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4294967296)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 16)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 16))
private def t95 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t5)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t5) (SymTerm.const 4294967296)) (t5)
private def t96 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t94) (t95))
private def t97 : SymTerm := SymTerm.app3 (Fn3.selp) (t9) (SymTerm.var (Var.param 84 (Width.w32))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4))))
private def t98 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t97)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t97) (SymTerm.const 4294967296)) (t97)
private def t99 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 0)
private def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)
private def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t90) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 8)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (t100)) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t100) (SymTerm.const 8))))
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t102) (SymTerm.const 4)
private def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (t102)) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t102) (SymTerm.const 8)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (t103)) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t103) (SymTerm.const 8))))
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)
private def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t105) (SymTerm.const 4)
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (t105)) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t105) (SymTerm.const 8)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (t106)) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t106) (SymTerm.const 8))))
private def t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t105) (SymTerm.const 2)
private def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t108) (SymTerm.const 4)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (t108)) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t108) (SymTerm.const 8)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (t109)) (SymTerm.app2 (Fn2.cutValue 272 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t109) (SymTerm.const 8))))
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t101) (t104)) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t107) (t110))
private def t112 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t111)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t111) (SymTerm.const 4294967296)) (t111)
private def t113 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 0)))
private def t114 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t113) (t80)
private def t115 : SymTerm := SymTerm.app2 (Fn2.cutValue 369 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t116 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t113) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t99) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t26) (t5))))
private def t117 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 16)) (SymTerm.app2 (Fn2.zbin (ZBin.tdiv) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 16))
private def t118 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.tmod) (ZTy.int)) (t117) (t30)
private def t119 : SymTerm := SymTerm.app2 (Fn2.cutValue 370 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t120 : SymTerm := SymTerm.app3 (Fn3.selp) (t82) (t26) (t31)
private def t121 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.tdiv) (ZTy.int)) (t117) (t30)
private def t122 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t17) (SymTerm.const 2)) (SymTerm.const 4096)
private def t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w32 }) (t122) (SymTerm.const 4096)
private def t124 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t123) (SymTerm.const 2)) (SymTerm.const 1)) (SymTerm.const 4)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t123) (SymTerm.const 3)) (SymTerm.const 1)) (SymTerm.const 5))
private def t125 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w32 }) (t124) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t123) (SymTerm.const 4)) (SymTerm.const 1)) (SymTerm.const 6))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t123) (SymTerm.const 5)) (SymTerm.const 1)) (SymTerm.const 7))
private def t126 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t125) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t125) (SymTerm.const 31)) (SymTerm.const 28))
private def t127 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t125) (SymTerm.const 255)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t125) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t126) (SymTerm.const 4294967280))) (SymTerm.const 0))
private def t128 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (t127))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t125) (SymTerm.const 256))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t126) (SymTerm.const 4)) (SymTerm.const 2)) (SymTerm.const 4096)) (t122))
private def t129 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t12) (t12)) (t3)) (t8)) (t11)) (t128)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t125) (SymTerm.var (Var.tid))) (t128))
private def t130 : SymTerm := SymTerm.app3 (Fn3.selp) (t129) (SymTerm.app2 (Fn2.cutValue 338 (Width.w32)) (t0) (t125)) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t122))
private def t131 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t130)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t130) (SymTerm.const 4294967296)) (t130)
private def t132 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t29) (t95))
private def t133 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t131) (SymTerm.const 1)
private def t134 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t133) (SymTerm.const 4)
private def t135 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t131)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t131) (SymTerm.const 64))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t132) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t131) (t98)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t132) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t134) (t98)))
private def t136 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.sreg (SReg.ctaidZ)))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4294967296)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t137 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t136)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t136) (SymTerm.app1 (Fn1.specElem "sz.B" (SpecElemTy.nat)) (SymTerm.const 0))))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t132) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t29) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app1 (Fn1.specElem "sz.seqlen_q" (SpecElemTy.nat)) (SymTerm.app2 (Fn2.idxCons) (t136) (SymTerm.const 0))) (SymTerm.app1 (Fn1.specElem "sz.H" (SpecElemTy.nat)) (SymTerm.const 0)))))
private def t138 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t50) (SymTerm.const 4)
private def t139 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 31)) (SymTerm.const 28))) (SymTerm.const 4294967280))
private def t140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t138) (SymTerm.const 4294967168)) (t139)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t138) (SymTerm.const 64))
private def t141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t138) (SymTerm.const 16)
private def t142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t141) (SymTerm.const 4294967168)) (t139)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t141) (SymTerm.const 80))
private def t143 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t138) (SymTerm.const 32)
private def t144 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t143) (SymTerm.const 4294967168)) (t139)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t143) (SymTerm.const 96))
private def t145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t138) (SymTerm.const 48)
private def t146 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t145) (SymTerm.const 4294967168)) (t139)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t145) (SymTerm.const 112))
private def t147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t67) (SymTerm.const 4)) (SymTerm.const 4294967248)
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t147) (SymTerm.const 4294967168)) (t139)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t147) (SymTerm.const 112))
private def t149 : SymTerm := SymTerm.app1 (Fn1.pnot) (t116)
private def t150 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t40)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t40) (SymTerm.const 4294967296)) (t40)
private def t151 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t150) (SymTerm.const 1)
private def t152 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t151) (SymTerm.const 4)
private def t153 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t150)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t150) (SymTerm.const 64))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t132) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t150) (t98)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t132) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t152) (t98)))
private def t154 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t12)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t153) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t132) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t151) (SymTerm.const 4))) (t152)) (t98)))) (t137))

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
        .op 198 176 (t35) (SyncOpSym.cpIssue (t36) (t36)) (SymTerm.const 0),
        .op 208 185 (t35) (SyncOpSym.cpIssue (t37) (t37)) (SymTerm.const 0),
        .op 221 197 (t38) (SyncOpSym.cpIssue (t39) (t39)) (SymTerm.const 0),
        .op 223 199 (t18) (SyncOpSym.cpWait (t19)) (SymTerm.const 0),
        .op 223 199 (t20) (SyncOpSym.cpWait (t21)) (SymTerm.const 0),
        .op 223 199 (t22) (SyncOpSym.cpWait (t23)) (SymTerm.const 0),
        .op 223 199 (t24) (SyncOpSym.cpWait (t25)) (SymTerm.const 0),
        .op 224 10000 (t12) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 247 20000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 251 30000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 255 40000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 260 50000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 274 60000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 276 70000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 278 80000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 280 90000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 302 100000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 306 110000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 310 120000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 314 130000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 379 140000 (t12) (SyncOpSym.barSync 0 (none)) (t12),
        .loop 0 405 140384 (t43) (t48) (t49) [
          .op 428 395 (t51) (SyncOpSym.cpIssue (t53) (t53)) (SymTerm.const 0),
          .op 430 397 (t55) (SyncOpSym.cpWait (t36)) (SymTerm.const 0),
          .op 430 397 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t56) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t57) (SymTerm.const 4)) (t40)) (t33))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t58) (SymTerm.const 8)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 470 435 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t50) (SymTerm.const 4)) (t40)) (t33)))) (SyncOpSym.cpIssue (t59) (t59)) (SymTerm.const 0),
          .op 472 437 (t55) (SyncOpSym.cpWait (t37)) (SymTerm.const 0),
          .op 472 437 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t56) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t57) (SymTerm.const 5)) (t40)) (t33))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t58) (SymTerm.const 9)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 510 473 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t50) (SymTerm.const 5)) (t40)) (t33)))) (SyncOpSym.cpIssue (t60) (t60)) (SymTerm.const 0),
          .op 512 475 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t38) (t54)) (SyncOpSym.cpWait (t39)) (SymTerm.const 0),
          .op 512 475 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t56) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t57) (SymTerm.const 6)) (t40)) (t33))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t58) (SymTerm.const 10)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 550 511 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t50) (SymTerm.const 6)) (t40)) (t33)))) (SyncOpSym.cpIssue (t61) (t61)) (SymTerm.const 0),
          .op 552 513 (t51) (SyncOpSym.cpWait (t53)) (SymTerm.const 0)
        ],
        .loop 0 579 140550 (t62) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t63) (SymTerm.const 1)) (t64) [
          .op 604 560 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t62) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t67) (t40))) (t34))) (SyncOpSym.cpIssue (t68) (t68)) (SymTerm.const 0),
          .op 606 562 (t55) (SyncOpSym.cpWait (t36)) (SymTerm.const 0),
          .op 606 562 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t35) (t69)) (SyncOpSym.cpWait (t37)) (SymTerm.const 0),
          .op 606 562 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t38) (t70)) (SyncOpSym.cpWait (t39)) (SymTerm.const 0),
          .op 606 562 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t71) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t73) (SymTerm.const 4)) (t40)) (t33)))) (t54))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t74) (SymTerm.const 8)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 606 562 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t71) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t73) (SymTerm.const 5)) (t40)) (t33)))) (t69))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t74) (SymTerm.const 9)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 606 562 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t71) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t73) (SymTerm.const 6)) (t40)) (t33)))) (t70))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t74) (SymTerm.const 10)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 606 562 (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 3) (SymTerm.var (Var.iter 0))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t62) (t75))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)) (SymTerm.const 12)) (SymTerm.const 11)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0)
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
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t77)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t77) (SymTerm.const 4294967296)) (t77)) (SymTerm.const 4294967296))
    runs := t12
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t77) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t76) (SymTerm.const 4))]
    rawHolds := [] },
  { site := 87
    width := Width.w32
    call := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t79) (t30)
    runs := t81
    rawVals := [t84]
    rawHolds := [] },
  { site := 89
    width := Width.w32
    call := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t79) (t30)
    runs := t81
    rawVals := [t86]
    rawHolds := [] },
  { site := 167
    width := Width.w32
    call := t31
    runs := t12
    rawVals := [t84]
    rawHolds := [] },
  { site := 169
    width := Width.w32
    call := t87
    runs := t12
    rawVals := [t86]
    rawHolds := [] },
  { site := 231
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t89)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t89) (SymTerm.const 4294967296)) (t89)) (SymTerm.const 4294967296))
    runs := t12
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t89) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t88) (SymTerm.const 4))]
    rawHolds := [] },
  { site := 272
    width := Width.w32
    call := t90
    runs := t12
    rawVals := [t92]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t93)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t93) (SymTerm.const 64))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t96) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t93) (t98)))] },
  { site := 338
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 338 (Width.w32)) (t0) (SymTerm.var (Var.tid))
    runs := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 255)) (t99)))
    rawVals := [t111]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t112)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t112) (SymTerm.const 64))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t96) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t112) (t98)))] },
  { site := 363
    width := Width.w32
    call := t31
    runs := SymTerm.app2 (Fn2.pbin (PBin.and)) (t114) (SymTerm.app1 (Fn1.pnot) (t82))
    rawVals := [t83]
    rawHolds := [] },
  { site := 368
    width := Width.w32
    call := t87
    runs := t114
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t82) (t13) (t85)))]
    rawHolds := [] },
  { site := 369
    width := Width.w32
    call := t115
    runs := t116
    rawVals := [t87]
    rawHolds := [SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t87)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t87) (SymTerm.const 4294967296)) (t87)) (t118)] },
  { site := 370
    width := Width.w32
    call := t119
    runs := t116
    rawVals := [t120]
    rawHolds := [SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t120)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t120) (SymTerm.const 4294967296)) (t120)) (t121)] },
  { site := 381
    width := Width.w32
    call := t40
    runs := t12
    rawVals := [t130]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t135) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t132) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t133) (SymTerm.const 4))) (t134)) (t98)))) (t137)] },
  { site := 412
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t140)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t140) (SymTerm.const 4294967296)) (t140)) (SymTerm.const 4294967296))
    runs := t43
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t140) (SymTerm.const 240)) (SymTerm.const 4)) (t140)]
    rawHolds := [] },
  { site := 457
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t142)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t142) (SymTerm.const 4294967296)) (t142)) (SymTerm.const 4294967296))
    runs := t43
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t142) (SymTerm.const 240)) (SymTerm.const 4)) (t142)]
    rawHolds := [] },
  { site := 496
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t144)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t144) (SymTerm.const 4294967296)) (t144)) (SymTerm.const 4294967296))
    runs := t43
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t144) (SymTerm.const 240)) (SymTerm.const 4)) (t144)]
    rawHolds := [] },
  { site := 536
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t146)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t146) (SymTerm.const 4294967296)) (t146)) (SymTerm.const 4294967296))
    runs := t43
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t146) (SymTerm.const 240)) (SymTerm.const 4)) (t146)]
    rawHolds := [] },
  { site := 588
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 4 0 4) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t148)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t148) (SymTerm.const 4294967296)) (t148)) (SymTerm.const 4294967296))
    runs := t62
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t148) (SymTerm.const 240)) (SymTerm.const 4)) (t148)]
    rawHolds := [] }
  ]
    cutFacts := [
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t1)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t1) (SymTerm.const 4294967296)),
    SymTerm.const 1,
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t1) (SymTerm.var (Var.sreg (SReg.ctaidZ))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t4)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t4) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t2) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t4) (SymTerm.var (Var.sreg (SReg.ctaidX)))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t119)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t119) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t119)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t119) (SymTerm.const 4294967296)) (t119)) (t121),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t149) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t119) (t120)),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t115)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t115) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t115)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t115) (SymTerm.const 4294967296)) (t115)) (t118),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t149) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t115) (t87)),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t40)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t40) (SymTerm.const 4294967296)),
    t154
  ]
    hasDynamicObjects := true }

end FA_3.FlashAttnFwdCombine.«152a522bf8».DLF
