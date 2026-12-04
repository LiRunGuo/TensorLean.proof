import Lowered.CUDA.flash_attention_3.src.hopper.flash_fwd_combine.sm90.flash_fwd_combine
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_3.FlashAttnFwdCombine.«621653f9b3».DLF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 140737488355328)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 2147483648)) (SymTerm.var (Var.sreg (SReg.ctaidX))))
private def t1 : SymTerm := SymTerm.app2 (Fn2.cutValue 28 (Width.w32)) (t0) (SymTerm.const 0)
private def t2 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.var (Var.param 0 (Width.w32)))
private def t3 : SymTerm := SymTerm.app1 (Fn1.pnot) (t2)
private def t4 : SymTerm := SymTerm.app2 (Fn2.cutValue 46 (Width.w32)) (t0) (SymTerm.const 0)
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 88 (Width.w32))) (SymTerm.var (Var.param 80 (Width.w32)))
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.const 7)
private def t7 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t6) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t6) (SymTerm.const 31)) (SymTerm.const 29))) (SymTerm.const 3))
private def t8 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.const 0)
private def t9 : SymTerm := SymTerm.app3 (Fn3.selp) (t8) (SymTerm.var (Var.param 84 (Width.w32))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 4))))
private def t10 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app1 (Fn1.pnot) (t7))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 2)))
private def t11 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t4) (SymTerm.const 3)
private def t12 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t12) (SymTerm.const 29))
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t13) (SymTerm.const 4294967288))
private def t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (t14)) (t5)))
private def t16 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 3)
private def t17 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t16) (t9))
private def t18 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 0) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t19 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t16) (SymTerm.const 32)) (t9))
private def t20 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t21 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t16) (SymTerm.const 64)) (t9))
private def t22 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 2) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t23 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t16) (SymTerm.const 96)) (t9))
private def t24 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 3) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t12) (SymTerm.const 27))
private def t26 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t25) (SymTerm.const 5)
private def t27 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 3)
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (t26)
private def t29 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t28)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t28) (SymTerm.const 4294967296)) (t28)
private def t30 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 176 (Width.w32)))
private def t31 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t29) (t30)
private def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t25) (SymTerm.const 4294967264))
private def t33 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t32) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 20 (Width.w32))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 7)))
private def t34 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (t26)) (t5)) (t31) (SymTerm.const 4294967295)) (SymTerm.const 0)) (t33)
private def t35 : SymTerm := SymTerm.app1 (Fn1.pnot) (t34)
private def t36 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (t35)
private def t37 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t38 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 5) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t39 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 3)) (t34)))
private def t40 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 6) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t41 : SymTerm := SymTerm.app2 (Fn2.cutValue 446 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t42 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.const 0)))
private def t43 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t41) (SymTerm.const 3)
private def t44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t42) (SymTerm.app1 (Fn1.pnot) (t43))
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.const 1)
private def t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t45) (SymTerm.const 3)
private def t47 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t45) (t46)) (SymTerm.const 4294967292))
private def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t47) (SymTerm.const 4)
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t48) (SymTerm.const 1)
private def t50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t47) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t47) (SymTerm.const 4)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t47) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-4)) (t48))) (SymTerm.const (-2147483648)))
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)
private def t52 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t51) (SymTerm.const 3)) (t41)) (t34)))
private def t53 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 12)
private def t54 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 7)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t55 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
private def t56 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t36) (t55)
private def t57 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 1) (SymTerm.var (Var.iter 0))
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1))) (SymTerm.const 4)
private def t59 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 12)
private def t60 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 8)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t61 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 9)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t62 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 10)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t63 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t42) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t46) (SymTerm.const 0)))
private def t64 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t46) (SymTerm.const 4294967295))
private def t65 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t64) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t64) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t64) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t64))) (SymTerm.const (-2147483648)))
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t43) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (t49) (SymTerm.const 1)) (SymTerm.const 4)) (SymTerm.const 4))) (SymTerm.const 3)
private def t67 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t66)
private def t68 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t67) (SymTerm.var (Var.iter 0)))
private def t69 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 11)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t70 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def t71 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)
private def t72 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (SymTerm.const 0) (t49))
private def t73 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t49) (SymTerm.const 1)
private def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t73) (SymTerm.const 4)
private def t75 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t73) (SymTerm.const 12)
private def t76 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t67) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-3))))) (t41))) (t35)
private def t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t13) (SymTerm.const 248)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7))
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (t14)
private def t79 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t78)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t78) (SymTerm.const 4294967296)) (t78)
private def t80 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t11) (t5)))
private def t81 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.const 1)
private def t82 : SymTerm := SymTerm.app3 (Fn3.selp) (t81) (t11) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t11) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 184 (Width.w32))))
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t27)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t27) (SymTerm.const 4294967296)) (t27)) (t30))
private def t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t11) (t83)
private def t85 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t29) (t30)
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t32) (SymTerm.const 3)) (SymTerm.const 248)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t26) (SymTerm.const 7))
private def t87 : SymTerm := SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t88 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 284 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 32)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 285 0)) (SymTerm.const 4286578688)) (t32) (SymTerm.const 4294967295))
private def t89 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 289 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 96)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 287 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 64)) (t88))
private def t90 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t89)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t89) (SymTerm.const 4294967296)) (t89)
private def t91 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4294967296)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 8)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 32))
private def t92 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t5)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t5) (SymTerm.const 4294967296)) (t5)
private def t93 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t91) (t92))
private def t94 : SymTerm := SymTerm.app3 (Fn3.selp) (t8) (SymTerm.var (Var.param 84 (Width.w32))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4))))
private def t95 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t94)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t94) (SymTerm.const 4294967296)) (t94)
private def t96 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 0)
private def t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 8)
private def t98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t87) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t97)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t97) (SymTerm.const 16))))
private def t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)
private def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t99) (SymTerm.const 8)
private def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t99)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t99) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t100)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t100) (SymTerm.const 16))))
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t102) (SymTerm.const 8)
private def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t102)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t102) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t103)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t103) (SymTerm.const 16))))
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t102) (SymTerm.const 4)
private def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t105) (SymTerm.const 8)
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t105)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t105) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t106)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t106) (SymTerm.const 16))))
private def t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)
private def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t108) (SymTerm.const 8)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t108)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t108) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t109)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t109) (SymTerm.const 16))))
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t108) (SymTerm.const 4)
private def t112 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t111) (SymTerm.const 8)
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t111)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t111) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t112)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t112) (SymTerm.const 16))))
private def t114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t108) (SymTerm.const 2)
private def t115 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t114) (SymTerm.const 8)
private def t116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t114)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t114) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t115)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t115) (SymTerm.const 16))))
private def t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t114) (SymTerm.const 4)
private def t118 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t117) (SymTerm.const 8)
private def t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t117)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t117) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (t118)) (SymTerm.app2 (Fn2.cutValue 325 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t118) (SymTerm.const 16))))
private def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t98) (t101)) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t104) (t107))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t110) (t113)) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t116) (t119)))
private def t121 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t120)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t120) (SymTerm.const 4294967296)) (t120)
private def t122 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 0)))
private def t123 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t122) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t27) (t5)))
private def t124 : SymTerm := SymTerm.app2 (Fn2.cutValue 434 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t125 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t122) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t96) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t28) (t5))))
private def t126 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 8)) (SymTerm.app2 (Fn2.zbin (ZBin.tdiv) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 32))
private def t127 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.tmod) (ZTy.int)) (t126) (t30)
private def t128 : SymTerm := SymTerm.app2 (Fn2.cutValue 435 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t129 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.tdiv) (ZTy.int)) (t126) (t30)
private def t130 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.memRead 446 0))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.memRead 446 0)) (SymTerm.const 4294967296)) (SymTerm.var (Var.memRead 446 0))
private def t131 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t29) (t92))
private def t132 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t130) (SymTerm.const 1)
private def t133 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t132) (SymTerm.const 4)
private def t134 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t130)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t130) (SymTerm.const 128))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t131) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t130) (t95)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t131) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t133) (t95)))
private def t135 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.sreg (SReg.ctaidZ)))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4294967296)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t136 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t135)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t135) (SymTerm.app1 (Fn1.specElem "sz.B" (SpecElemTy.nat)) (SymTerm.const 0))))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t131) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t29) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app1 (Fn1.specElem "sz.seqlen_q" (SpecElemTy.nat)) (SymTerm.app2 (Fn2.idxCons) (t135) (SymTerm.const 0))) (SymTerm.app1 (Fn1.specElem "sz.H" (SpecElemTy.nat)) (SymTerm.const 0)))))
private def t137 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t51) (SymTerm.const 3)
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t26) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t26) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t26) (SymTerm.const 31)) (SymTerm.const 29))) (SymTerm.const 4294967288))
private def t139 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t137) (SymTerm.const 4294967232)) (t138)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t137) (SymTerm.const 32))
private def t140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t137) (SymTerm.const 8)
private def t141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t140) (SymTerm.const 4294967232)) (t138)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t140) (SymTerm.const 40))
private def t142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t137) (SymTerm.const 16)
private def t143 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t142) (SymTerm.const 4294967232)) (t138)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t142) (SymTerm.const 48))
private def t144 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t137) (SymTerm.const 24)
private def t145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t144) (SymTerm.const 4294967232)) (t138)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t144) (SymTerm.const 56))
private def t146 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t68) (SymTerm.const 3)) (SymTerm.const 4294967272)
private def t147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t146) (SymTerm.const 4294967232)) (t138)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t146) (SymTerm.const 56))
private def t148 : SymTerm := SymTerm.app1 (Fn1.pnot) (t125)
private def t149 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t41)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t41) (SymTerm.const 4294967296)) (t41)
private def t150 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t149) (SymTerm.const 1)
private def t151 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t150) (SymTerm.const 4)
private def t152 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t149)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t149) (SymTerm.const 128))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t131) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t149) (t95)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t131) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t151) (t95)))
private def t153 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t10)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t152) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t131) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t150) (SymTerm.const 4))) (t151)) (t95)))) (t136))

def summary : DlfSummary :=
  { ntid := 256
    params := [(0, Width.w32), (224, Width.w64), (88, Width.w32), (80, Width.w32), (216, Width.w64), (84, Width.w32), (72, Width.w64), (104, Width.w64), (176, Width.w32), (112, Width.w64), (96, Width.w64), (20, Width.w32), (8, Width.w64), (64, Width.w64), (56, Width.w64), (40, Width.w64), (48, Width.w64), (152, Width.w64), (160, Width.w64), (168, Width.w64), (120, Width.w64), (128, Width.w64), (136, Width.w64), (144, Width.w64), (180, Width.w32), (184, Width.w32)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
      items := [
        .op 114 104 (t17) (SyncOpSym.cpIssue (t18) (t18)) (SymTerm.const 0),
        .op 134 121 (t19) (SyncOpSym.cpIssue (t20) (t20)) (SymTerm.const 0),
        .op 155 139 (t21) (SyncOpSym.cpIssue (t22) (t22)) (SymTerm.const 0),
        .op 177 158 (t23) (SyncOpSym.cpIssue (t24) (t24)) (SymTerm.const 0),
        .op 236 214 (t36) (SyncOpSym.cpIssue (t37) (t37)) (SymTerm.const 0),
        .op 246 223 (t36) (SyncOpSym.cpIssue (t38) (t38)) (SymTerm.const 0),
        .op 259 235 (t39) (SyncOpSym.cpIssue (t40) (t40)) (SymTerm.const 0),
        .op 261 237 (t17) (SyncOpSym.cpWait (t18)) (SymTerm.const 0),
        .op 261 237 (t19) (SyncOpSym.cpWait (t20)) (SymTerm.const 0),
        .op 261 237 (t21) (SyncOpSym.cpWait (t22)) (SymTerm.const 0),
        .op 261 237 (t23) (SyncOpSym.cpWait (t24)) (SymTerm.const 0),
        .op 262 10000 (t10) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 295 20000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 300 30000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 305 40000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 309 50000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 313 60000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 327 70000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 329 80000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 331 90000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 333 100000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 335 110000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 357 120000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 361 130000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 365 140000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 369 150000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 373 160000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 444 170000 (t10) (SyncOpSym.barSync 0 (none)) (t10),
        .loop 0 470 170449 (t44) (t49) (t50) [
          .op 493 460 (t52) (SyncOpSym.cpIssue (t54) (t54)) (SymTerm.const 0),
          .op 495 462 (t56) (SyncOpSym.cpWait (t37)) (SymTerm.const 0),
          .op 495 462 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t57) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t58) (SymTerm.const 4)) (t41)) (t34))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t59) (SymTerm.const 8)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 535 500 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t51) (SymTerm.const 4)) (t41)) (t34)))) (SyncOpSym.cpIssue (t60) (t60)) (SymTerm.const 0),
          .op 537 502 (t56) (SyncOpSym.cpWait (t38)) (SymTerm.const 0),
          .op 537 502 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t57) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t58) (SymTerm.const 5)) (t41)) (t34))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t59) (SymTerm.const 9)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 575 538 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t51) (SymTerm.const 5)) (t41)) (t34)))) (SyncOpSym.cpIssue (t61) (t61)) (SymTerm.const 0),
          .op 577 540 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t39) (t55)) (SyncOpSym.cpWait (t40)) (SymTerm.const 0),
          .op 577 540 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t57) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t58) (SymTerm.const 6)) (t41)) (t34))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t59) (SymTerm.const 10)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 615 576 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t51) (SymTerm.const 6)) (t41)) (t34)))) (SyncOpSym.cpIssue (t62) (t62)) (SymTerm.const 0),
          .op 617 578 (t52) (SyncOpSym.cpWait (t54)) (SymTerm.const 0)
        ],
        .loop 0 646 170617 (t63) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t64) (SymTerm.const 1)) (t65) [
          .op 671 627 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t63) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t68) (t41))) (t35))) (SyncOpSym.cpIssue (t69) (t69)) (SymTerm.const 0),
          .op 673 629 (t56) (SyncOpSym.cpWait (t37)) (SymTerm.const 0),
          .op 673 629 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t36) (t70)) (SyncOpSym.cpWait (t38)) (SymTerm.const 0),
          .op 673 629 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t39) (t71)) (SyncOpSym.cpWait (t40)) (SymTerm.const 0),
          .op 673 629 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t72) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t74) (SymTerm.const 4)) (t41)) (t34)))) (t55))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t75) (SymTerm.const 8)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 673 629 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t72) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t74) (SymTerm.const 5)) (t41)) (t34)))) (t70))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t75) (SymTerm.const 9)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 673 629 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t72) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t74) (SymTerm.const 6)) (t41)) (t34)))) (t71))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t75) (SymTerm.const 10)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 673 629 (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 3) (SymTerm.var (Var.iter 0))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t63) (t76))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)) (SymTerm.const 12)) (SymTerm.const 11)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0)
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
  { site := 80
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 3 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t77)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t77) (SymTerm.const 4294967296)) (t77)) (SymTerm.const 4294967296))
    runs := t10
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t77) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t16) (SymTerm.const 2)) (SymTerm.const 7))]
    rawHolds := [] },
  { site := 94
    width := Width.w32
    call := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t79) (t30)
    runs := t80
    rawVals := [t82]
    rawHolds := [] },
  { site := 96
    width := Width.w32
    call := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t79) (t30)
    runs := t80
    rawVals := [t84]
    rawHolds := [] },
  { site := 205
    width := Width.w32
    call := t31
    runs := t10
    rawVals := [t82]
    rawHolds := [] },
  { site := 207
    width := Width.w32
    call := t85
    runs := t10
    rawVals := [t84]
    rawHolds := [] },
  { site := 275
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 3 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t86)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t86) (SymTerm.const 4294967296)) (t86)) (SymTerm.const 4294967296))
    runs := t10
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t86) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t32) (SymTerm.const 2)) (SymTerm.const 7))]
    rawHolds := [] },
  { site := 325
    width := Width.w32
    call := t87
    runs := t10
    rawVals := [t89]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t90)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t90) (SymTerm.const 128))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t93) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t90) (t95)))] },
  { site := 397
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 397 (Width.w32)) (t0) (SymTerm.var (Var.tid))
    runs := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 255)) (t96)))
    rawVals := [t120]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t121)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t121) (SymTerm.const 128))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t93) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t121) (t95)))] },
  { site := 428
    width := Width.w32
    call := t31
    runs := t123
    rawVals := [SymTerm.app3 (Fn3.selp) (t81) (t27) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t27) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 184 (Width.w32))))]
    rawHolds := [] },
  { site := 433
    width := Width.w32
    call := t85
    runs := t123
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t27) (t83)]
    rawHolds := [] },
  { site := 434
    width := Width.w32
    call := t124
    runs := t125
    rawVals := [t85]
    rawHolds := [SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t85)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t85) (SymTerm.const 4294967296)) (t85)) (t127)] },
  { site := 435
    width := Width.w32
    call := t128
    runs := t125
    rawVals := [t31]
    rawHolds := [SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t31)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t31) (SymTerm.const 4294967296)) (t31)) (t129)] },
  { site := 446
    width := Width.w32
    call := t41
    runs := t10
    rawVals := [SymTerm.var (Var.memRead 446 0)]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t134) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t131) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t132) (SymTerm.const 4))) (t133)) (t95)))) (t136)] },
  { site := 477
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t139)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t139) (SymTerm.const 4294967296)) (t139)) (SymTerm.const 4294967296))
    runs := t44
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t139) (SymTerm.const 992)) (SymTerm.const 5)) (t139)]
    rawHolds := [] },
  { site := 522
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t141)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t141) (SymTerm.const 4294967296)) (t141)) (SymTerm.const 4294967296))
    runs := t44
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t141) (SymTerm.const 992)) (SymTerm.const 5)) (t141)]
    rawHolds := [] },
  { site := 561
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t143)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t143) (SymTerm.const 4294967296)) (t143)) (SymTerm.const 4294967296))
    runs := t44
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t143) (SymTerm.const 992)) (SymTerm.const 5)) (t143)]
    rawHolds := [] },
  { site := 601
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t145)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t145) (SymTerm.const 4294967296)) (t145)) (SymTerm.const 4294967296))
    runs := t44
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t145) (SymTerm.const 992)) (SymTerm.const 5)) (t145)]
    rawHolds := [] },
  { site := 655
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t147)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t147) (SymTerm.const 4294967296)) (t147)) (SymTerm.const 4294967296))
    runs := t63
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t147) (SymTerm.const 992)) (SymTerm.const 5)) (t147)]
    rawHolds := [] }
  ]
    cutFacts := [
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t1)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t1) (SymTerm.const 4294967296)),
    SymTerm.const 1,
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t1) (SymTerm.var (Var.sreg (SReg.ctaidZ))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t4)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t4) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t2) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t4) (SymTerm.var (Var.sreg (SReg.ctaidX)))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t128)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t128) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t128)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t128) (SymTerm.const 4294967296)) (t128)) (t129),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t148) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t128) (t31)),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t124)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t124) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t124)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t124) (SymTerm.const 4294967296)) (t124)) (t127),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t148) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t124) (t85)),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t41)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t41) (SymTerm.const 4294967296)),
    t153
  ]
    hasDynamicObjects := true }

end FA_3.FlashAttnFwdCombine.«621653f9b3».DLF
