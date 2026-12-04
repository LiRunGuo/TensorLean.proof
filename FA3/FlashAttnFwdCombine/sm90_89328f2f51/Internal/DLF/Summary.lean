import Lowered.CUDA.flash_attention_3.src.hopper.flash_fwd_combine.sm90.flash_fwd_combine
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_3.FlashAttnFwdCombine.«89328f2f51».DLF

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
private def t8 : SymTerm := SymTerm.app1 (Fn1.pnot) (t7)
private def t9 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.const 0)
private def t10 : SymTerm := SymTerm.app3 (Fn3.selp) (t9) (SymTerm.var (Var.param 84 (Width.w32))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 4))))
private def t11 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 2))
private def t12 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (t8)) (t11)
private def t13 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t4) (SymTerm.const 3)
private def t14 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t14) (SymTerm.const 29))
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t15) (SymTerm.const 4294967288))
private def t17 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (t16)) (t5)))
private def t18 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t15) (SymTerm.const 3)
private def t19 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t17) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t18) (t10))
private def t20 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 0) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t14) (SymTerm.const 27))
private def t22 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t21) (SymTerm.const 5)
private def t23 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 3)
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t23) (t22)
private def t25 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t24)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t24) (SymTerm.const 4294967296)) (t24)
private def t26 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 176 (Width.w32)))
private def t27 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t25) (t26)
private def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t21) (SymTerm.const 4294967264))
private def t29 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t28) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 20 (Width.w32))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 7)))
private def t30 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (t22)) (t5)) (t27) (SymTerm.const 4294967295)) (SymTerm.const 0)) (t29)
private def t31 : SymTerm := SymTerm.app1 (Fn1.pnot) (t30)
private def t32 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (t31)
private def t33 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t34 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 2) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t35 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 3)) (t30)))
private def t36 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 3) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t37 : SymTerm := SymTerm.app2 (Fn2.cutValue 331 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t38 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t37) (SymTerm.const 0)))
private def t39 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t37) (SymTerm.const 3)
private def t40 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t38) (SymTerm.app1 (Fn1.pnot) (t39))
private def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t37) (SymTerm.const 1)
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t41) (SymTerm.const 3)
private def t43 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t41) (t42)) (SymTerm.const 4294967292))
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 4)
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t44) (SymTerm.const 1)
private def t46 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 4)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-4)) (t44))) (SymTerm.const (-2147483648)))
private def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)
private def t48 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t47) (SymTerm.const 3)) (t37)) (t30)))
private def t49 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 9)
private def t50 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t49) (SymTerm.const 4)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t51 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
private def t52 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t32) (t51)
private def t53 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 1) (SymTerm.var (Var.iter 0))
private def t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1))) (SymTerm.const 4)
private def t55 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 9)
private def t56 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t49) (SymTerm.const 5)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t57 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t49) (SymTerm.const 6)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t58 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t49) (SymTerm.const 7)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t59 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t38) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t42) (SymTerm.const 0)))
private def t60 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t42) (SymTerm.const 4294967295))
private def t61 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t60) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t60) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t60) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t60))) (SymTerm.const (-2147483648)))
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (t45) (SymTerm.const 1)) (SymTerm.const 4)) (SymTerm.const 4))) (SymTerm.const 3)
private def t63 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t62)
private def t64 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t63) (SymTerm.var (Var.iter 0)))
private def t65 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t49) (SymTerm.const 8)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t66 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def t67 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)
private def t68 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (SymTerm.const 0) (t45))
private def t69 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t45) (SymTerm.const 1)
private def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t69) (SymTerm.const 4)
private def t71 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t69) (SymTerm.const 9)
private def t72 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t63) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-3))))) (t37))) (t31)
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t23) (t16)
private def t74 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t73)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t73) (SymTerm.const 4294967296)) (t73)
private def t75 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t13) (t5)))
private def t76 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.const 1)
private def t77 : SymTerm := SymTerm.app3 (Fn3.selp) (t76) (t13) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t13) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 184 (Width.w32))))
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t18) (SymTerm.const 3)) (SymTerm.const 248)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7))
private def t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t23)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t23) (SymTerm.const 4294967296)) (t23)) (t26))
private def t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t13) (t79)
private def t81 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t25) (t26)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t28) (SymTerm.const 3)) (SymTerm.const 248)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 7))
private def t83 : SymTerm := SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t84 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 201 0)) (SymTerm.const 4286578688)) (t28) (SymTerm.const 4294967295)
private def t85 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t84)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t84) (SymTerm.const 4294967296)) (t84)
private def t86 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4294967296)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 8)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 32))
private def t87 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t5)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t5) (SymTerm.const 4294967296)) (t5)
private def t88 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t86) (t87))
private def t89 : SymTerm := SymTerm.app3 (Fn3.selp) (t9) (SymTerm.var (Var.param 84 (Width.w32))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4))))
private def t90 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t89)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t89) (SymTerm.const 4294967296)) (t89)
private def t91 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t28) (SymTerm.const 0)
private def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 8)
private def t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t83) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t92)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t92) (SymTerm.const 16))))
private def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)
private def t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t94) (SymTerm.const 8)
private def t96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t94)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t94) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t95)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t95) (SymTerm.const 16))))
private def t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)
private def t98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t97) (SymTerm.const 8)
private def t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t97)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t97) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t98)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t98) (SymTerm.const 16))))
private def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t97) (SymTerm.const 4)
private def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t100) (SymTerm.const 8)
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t100)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t100) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t101)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t101) (SymTerm.const 16))))
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)
private def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t103) (SymTerm.const 8)
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t103)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t103) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t104)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t104) (SymTerm.const 16))))
private def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t103) (SymTerm.const 4)
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t106) (SymTerm.const 8)
private def t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t106)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t106) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t107)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t107) (SymTerm.const 16))))
private def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t103) (SymTerm.const 2)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t109) (SymTerm.const 8)
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t109)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t109) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t110)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t110) (SymTerm.const 16))))
private def t112 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t109) (SymTerm.const 4)
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t112) (SymTerm.const 8)
private def t114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t112)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t112) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (t113)) (SymTerm.app2 (Fn2.cutValue 229 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t113) (SymTerm.const 16))))
private def t115 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t93) (t96)) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t99) (t102))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t105) (t108)) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t111) (t114)))
private def t116 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t115)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t115) (SymTerm.const 4294967296)) (t115)
private def t117 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 0)))
private def t118 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t117) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t23) (t5)))
private def t119 : SymTerm := SymTerm.app2 (Fn2.cutValue 319 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t120 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t117) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t91) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t24) (t5))))
private def t121 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 8)) (SymTerm.app2 (Fn2.zbin (ZBin.tdiv) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 32))
private def t122 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.tmod) (ZTy.int)) (t121) (t26)
private def t123 : SymTerm := SymTerm.app2 (Fn2.cutValue 320 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t124 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.tdiv) (ZTy.int)) (t121) (t26)
private def t125 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 2)) (SymTerm.const 1024)
private def t126 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w32 }) (t125) (SymTerm.const 1024)
private def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t126) (SymTerm.const 2)) (SymTerm.const 1)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t126) (SymTerm.const 3)) (SymTerm.const 1)) (SymTerm.const 6))
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w32 }) (t127) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t126) (SymTerm.const 4)) (SymTerm.const 1)) (SymTerm.const 7))
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t128) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t128) (SymTerm.const 31)) (SymTerm.const 27))
private def t130 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t128) (SymTerm.const 255)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t128) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t129) (SymTerm.const 4294967264))) (SymTerm.const 0))
private def t131 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (t130))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t128) (SymTerm.const 256))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t129) (SymTerm.const 5)) (SymTerm.const 2)) (SymTerm.const 1024)) (t125))
private def t132 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t12) (t12)) (t3)) (t8)) (t11)) (t131)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t128) (SymTerm.var (Var.tid))) (t131))
private def t133 : SymTerm := SymTerm.app3 (Fn3.selp) (t132) (SymTerm.app2 (Fn2.cutValue 282 (Width.w32)) (t0) (t128)) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t125))
private def t134 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t133)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t133) (SymTerm.const 4294967296)) (t133)
private def t135 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t25) (t87))
private def t136 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t134) (SymTerm.const 1)
private def t137 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t136) (SymTerm.const 4)
private def t138 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t134)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t134) (SymTerm.const 32))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t135) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t134) (t90)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t135) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t137) (t90)))
private def t139 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.sreg (SReg.ctaidZ)))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4294967296)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t140 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t139)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t139) (SymTerm.app1 (Fn1.specElem "sz.B" (SpecElemTy.nat)) (SymTerm.const 0))))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t135) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t25) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app1 (Fn1.specElem "sz.seqlen_q" (SpecElemTy.nat)) (SymTerm.app2 (Fn2.idxCons) (t139) (SymTerm.const 0))) (SymTerm.app1 (Fn1.specElem "sz.H" (SpecElemTy.nat)) (SymTerm.const 0)))))
private def t141 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t47) (SymTerm.const 3)
private def t142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t22) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t22) (SymTerm.const 31)) (SymTerm.const 29))) (SymTerm.const 4294967288))
private def t143 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t141) (SymTerm.const 4294967232)) (t142)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t141) (SymTerm.const 32))
private def t144 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t141) (SymTerm.const 8)
private def t145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t144) (SymTerm.const 4294967232)) (t142)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t144) (SymTerm.const 40))
private def t146 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t141) (SymTerm.const 16)
private def t147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t146) (SymTerm.const 4294967232)) (t142)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t146) (SymTerm.const 48))
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t141) (SymTerm.const 24)
private def t149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t148) (SymTerm.const 4294967232)) (t142)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t148) (SymTerm.const 56))
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t64) (SymTerm.const 3)) (SymTerm.const 4294967272)
private def t151 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t150) (SymTerm.const 4294967232)) (t142)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t150) (SymTerm.const 56))
private def t152 : SymTerm := SymTerm.app1 (Fn1.pnot) (t120)
private def t153 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t37)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t37) (SymTerm.const 4294967296)) (t37)
private def t154 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t153) (SymTerm.const 1)
private def t155 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t154) (SymTerm.const 4)
private def t156 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t153)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t153) (SymTerm.const 32))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t135) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t153) (t90)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t135) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t155) (t90)))
private def t157 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t12)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t156) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t135) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t154) (SymTerm.const 4))) (t155)) (t90)))) (t140))

def summary : DlfSummary :=
  { ntid := 256
    params := [(0, Width.w32), (224, Width.w64), (88, Width.w32), (80, Width.w32), (216, Width.w64), (84, Width.w32), (72, Width.w64), (112, Width.w64), (96, Width.w64), (104, Width.w64), (176, Width.w32), (20, Width.w32), (8, Width.w64), (64, Width.w64), (56, Width.w64), (40, Width.w64), (48, Width.w64), (152, Width.w64), (160, Width.w64), (168, Width.w64), (120, Width.w64), (128, Width.w64), (136, Width.w64), (144, Width.w64), (180, Width.w32), (184, Width.w32)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
      items := [
        .op 109 99 (t19) (SyncOpSym.cpIssue (t20) (t20)) (SymTerm.const 0),
        .op 163 150 (t32) (SyncOpSym.cpIssue (t33) (t33)) (SymTerm.const 0),
        .op 173 159 (t32) (SyncOpSym.cpIssue (t34) (t34)) (SymTerm.const 0),
        .op 186 171 (t35) (SyncOpSym.cpIssue (t36) (t36)) (SymTerm.const 0),
        .op 188 173 (t19) (SyncOpSym.cpWait (t20)) (SymTerm.const 0),
        .op 189 10000 (t12) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 206 20000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 211 30000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 216 40000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 220 50000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 225 60000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 230 70000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 232 80000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 234 90000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 236 100000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 238 110000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 248 120000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 252 130000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 256 140000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 260 150000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 264 160000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 329 170000 (t12) (SyncOpSym.barSync 0 (none)) (t12),
        .loop 0 355 170343 (t40) (t45) (t46) [
          .op 378 354 (t48) (SyncOpSym.cpIssue (t50) (t50)) (SymTerm.const 0),
          .op 380 356 (t52) (SyncOpSym.cpWait (t33)) (SymTerm.const 0),
          .op 380 356 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t53) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t54) (SymTerm.const 4)) (t37)) (t30))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t55) (SymTerm.const 5)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 420 394 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t47) (SymTerm.const 4)) (t37)) (t30)))) (SyncOpSym.cpIssue (t56) (t56)) (SymTerm.const 0),
          .op 422 396 (t52) (SyncOpSym.cpWait (t34)) (SymTerm.const 0),
          .op 422 396 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t53) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t54) (SymTerm.const 5)) (t37)) (t30))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t55) (SymTerm.const 6)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 460 432 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t47) (SymTerm.const 5)) (t37)) (t30)))) (SyncOpSym.cpIssue (t57) (t57)) (SymTerm.const 0),
          .op 462 434 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t35) (t51)) (SyncOpSym.cpWait (t36)) (SymTerm.const 0),
          .op 462 434 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t53) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t54) (SymTerm.const 6)) (t37)) (t30))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t55) (SymTerm.const 7)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 500 470 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t47) (SymTerm.const 6)) (t37)) (t30)))) (SyncOpSym.cpIssue (t58) (t58)) (SymTerm.const 0),
          .op 502 472 (t48) (SyncOpSym.cpWait (t50)) (SymTerm.const 0)
        ],
        .loop 0 531 170511 (t59) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t60) (SymTerm.const 1)) (t61) [
          .op 556 521 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t59) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t64) (t37))) (t31))) (SyncOpSym.cpIssue (t65) (t65)) (SymTerm.const 0),
          .op 558 523 (t52) (SyncOpSym.cpWait (t33)) (SymTerm.const 0),
          .op 558 523 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t32) (t66)) (SyncOpSym.cpWait (t34)) (SymTerm.const 0),
          .op 558 523 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t35) (t67)) (SyncOpSym.cpWait (t36)) (SymTerm.const 0),
          .op 558 523 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t68) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t70) (SymTerm.const 4)) (t37)) (t30)))) (t51))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t71) (SymTerm.const 5)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 558 523 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t68) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t70) (SymTerm.const 5)) (t37)) (t30)))) (t66))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t71) (SymTerm.const 6)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 558 523 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t68) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t40) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t70) (SymTerm.const 6)) (t37)) (t30)))) (t67))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t71) (SymTerm.const 7)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 558 523 (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 3) (SymTerm.var (Var.iter 0))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t59) (t72))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)) (SymTerm.const 9)) (SymTerm.const 8)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0)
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
  { site := 82
    width := Width.w32
    call := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t74) (t26)
    runs := t75
    rawVals := [t77]
    rawHolds := [] },
  { site := 89
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 3 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t78)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t78) (SymTerm.const 4294967296)) (t78)) (SymTerm.const 4294967296))
    runs := t17
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t78) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t18) (SymTerm.const 2)) (SymTerm.const 7))]
    rawHolds := [] },
  { site := 94
    width := Width.w32
    call := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t74) (t26)
    runs := t75
    rawVals := [t80]
    rawHolds := [] },
  { site := 132
    width := Width.w32
    call := t27
    runs := t12
    rawVals := [t77]
    rawHolds := [] },
  { site := 134
    width := Width.w32
    call := t81
    runs := t12
    rawVals := [t80]
    rawHolds := [] },
  { site := 196
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 3 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t82)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t82) (SymTerm.const 4294967296)) (t82)) (SymTerm.const 4294967296))
    runs := t12
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t82) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t28) (SymTerm.const 2)) (SymTerm.const 7))]
    rawHolds := [] },
  { site := 229
    width := Width.w32
    call := t83
    runs := t12
    rawVals := [t84]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t85)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t85) (SymTerm.const 32))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t88) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t85) (t90)))] },
  { site := 282
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 282 (Width.w32)) (t0) (SymTerm.var (Var.tid))
    runs := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 255)) (t91)))
    rawVals := [t115]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t116)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t116) (SymTerm.const 32))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t88) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t116) (t90)))] },
  { site := 313
    width := Width.w32
    call := t27
    runs := t118
    rawVals := [SymTerm.app3 (Fn3.selp) (t76) (t23) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t23) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 184 (Width.w32))))]
    rawHolds := [] },
  { site := 318
    width := Width.w32
    call := t81
    runs := t118
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t23) (t79)]
    rawHolds := [] },
  { site := 319
    width := Width.w32
    call := t119
    runs := t120
    rawVals := [t81]
    rawHolds := [SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t81)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t81) (SymTerm.const 4294967296)) (t81)) (t122)] },
  { site := 320
    width := Width.w32
    call := t123
    runs := t120
    rawVals := [t27]
    rawHolds := [SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t27)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t27) (SymTerm.const 4294967296)) (t27)) (t124)] },
  { site := 331
    width := Width.w32
    call := t37
    runs := t12
    rawVals := [t133]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t138) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t135) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t136) (SymTerm.const 4))) (t137)) (t90)))) (t140)] },
  { site := 362
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t143)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t143) (SymTerm.const 4294967296)) (t143)) (SymTerm.const 4294967296))
    runs := t40
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t143) (SymTerm.const 992)) (SymTerm.const 5)) (t143)]
    rawHolds := [] },
  { site := 407
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t145)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t145) (SymTerm.const 4294967296)) (t145)) (SymTerm.const 4294967296))
    runs := t40
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t145) (SymTerm.const 992)) (SymTerm.const 5)) (t145)]
    rawHolds := [] },
  { site := 446
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t147)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t147) (SymTerm.const 4294967296)) (t147)) (SymTerm.const 4294967296))
    runs := t40
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t147) (SymTerm.const 992)) (SymTerm.const 5)) (t147)]
    rawHolds := [] },
  { site := 486
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t149)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t149) (SymTerm.const 4294967296)) (t149)) (SymTerm.const 4294967296))
    runs := t40
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t149) (SymTerm.const 992)) (SymTerm.const 5)) (t149)]
    rawHolds := [] },
  { site := 540
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t151)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t151) (SymTerm.const 4294967296)) (t151)) (SymTerm.const 4294967296))
    runs := t59
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t151) (SymTerm.const 992)) (SymTerm.const 5)) (t151)]
    rawHolds := [] }
  ]
    cutFacts := [
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t1)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t1) (SymTerm.const 4294967296)),
    SymTerm.const 1,
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t1) (SymTerm.var (Var.sreg (SReg.ctaidZ))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t4)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t4) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t2) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t4) (SymTerm.var (Var.sreg (SReg.ctaidX)))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t123)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t123) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t123)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t123) (SymTerm.const 4294967296)) (t123)) (t124),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t152) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t123) (t27)),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t119)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t119) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t119)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t119) (SymTerm.const 4294967296)) (t119)) (t122),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t152) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t119) (t81)),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t37)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t37) (SymTerm.const 4294967296)),
    t157
  ]
    hasDynamicObjects := true }

end FA_3.FlashAttnFwdCombine.«89328f2f51».DLF
