import Lowered.CUDA.flash_attention_3.src.hopper.flash_fwd_combine.sm90.flash_fwd_combine
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_3.FlashAttnFwdCombine.«36bef9c8df».DLF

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
private def t25 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t16) (SymTerm.const 128)) (t9))
private def t26 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t27 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t16) (SymTerm.const 160)) (t9))
private def t28 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 5) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t29 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t16) (SymTerm.const 192)) (t9))
private def t30 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 6) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t31 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t16) (SymTerm.const 224)) (t9))
private def t32 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 7) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t12) (SymTerm.const 27))
private def t34 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t33) (SymTerm.const 5)
private def t35 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 3)
private def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t35) (t34)
private def t37 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t36)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t36) (SymTerm.const 4294967296)) (t36)
private def t38 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 176 (Width.w32)))
private def t39 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t37) (t38)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t33) (SymTerm.const 4294967264))
private def t41 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t40) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 20 (Width.w32))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 7)))
private def t42 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (t34)) (t5)) (t39) (SymTerm.const 4294967295)) (SymTerm.const 0)) (t41)
private def t43 : SymTerm := SymTerm.app1 (Fn1.pnot) (t42)
private def t44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (t43)
private def t45 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 8) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t46 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 9) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t47 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 3)) (t42)))
private def t48 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 10) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t49 : SymTerm := SymTerm.app2 (Fn2.cutValue 541 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t49) (SymTerm.const 0)))
private def t51 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t49) (SymTerm.const 3)
private def t52 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (SymTerm.app1 (Fn1.pnot) (t51))
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t49) (SymTerm.const 1)
private def t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t53) (SymTerm.const 3)
private def t55 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t53) (t54)) (SymTerm.const 4294967292))
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t55) (SymTerm.const 4)
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t56) (SymTerm.const 1)
private def t58 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t55) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t55) (SymTerm.const 4)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t55) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-4)) (t56))) (SymTerm.const (-2147483648)))
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)
private def t60 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t59) (SymTerm.const 3)) (t49)) (t42)))
private def t61 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 16)
private def t62 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t61) (SymTerm.const 11)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t63 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
private def t64 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (t63)
private def t65 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 1) (SymTerm.var (Var.iter 0))
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1))) (SymTerm.const 4)
private def t67 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 16)
private def t68 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t61) (SymTerm.const 12)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t69 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t61) (SymTerm.const 13)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t70 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t61) (SymTerm.const 14)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t71 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t54) (SymTerm.const 0)))
private def t72 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t54) (SymTerm.const 4294967295))
private def t73 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t72) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t72) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t72) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t72))) (SymTerm.const (-2147483648)))
private def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t51) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (t57) (SymTerm.const 1)) (SymTerm.const 4)) (SymTerm.const 4))) (SymTerm.const 3)
private def t75 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t74)
private def t76 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t75) (SymTerm.var (Var.iter 0)))
private def t77 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t61) (SymTerm.const 15)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t78 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def t79 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)
private def t80 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (SymTerm.const 0) (t57))
private def t81 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t57) (SymTerm.const 1)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t81) (SymTerm.const 4)
private def t83 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t81) (SymTerm.const 16)
private def t84 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t75) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-3))))) (t49))) (t43)
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t13) (SymTerm.const 248)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7))
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t35) (t14)
private def t87 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t86)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t86) (SymTerm.const 4294967296)) (t86)
private def t88 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t11) (t5)))
private def t89 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.const 1)
private def t90 : SymTerm := SymTerm.app3 (Fn3.selp) (t89) (t11) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t11) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 184 (Width.w32))))
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t35)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t35) (SymTerm.const 4294967296)) (t35)) (t38))
private def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t11) (t91)
private def t93 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t37) (t38)
private def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t40) (SymTerm.const 3)) (SymTerm.const 248)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t34) (SymTerm.const 7))
private def t95 : SymTerm := SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t96 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 335 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 32)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 336 0)) (SymTerm.const 4286578688)) (t40) (SymTerm.const 4294967295))
private def t97 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 340 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 96)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 338 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 64)) (t96))
private def t98 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 344 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 160)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 342 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 128)) (t97))
private def t99 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 348 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 224)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.ne) true (FTy.f32) false) (SymTerm.var (Var.memRead 346 0)) (SymTerm.const 4286578688)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 192)) (t98))
private def t100 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t99)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t99) (SymTerm.const 4294967296)) (t99)
private def t101 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4294967296)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 8)) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 32))
private def t102 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t5)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t5) (SymTerm.const 4294967296)) (t5)
private def t103 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t101) (t102))
private def t104 : SymTerm := SymTerm.app3 (Fn3.selp) (t8) (SymTerm.var (Var.param 84 (Width.w32))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4))))
private def t105 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t104)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t104) (SymTerm.const 4294967296)) (t104)
private def t106 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 0)
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 8)
private def t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t95) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t107)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t107) (SymTerm.const 16))))
private def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t109) (SymTerm.const 8)
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t109)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t109) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t110)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t110) (SymTerm.const 16))))
private def t112 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t112) (SymTerm.const 8)
private def t114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t112)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t112) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t113)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t113) (SymTerm.const 16))))
private def t115 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t112) (SymTerm.const 4)
private def t116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t115) (SymTerm.const 8)
private def t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t115)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t115) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t116)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t116) (SymTerm.const 16))))
private def t118 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)
private def t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t118) (SymTerm.const 8)
private def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t118)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t118) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t119)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t119) (SymTerm.const 16))))
private def t121 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t118) (SymTerm.const 4)
private def t122 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t121) (SymTerm.const 8)
private def t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t121)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t121) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t122)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t122) (SymTerm.const 16))))
private def t124 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t118) (SymTerm.const 2)
private def t125 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t124) (SymTerm.const 8)
private def t126 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t124)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t124) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t125)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t125) (SymTerm.const 16))))
private def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t124) (SymTerm.const 4)
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t127) (SymTerm.const 8)
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t127)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t127) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (t128)) (SymTerm.app2 (Fn2.cutValue 396 (Width.w32)) (t0) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t128) (SymTerm.const 16))))
private def t130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t108) (t111)) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t114) (t117))) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t120) (t123)) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t126) (t129)))
private def t131 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t130)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t130) (SymTerm.const 4294967296)) (t130)
private def t132 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 0)))
private def t133 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t132) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t35) (t5)))
private def t134 : SymTerm := SymTerm.app2 (Fn2.cutValue 529 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t135 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t132) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t106) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t36) (t5))))
private def t136 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 8)) (SymTerm.app2 (Fn2.zbin (ZBin.tdiv) (ZTy.int)) (SymTerm.var (Var.tid)) (SymTerm.const 32))
private def t137 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.tmod) (ZTy.int)) (t136) (t38)
private def t138 : SymTerm := SymTerm.app2 (Fn2.cutValue 530 (Width.w32)) (t0) (SymTerm.var (Var.tid))
private def t139 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.tdiv) (ZTy.int)) (t136) (t38)
private def t140 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.memRead 541 0))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.memRead 541 0)) (SymTerm.const 4294967296)) (SymTerm.var (Var.memRead 541 0))
private def t141 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t37) (t102))
private def t142 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t140) (SymTerm.const 1)
private def t143 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t142) (SymTerm.const 4)
private def t144 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t140)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t140) (SymTerm.const 256))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t141) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t140) (t105)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t141) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t143) (t105)))
private def t145 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (SymTerm.var (Var.sreg (SReg.ctaidZ)))) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4294967296)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t146 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t145)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t145) (SymTerm.app1 (Fn1.specElem "sz.B" (SpecElemTy.nat)) (SymTerm.const 0))))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t141) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t37) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app1 (Fn1.specElem "sz.seqlen_q" (SpecElemTy.nat)) (SymTerm.app2 (Fn2.idxCons) (t145) (SymTerm.const 0))) (SymTerm.app1 (Fn1.specElem "sz.H" (SpecElemTy.nat)) (SymTerm.const 0)))))
private def t147 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t59) (SymTerm.const 3)
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t34) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t34) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t34) (SymTerm.const 31)) (SymTerm.const 29))) (SymTerm.const 4294967288))
private def t149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t147) (SymTerm.const 4294967232)) (t148)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t147) (SymTerm.const 32))
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t147) (SymTerm.const 8)
private def t151 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t150) (SymTerm.const 4294967232)) (t148)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t150) (SymTerm.const 40))
private def t152 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t147) (SymTerm.const 16)
private def t153 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t152) (SymTerm.const 4294967232)) (t148)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t152) (SymTerm.const 48))
private def t154 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t147) (SymTerm.const 24)
private def t155 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t154) (SymTerm.const 4294967232)) (t148)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t154) (SymTerm.const 56))
private def t156 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t76) (SymTerm.const 3)) (SymTerm.const 4294967272)
private def t157 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t156) (SymTerm.const 4294967232)) (t148)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t156) (SymTerm.const 56))
private def t158 : SymTerm := SymTerm.app1 (Fn1.pnot) (t135)
private def t159 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t49)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t49) (SymTerm.const 4294967296)) (t49)
private def t160 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t159) (SymTerm.const 1)
private def t161 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t160) (SymTerm.const 4)
private def t162 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t159)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t159) (SymTerm.const 256))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t141) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t159) (t105)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t141) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t161) (t105)))
private def t163 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t10)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t162) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t141) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t160) (SymTerm.const 4))) (t161)) (t105)))) (t146))

def summary : DlfSummary :=
  { ntid := 256
    params := [(0, Width.w32), (224, Width.w64), (88, Width.w32), (80, Width.w32), (216, Width.w64), (84, Width.w32), (72, Width.w64), (104, Width.w64), (176, Width.w32), (112, Width.w64), (96, Width.w64), (20, Width.w32), (8, Width.w64), (64, Width.w64), (56, Width.w64), (40, Width.w64), (48, Width.w64), (152, Width.w64), (160, Width.w64), (168, Width.w64), (120, Width.w64), (128, Width.w64), (136, Width.w64), (144, Width.w64), (180, Width.w32), (184, Width.w32)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
      items := [
        .op 114 104 (t17) (SyncOpSym.cpIssue (t18) (t18)) (SymTerm.const 0),
        .op 133 120 (t19) (SyncOpSym.cpIssue (t20) (t20)) (SymTerm.const 0),
        .op 152 136 (t21) (SyncOpSym.cpIssue (t22) (t22)) (SymTerm.const 0),
        .op 173 154 (t23) (SyncOpSym.cpIssue (t24) (t24)) (SymTerm.const 0),
        .op 187 165 (t25) (SyncOpSym.cpIssue (t26) (t26)) (SymTerm.const 0),
        .op 201 176 (t27) (SyncOpSym.cpIssue (t28) (t28)) (SymTerm.const 0),
        .op 215 187 (t29) (SyncOpSym.cpIssue (t30) (t30)) (SymTerm.const 0),
        .op 233 202 (t31) (SyncOpSym.cpIssue (t32) (t32)) (SymTerm.const 0),
        .op 287 253 (t44) (SyncOpSym.cpIssue (t45) (t45)) (SymTerm.const 0),
        .op 297 262 (t44) (SyncOpSym.cpIssue (t46) (t46)) (SymTerm.const 0),
        .op 310 274 (t47) (SyncOpSym.cpIssue (t48) (t48)) (SymTerm.const 0),
        .op 312 276 (t17) (SyncOpSym.cpWait (t18)) (SymTerm.const 0),
        .op 312 276 (t19) (SyncOpSym.cpWait (t20)) (SymTerm.const 0),
        .op 312 276 (t21) (SyncOpSym.cpWait (t22)) (SymTerm.const 0),
        .op 312 276 (t23) (SyncOpSym.cpWait (t24)) (SymTerm.const 0),
        .op 312 276 (t25) (SyncOpSym.cpWait (t26)) (SymTerm.const 0),
        .op 312 276 (t27) (SyncOpSym.cpWait (t28)) (SymTerm.const 0),
        .op 312 276 (t29) (SyncOpSym.cpWait (t30)) (SymTerm.const 0),
        .op 312 276 (t31) (SyncOpSym.cpWait (t32)) (SymTerm.const 0),
        .op 313 10000 (t10) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 354 20000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 359 30000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 364 40000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 368 50000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 372 60000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 398 70000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 400 80000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 402 90000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 404 100000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 406 110000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 444 120000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 448 130000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 452 140000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 456 150000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 460 160000 (t10) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 539 170000 (t10) (SyncOpSym.barSync 0 (none)) (t10),
        .loop 0 565 170532 (t52) (t57) (t58) [
          .op 588 543 (t60) (SyncOpSym.cpIssue (t62) (t62)) (SymTerm.const 0),
          .op 590 545 (t64) (SyncOpSym.cpWait (t45)) (SymTerm.const 0),
          .op 590 545 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t65) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t66) (SymTerm.const 4)) (t49)) (t42))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t67) (SymTerm.const 12)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 630 583 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t59) (SymTerm.const 4)) (t49)) (t42)))) (SyncOpSym.cpIssue (t68) (t68)) (SymTerm.const 0),
          .op 632 585 (t64) (SyncOpSym.cpWait (t46)) (SymTerm.const 0),
          .op 632 585 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t65) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t66) (SymTerm.const 5)) (t49)) (t42))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t67) (SymTerm.const 13)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 670 621 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t59) (SymTerm.const 5)) (t49)) (t42)))) (SyncOpSym.cpIssue (t69) (t69)) (SymTerm.const 0),
          .op 672 623 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t47) (t63)) (SyncOpSym.cpWait (t48)) (SymTerm.const 0),
          .op 672 623 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t65) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t66) (SymTerm.const 6)) (t49)) (t42))))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t67) (SymTerm.const 14)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 710 659 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t59) (SymTerm.const 6)) (t49)) (t42)))) (SyncOpSym.cpIssue (t70) (t70)) (SymTerm.const 0),
          .op 712 661 (t60) (SyncOpSym.cpWait (t62)) (SymTerm.const 0)
        ],
        .loop 0 741 170700 (t71) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t72) (SymTerm.const 1)) (t73) [
          .op 766 710 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t71) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t76) (t49))) (t43))) (SyncOpSym.cpIssue (t77) (t77)) (SymTerm.const 0),
          .op 768 712 (t64) (SyncOpSym.cpWait (t45)) (SymTerm.const 0),
          .op 768 712 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (t78)) (SyncOpSym.cpWait (t46)) (SymTerm.const 0),
          .op 768 712 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t47) (t79)) (SyncOpSym.cpWait (t48)) (SymTerm.const 0),
          .op 768 712 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t80) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t82) (SymTerm.const 4)) (t49)) (t42)))) (t63))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t83) (SymTerm.const 12)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 768 712 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t80) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t82) (SymTerm.const 5)) (t49)) (t42)))) (t78))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t83) (SymTerm.const 13)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 768 712 (SymTerm.app2 (Fn2.pbin (PBin.and)) (t80) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t52) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t82) (SymTerm.const 6)) (t49)) (t42)))) (t79))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t83) (SymTerm.const 14)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 768 712 (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 3) (SymTerm.var (Var.iter 0))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t71) (t84))) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)) (SymTerm.const 16)) (SymTerm.const 15)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0)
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
    call := SymTerm.app1 (Fn1.swizzle 3 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t85)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t85) (SymTerm.const 4294967296)) (t85)) (SymTerm.const 4294967296))
    runs := t10
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t85) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t16) (SymTerm.const 2)) (SymTerm.const 7))]
    rawHolds := [] },
  { site := 94
    width := Width.w32
    call := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t87) (t38)
    runs := t88
    rawVals := [t90]
    rawHolds := [] },
  { site := 96
    width := Width.w32
    call := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t87) (t38)
    runs := t88
    rawVals := [t92]
    rawHolds := [] },
  { site := 256
    width := Width.w32
    call := t39
    runs := t10
    rawVals := [t90]
    rawHolds := [] },
  { site := 258
    width := Width.w32
    call := t93
    runs := t10
    rawVals := [t92]
    rawHolds := [] },
  { site := 326
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 3 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t94)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t94) (SymTerm.const 4294967296)) (t94)) (SymTerm.const 4294967296))
    runs := t10
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t94) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t40) (SymTerm.const 2)) (SymTerm.const 7))]
    rawHolds := [] },
  { site := 396
    width := Width.w32
    call := t95
    runs := t10
    rawVals := [t99]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t100)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t100) (SymTerm.const 256))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t103) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t100) (t105)))] },
  { site := 492
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 492 (Width.w32)) (t0) (SymTerm.var (Var.tid))
    runs := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 255)) (t106)))
    rawVals := [t130]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const (-1)) (t131)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t131) (SymTerm.const 256))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t103) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t131) (t105)))] },
  { site := 523
    width := Width.w32
    call := t39
    runs := t133
    rawVals := [SymTerm.app3 (Fn3.selp) (t89) (t35) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (t35) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 184 (Width.w32))))]
    rawHolds := [] },
  { site := 528
    width := Width.w32
    call := t93
    runs := t133
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t35) (t91)]
    rawHolds := [] },
  { site := 529
    width := Width.w32
    call := t134
    runs := t135
    rawVals := [t93]
    rawHolds := [SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t93)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t93) (SymTerm.const 4294967296)) (t93)) (t137)] },
  { site := 530
    width := Width.w32
    call := t138
    runs := t135
    rawVals := [t39]
    rawHolds := [SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t39)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t39) (SymTerm.const 4294967296)) (t39)) (t139)] },
  { site := 541
    width := Width.w32
    call := t49
    runs := t10
    rawVals := [SymTerm.var (Var.memRead 541 0)]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t144) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t141) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t142) (SymTerm.const 4))) (t143)) (t105)))) (t146)] },
  { site := 572
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t149)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t149) (SymTerm.const 4294967296)) (t149)) (SymTerm.const 4294967296))
    runs := t52
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t149) (SymTerm.const 992)) (SymTerm.const 5)) (t149)]
    rawHolds := [] },
  { site := 617
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t151)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t151) (SymTerm.const 4294967296)) (t151)) (SymTerm.const 4294967296))
    runs := t52
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t151) (SymTerm.const 992)) (SymTerm.const 5)) (t151)]
    rawHolds := [] },
  { site := 656
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t153)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t153) (SymTerm.const 4294967296)) (t153)) (SymTerm.const 4294967296))
    runs := t52
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t153) (SymTerm.const 992)) (SymTerm.const 5)) (t153)]
    rawHolds := [] },
  { site := 696
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t155)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t155) (SymTerm.const 4294967296)) (t155)) (SymTerm.const 4294967296))
    runs := t52
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t155) (SymTerm.const 992)) (SymTerm.const 5)) (t155)]
    rawHolds := [] },
  { site := 750
    width := Width.w32
    call := SymTerm.app1 (Fn1.swizzle 5 0 5) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t157)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t157) (SymTerm.const 4294967296)) (t157)) (SymTerm.const 4294967296))
    runs := t71
    rawVals := [SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t157) (SymTerm.const 992)) (SymTerm.const 5)) (t157)]
    rawHolds := [] }
  ]
    cutFacts := [
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t1)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t1) (SymTerm.const 4294967296)),
    SymTerm.const 1,
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t1) (SymTerm.var (Var.sreg (SReg.ctaidZ))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t4)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t4) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t2) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t4) (SymTerm.var (Var.sreg (SReg.ctaidX)))),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t138)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t138) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t138)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t138) (SymTerm.const 4294967296)) (t138)) (t139),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t158) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t138) (t39)),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t134)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t134) (SymTerm.const 4294967296)),
    SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t134)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t134) (SymTerm.const 4294967296)) (t134)) (t137),
    SymTerm.app2 (Fn2.pbin (PBin.or)) (t158) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t134) (t93)),
    SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t49)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t49) (SymTerm.const 4294967296)),
    t163
  ]
    hasDynamicObjects := true }

end FA_3.FlashAttnFwdCombine.«36bef9c8df».DLF
