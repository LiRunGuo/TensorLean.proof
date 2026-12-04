import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_3.FlashAttnBwdSm90.«0fb4469546».DLF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 0)
private def t1 : SymTerm := SymTerm.app1 (Fn1.pnot) (t0)
private def t2 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.const 81)
private def t3 : SymTerm := SymTerm.app1 (Fn1.pnot) (t2)
private def t4 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (t3)
private def t5 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.const 161)
private def t6 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (t5))
private def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.const 79)) (SymTerm.const 1717986919)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t7) (SymTerm.const 5)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t7) (SymTerm.const 31))
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.const 4294967295)) (SymTerm.const 1)
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t9) (SymTerm.const 1)
private def t11 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t9) (t10)) (SymTerm.const 4294967294))
private def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.const 2)
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.const 1)
private def t14 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.const 2)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-2)) (t12))) (SymTerm.const (-2147483648)))
private def t15 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 1)) (SymTerm.const 0) (SymTerm.const 1)
private def t16 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def t17 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 67108864) (SymTerm.var (Var.iter 0))
private def t18 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t1) (SymTerm.var (Var.iter 0))
private def t19 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 0)
private def t20 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (t19))
private def t21 : SymTerm := SymTerm.app3 (Fn3.selp) (t5) (SymTerm.const 1) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t13) (SymTerm.const 1)) (SymTerm.const 1)) (SymTerm.const 0) (SymTerm.const 1))
private def t22 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t13) (SymTerm.const 1)
private def t23 : SymTerm := SymTerm.app3 (Fn3.selp) (t6) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t13)) (t22) (SymTerm.const 0)) (SymTerm.const 1)) (SymTerm.const (-1))
private def t24 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t23) (SymTerm.const 2)) (SymTerm.const 0)
private def t25 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t21) (SymTerm.const 2)
private def t26 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t21) (SymTerm.const 1)) (SymTerm.const 2)
private def t27 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t24) (t25) (t26))
private def t28 : SymTerm := SymTerm.app3 (Fn3.selp) (t6) (t13) (SymTerm.const 0)
private def t29 : SymTerm := SymTerm.app3 (Fn3.selp) (t2) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.const 0) (SymTerm.const 1))
private def t30 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t29) (SymTerm.const 3)
private def t31 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t30) (SymTerm.const 0))
private def t32 : SymTerm := SymTerm.app3 (Fn3.selp) (t2) (SymTerm.const 1) (t21)
private def t33 : SymTerm := SymTerm.app3 (Fn3.selp) (t20) (t25) (SymTerm.const 0)
private def t34 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t33) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t33) (t32)) (SymTerm.const 2))
private def t35 : SymTerm := SymTerm.app3 (Fn3.selp) (t20) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t26) (SymTerm.const 1)) (SymTerm.const (-1))
private def t36 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t35) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t35) (t32)) (SymTerm.const 2))
private def t37 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t30) (SymTerm.const 8))
private def t38 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t32) (SymTerm.const 2)
private def t39 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t32) (SymTerm.const 1)) (SymTerm.const 2)
private def t40 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t28) (t20)
private def t41 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 2006016) (SymTerm.var (Var.tid))
private def t42 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 2009088) (SymTerm.var (Var.tid))
private def t43 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 2018304) (SymTerm.var (Var.tid))
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t29) (SymTerm.const 1)
private def t45 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t44) (SymTerm.const 2)
private def t46 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (t45) (SymTerm.const 0) (t44))
private def t47 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t46) (SymTerm.const 3)
private def t48 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t47) (SymTerm.const 0)
private def t49 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t32) (SymTerm.app3 (Fn3.selp) (t45) (SymTerm.const 1) (SymTerm.const 0)))
private def t50 : SymTerm := SymTerm.app3 (Fn3.selp) (t6) (t22) (SymTerm.const (-1))
private def t51 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t50) (SymTerm.const 2)) (SymTerm.const 0)
private def t52 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t49) (SymTerm.const 2)
private def t53 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t49) (SymTerm.const 1)) (SymTerm.const 2)
private def t54 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t47) (SymTerm.const 8)
private def t55 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t33) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t33) (t49)) (SymTerm.const 2))
private def t56 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t35) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t35) (t49)) (SymTerm.const 2))
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t46) (SymTerm.const 1)
private def t58 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t57) (SymTerm.const 2)
private def t59 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t58) (SymTerm.const 0) (t57)) (SymTerm.const 3)
private def t60 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t59) (SymTerm.const 0)
private def t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t49) (SymTerm.app3 (Fn3.selp) (t58) (SymTerm.const 1) (SymTerm.const 0))
private def t62 : SymTerm := SymTerm.app3 (Fn3.selp) (t48) (t52) (SymTerm.const 0)
private def t63 : SymTerm := SymTerm.app3 (Fn3.selp) (t48) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t53) (SymTerm.const 1)) (SymTerm.const (-1))
private def t64 : SymTerm := SymTerm.app3 (Fn3.selp) (t51) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t62) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t62) (t61)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t63) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t63) (t61)) (SymTerm.const 2))) (SymTerm.const 1))
private def t65 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t59) (SymTerm.const 8)
private def t66 : SymTerm := SymTerm.app3 (Fn3.selp) (t54) (t55) (t33)
private def t67 : SymTerm := SymTerm.app3 (Fn3.selp) (t54) (t56) (t35)
private def t68 : SymTerm := SymTerm.app3 (Fn3.selp) (t24) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t66) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t66) (t61)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t67) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t67) (t61)) (SymTerm.const 2))) (SymTerm.const 1))
private def t69 : SymTerm := SymTerm.app3 (Fn3.selp) (t31) (t34) (t33)
private def t70 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t69) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t69) (t49)) (SymTerm.const 2))
private def t71 : SymTerm := SymTerm.app3 (Fn3.selp) (t31) (t36) (t35)
private def t72 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t71) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t71) (t49)) (SymTerm.const 2))
private def t73 : SymTerm := SymTerm.app3 (Fn3.selp) (t37) (t38) (SymTerm.const 0)
private def t74 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t73) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t73) (t49)) (SymTerm.const 2))
private def t75 : SymTerm := SymTerm.app3 (Fn3.selp) (t37) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t39) (SymTerm.const 1)) (SymTerm.const (-1))
private def t76 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t75) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t75) (t49)) (SymTerm.const 2))
private def t77 : SymTerm := SymTerm.app3 (Fn3.selp) (t48) (t70) (t69)
private def t78 : SymTerm := SymTerm.app3 (Fn3.selp) (t48) (t72) (t71)
private def t79 : SymTerm := SymTerm.app3 (Fn3.selp) (t24) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t77) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t77) (t61)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t78) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t78) (t61)) (SymTerm.const 2))) (SymTerm.const 1))
private def t80 : SymTerm := SymTerm.app3 (Fn3.selp) (t54) (t74) (t73)
private def t81 : SymTerm := SymTerm.app3 (Fn3.selp) (t54) (t76) (t75)
private def t82 : SymTerm := SymTerm.app3 (Fn3.selp) (t24) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t80) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t80) (t61)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t81) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t81) (t61)) (SymTerm.const 2))) (SymTerm.const 1))
private def t83 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.const 1)))
private def t84 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t83) (t3)
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.const 1)
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t85) (SymTerm.const 1)
private def t87 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t85) (t86)) (SymTerm.const 4294967294))
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.const 2)
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t88) (SymTerm.const 1)
private def t90 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.const 2)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t87) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-2)) (t88))) (SymTerm.const (-2147483648)))
private def t91 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.var (Var.iter 0))
private def t92 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.var (Var.iter 0))
private def t93 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t84) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0)))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t89))
private def t94 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t91) (t93)
private def t95 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t92) (t93)
private def t96 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t83) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t86) (SymTerm.const 0)))
private def t97 : SymTerm := SymTerm.app3 (Fn3.selp) (t84) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t89) (t89)) (SymTerm.const 0)
private def t98 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t97) (SymTerm.const 1)
private def t99 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.const 0))
private def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t8)) (SymTerm.const 1))
private def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (SymTerm.const 1)
private def t102 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t100))) (SymTerm.const 2147483647)
private def t103 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.const 3)
private def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t103) (SymTerm.const 231440)
private def t105 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t104) (SymTerm.const 231440)
private def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)) (SymTerm.const 4)) (SymTerm.const 2)) (SymTerm.const 1)
private def t107 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)
private def t108 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t104) (SymTerm.const 231448)
private def t109 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t107) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)))
private def t110 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t109) (SymTerm.const 1)
private def t111 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t91) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))
private def t112 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t111) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))
private def t113 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t112) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))
private def t114 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t113) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))
private def t115 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t114) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))
private def t116 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t115) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))
private def t117 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 1)
private def t118 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 2)
private def t119 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 3)
private def t120 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 4)
private def t121 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 5)
private def t122 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 6)
private def t123 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 7)
private def t124 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t103) (SymTerm.const 231472)
private def t125 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t124) (SymTerm.const 231472)
private def t126 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t124) (SymTerm.const 231480)
private def t127 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 8)
private def t128 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 9)
private def t129 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 10)
private def t130 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 11)
private def t131 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 12)
private def t132 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 13)
private def t133 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 14)
private def t134 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 15)
private def t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t127) (SymTerm.const 1)
private def t136 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 16)
private def t137 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t136) (SymTerm.const 1)
private def t138 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 17)
private def t139 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 18)
private def t140 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 19)
private def t141 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 20)
private def t142 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 21)
private def t143 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 22)
private def t144 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 23)
private def t145 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 24)
private def t146 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 25)
private def t147 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 26)
private def t148 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 27)
private def t149 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 28)
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t142) (SymTerm.const 1)
private def t151 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t103) (SymTerm.const 231488)
private def t152 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t151) (SymTerm.const 231488)
private def t153 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t151) (SymTerm.const 231496)
private def t154 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 29)
private def t155 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 30)
private def t156 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 31)
private def t157 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 32)
private def t158 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 33)
private def t159 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t154) (SymTerm.const 1)
private def t160 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.const 34)) (SymTerm.const 1)
private def t161 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t103) (SymTerm.const 231456)
private def t162 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t161) (SymTerm.const 231456)
private def t163 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t161) (SymTerm.const 231464)
private def t164 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t101) (SymTerm.const 2)
private def t165 : SymTerm := SymTerm.app3 (Fn3.selp) (t99) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t164) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t101) (SymTerm.const 2)))) (SymTerm.const 0)
private def t166 : SymTerm := SymTerm.app3 (Fn3.selp) (t99) (t164) (SymTerm.const 0)
private def t167 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t97) (t96)
private def t168 : SymTerm := SymTerm.app3 (Fn3.selp) (t99) (t101) (SymTerm.const 0)

def summary : DlfSummary :=
  { ntid := 384
    params := [(896, Width.w64), (928, Width.w64), (920, Width.w64), (0, Width.w32), (936, Width.w64), (952, Width.w64), (944, Width.w64), (1000, Width.w64), (8, Width.w32), (992, Width.w32), (104, Width.w32), (108, Width.w32), (112, Width.w32), (64, Width.w64), (96, Width.w64), (88, Width.w64), (1088, Width.w64), (1128, Width.w64), (1112, Width.w64), (1120, Width.w64), (1136, Width.w64), (1176, Width.w64), (1160, Width.w64), (1168, Width.w64)]
    groups := [
    { threads := [0]
      items := [
        .op 5 0 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 11 1 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 37 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 46 4 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 49 5 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 52 6 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 57 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 77 12 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 80 13 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 83 14 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 89 15 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 110 20 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 1133 21 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 1742 22 (t1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 1752 23 (t1) (SyncOpSym.mbarWaitParity 231456 (SymTerm.const 1)) (SymTerm.const (-1)),
        .op 1758 24 (t1) (SyncOpSym.mbarArrive 231440 (SymTerm.const 1) (SymTerm.const 20800)) (SymTerm.const 0),
        .op 1765 25 (t1) (SyncOpSym.tmaLoadAt 231440 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1807360) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 128))) (SymTerm.const 0),
        .op 1768 26 (t1) (SyncOpSym.tmaLoadAt 231440 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1810432) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 128))) (SymTerm.const 0),
        .op 1771 27 (t1) (SyncOpSym.tmaLoadAt 231440 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1813504) (SymTerm.var (Var.tid))) (SymTerm.const 320)) (SymTerm.const 0),
        .op 1774 28 (t1) (SyncOpSym.mbarArrive 231424 (SymTerm.const 1) (SymTerm.const 65536)) (SymTerm.const 0),
        .op 1778 29 (t1) (SyncOpSym.tmaLoadAt 231424 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1820672) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 512))) (SymTerm.const 0),
        .op 1780 30 (t1) (SyncOpSym.tmaLoadAt 231424 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1822720) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 512))) (SymTerm.const 0),
        .op 1784 31 (t1) (SyncOpSym.tmaLoadAt 231424 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1826816) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 704))) (SymTerm.const 0),
        .op 1786 32 (t1) (SyncOpSym.tmaLoadAt 231424 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1828864) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 704))) (SymTerm.const 0),
        .loop 0 1808 33 (t6) (t13) (t14) [
          .op 1810 0 (SymTerm.const 1) (SyncOpSym.mbarWaitParity 231488 (t15)) (t16),
          .op 1816 1 (SymTerm.const 1) (SyncOpSym.mbarArrive 231472 (SymTerm.const 1) (SymTerm.const 20800)) (SymTerm.var (Var.iter 0)),
          .op 1822 2 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231472 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1865728) (SymTerm.var (Var.tid))) (t17)) (SymTerm.var (Var.tmapBytes 320))) (SymTerm.var (Var.iter 0)),
          .op 1825 3 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231472 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1868800) (SymTerm.var (Var.tid))) (t17)) (SymTerm.var (Var.tmapBytes 320))) (SymTerm.var (Var.iter 0)),
          .op 1832 4 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231472 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1875968) (SymTerm.var (Var.tid))) (t17)) (SymTerm.const 320)) (SymTerm.var (Var.iter 0)),
          .op 1834 5 (SymTerm.const 1) (SyncOpSym.mbarWaitParity 231464 (t15)) (t16),
          .op 1840 6 (SymTerm.const 1) (SyncOpSym.mbarArrive 231448 (SymTerm.const 1) (SymTerm.const 20800)) (SymTerm.var (Var.iter 0)),
          .op 1844 7 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231448 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1888256) (SymTerm.var (Var.tid))) (t17)) (SymTerm.var (Var.tmapBytes 128))) (SymTerm.var (Var.iter 0)),
          .op 1846 8 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231448 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1890304) (SymTerm.var (Var.tid))) (t17)) (SymTerm.var (Var.tmapBytes 128))) (SymTerm.var (Var.iter 0)),
          .op 1851 9 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231448 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1895424) (SymTerm.var (Var.tid))) (t17)) (SymTerm.const 320)) (SymTerm.var (Var.iter 0)),
          .op 1854 10 (SymTerm.const 1) (SyncOpSym.mbarWaitParity 231496 (t15)) (t16),
          .op 1860 11 (SymTerm.const 1) (SyncOpSym.mbarArrive 231480 (SymTerm.const 1) (SymTerm.const 20800)) (SymTerm.var (Var.iter 0)),
          .op 1866 12 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231480 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1910784) (SymTerm.var (Var.tid))) (t17)) (SymTerm.var (Var.tmapBytes 320))) (SymTerm.var (Var.iter 0)),
          .op 1869 13 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231480 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1913856) (SymTerm.var (Var.tid))) (t17)) (SymTerm.var (Var.tmapBytes 320))) (SymTerm.var (Var.iter 0)),
          .op 1875 14 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231480 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1920000) (SymTerm.var (Var.tid))) (t17)) (SymTerm.const 320)) (SymTerm.var (Var.iter 0)),
          .op 1877 15 (SymTerm.const 1) (SyncOpSym.mbarWaitParity 231456 (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t15) (SymTerm.const 1))) (SymTerm.var (Var.iter 0)),
          .op 1882 16 (SymTerm.const 1) (SyncOpSym.mbarArrive 231440 (SymTerm.const 1) (SymTerm.const 20800)) (t18),
          .op 1885 17 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231440 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1930240) (SymTerm.var (Var.tid))) (t17)) (SymTerm.var (Var.tmapBytes 128))) (t18),
          .op 1886 18 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231440 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1931264) (SymTerm.var (Var.tid))) (t17)) (SymTerm.var (Var.tmapBytes 128))) (t18),
          .op 1889 19 (SymTerm.const 1) (SyncOpSym.tmaLoadAt 231440 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1934336) (SymTerm.var (Var.tid))) (t17)) (SymTerm.const 320)) (t18)
        ],
        .op 1897 34 (t20) (SyncOpSym.mbarWaitParity 231488 (t21)) (t27),
        .op 1903 35 (t20) (SyncOpSym.mbarArrive 231472 (SymTerm.const 1) (SymTerm.const 20800)) (t28),
        .op 1909 36 (t20) (SyncOpSym.tmaLoadAt 231472 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1954816) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 320))) (t28),
        .op 1912 37 (t20) (SyncOpSym.tmaLoadAt 231472 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1957888) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 320))) (t28),
        .op 1919 38 (t20) (SyncOpSym.tmaLoadAt 231472 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1965056) (SymTerm.var (Var.tid))) (SymTerm.const 320)) (t28),
        .op 1921 39 (t20) (SyncOpSym.mbarWaitParity 231464 (t21)) (t27),
        .op 1927 40 (t20) (SyncOpSym.mbarArrive 231448 (SymTerm.const 1) (SymTerm.const 20800)) (t28),
        .op 1931 41 (t20) (SyncOpSym.tmaLoadAt 231448 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1977344) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 128))) (t28),
        .op 1933 42 (t20) (SyncOpSym.tmaLoadAt 231448 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1979392) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 128))) (t28),
        .op 1937 43 (t20) (SyncOpSym.tmaLoadAt 231448 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 1983488) (SymTerm.var (Var.tid))) (SymTerm.const 320)) (t28),
        .op 1943 44 (t31) (SyncOpSym.mbarWaitParity 231488 (t32)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t24) (t34) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t36) (SymTerm.const 1)))),
        .op 1943 45 (t37) (SyncOpSym.mbarWaitParity 231496 (t32)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t24) (t38) (t39))),
        .op 1951 46 (t31) (SyncOpSym.mbarArrive 231472 (SymTerm.const 1) (SymTerm.const 20800)) (t40),
        .op 1951 47 (t37) (SyncOpSym.mbarArrive 231480 (SymTerm.const 1) (SymTerm.const 20800)) (t28),
        .op 1959 48 (t31) (SyncOpSym.tmaLoadAt 231472 (t41) (SymTerm.var (Var.tmapBytes 320))) (t40),
        .op 1959 49 (t37) (SyncOpSym.tmaLoadAt 231480 (t41) (SymTerm.var (Var.tmapBytes 320))) (t28),
        .op 1962 50 (t31) (SyncOpSym.tmaLoadAt 231472 (t42) (SymTerm.var (Var.tmapBytes 320))) (t40),
        .op 1962 51 (t37) (SyncOpSym.tmaLoadAt 231480 (t42) (SymTerm.var (Var.tmapBytes 320))) (t28),
        .op 1971 52 (t31) (SyncOpSym.tmaLoadAt 231472 (t43) (SymTerm.const 320)) (t40),
        .op 1971 53 (t37) (SyncOpSym.tmaLoadAt 231480 (t43) (SymTerm.const 320)) (t28),
        .op 1980 54 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 1990 55 (t48) (SyncOpSym.mbarWaitParity 231456 (t49)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t50) (SymTerm.app3 (Fn3.selp) (t51) (t52) (t53))),
        .op 1990 56 (t54) (SyncOpSym.mbarWaitParity 231464 (t49)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t24) (t55) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t56) (SymTerm.const 1)))),
        .op 2000 57 (t60) (SyncOpSym.mbarWaitParity 231456 (t61)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t50) (t64)),
        .op 2000 58 (t65) (SyncOpSym.mbarWaitParity 231464 (t61)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (t68)),
        .op 2005 59 (t48) (SyncOpSym.mbarWaitParity 231488 (t49)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t24) (t70) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t72) (SymTerm.const 1)))),
        .op 2005 60 (t54) (SyncOpSym.mbarWaitParity 231496 (t49)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t24) (t74) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t76) (SymTerm.const 1)))),
        .op 2009 61 (t60) (SyncOpSym.mbarWaitParity 231488 (t61)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (t79)),
        .op 2009 62 (t65) (SyncOpSym.mbarWaitParity 231496 (t61)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (t82))
      ] },
    { threads := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
      items := [
        .op 5 0 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 11 1 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 37 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 46 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 49 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 52 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 57 6 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 77 7 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 80 8 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 83 9 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 89 10 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 110 11 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 1133 12 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 1742 13 (t1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 1980 14 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0)
      ] },
    { threads := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
      items := [
        .op 5 0 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 11 1 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 37 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 46 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 49 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 52 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 77 6 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 80 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 83 8 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 110 9 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 1133 10 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 1162 11 (t1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .loop 0 1187 12 (t84) (t89) (t90) [
          .op 1203 0 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
          .op 1206 1 (SymTerm.const 1) (SyncOpSym.barSyncAt 13 160) (t91),
          .op 1220 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 14 160) (t91),
          .op 1231 3 (SymTerm.const 1) (SyncOpSym.barArrive 10 160) (t92),
          .op 1235 4 (SymTerm.const 1) (SyncOpSym.barArrive 11 160) (t92),
          .op 1236 5 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
          .op 1250 6 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
          .op 1253 7 (SymTerm.const 1) (SyncOpSym.barSyncAt 13 160) (t94),
          .op 1262 8 (SymTerm.const 1) (SyncOpSym.barSyncAt 14 160) (t94),
          .op 1273 9 (SymTerm.const 1) (SyncOpSym.barArrive 10 160) (t95),
          .op 1277 10 (SymTerm.const 1) (SyncOpSym.barArrive 11 160) (t95),
          .op 1278 11 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0)
        ],
        .op 1301 13 (t96) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 1305 14 (t96) (SyncOpSym.barSyncAt 13 160) (t97),
        .op 1318 15 (t96) (SyncOpSym.barSyncAt 14 160) (t97),
        .op 1334 16 (t96) (SyncOpSym.barArrive 10 160) (t98),
        .op 1338 17 (t96) (SyncOpSym.barArrive 11 160) (t98),
        .op 1339 18 (t96) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0)
      ] },
    { threads := [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
      items := [
        .op 5 0 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 11 1 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 37 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 46 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 49 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 52 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 77 6 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 80 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 83 8 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 110 9 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 1133 10 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0)
      ] },
    { threads := [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]
      items := [
        .op 5 0 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 11 1 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 37 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 46 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 49 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 52 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 77 6 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 80 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 83 8 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 110 9 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 117 10 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 122 11 (SymTerm.const 1) (SyncOpSym.barArrive 10 160) (SymTerm.const 0),
        .op 136 12 (t1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 166 13 (t1) (SyncOpSym.mbarWaitParity 231424 (SymTerm.const 0)) (SymTerm.const 0),
        .loop 0 346 14 (t99) (t101) (t102) [
          .op 354 0 (t105) (SyncOpSym.mbarWaitParity 231440 (t106)) (t107),
          .op 354 0 (t108) (SyncOpSym.mbarWaitParity 231448 (t106)) (t110),
          .op 416 1 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 416 2 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t116),
          .op 423 3 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 423 4 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t117),
          .op 429 5 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 429 6 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t118),
          .op 435 7 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 435 8 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t119),
          .op 441 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 441 10 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t120),
          .op 447 11 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 447 12 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t121),
          .op 453 13 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 453 14 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t122),
          .op 459 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 459 16 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t123),
          .op 460 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 460 18 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 481 19 (t125) (SyncOpSym.mbarWaitParity 231472 (t106)) (t107),
          .op 481 19 (t126) (SyncOpSym.mbarWaitParity 231480 (t106)) (t110),
          .op 541 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 541 21 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t127),
          .op 548 22 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 548 23 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t128),
          .op 554 24 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 554 25 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t129),
          .op 560 26 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 560 27 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t130),
          .op 566 28 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 566 29 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t131),
          .op 572 30 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 572 31 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t132),
          .op 578 32 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 578 33 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t133),
          .op 584 34 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 584 35 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t134),
          .op 585 36 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 585 37 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 586 38 (SymTerm.const 1) (SyncOpSym.wgWait 1 1) (t135),
          .op 586 39 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 761 40 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t137),
          .op 761 41 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 901 42 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 901 43 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t136),
          .op 905 44 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 905 45 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t138),
          .op 909 46 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 909 47 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t139),
          .op 913 48 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 913 49 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t140),
          .op 917 50 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 917 51 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t141),
          .op 918 52 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 918 53 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 921 54 (SymTerm.const 1) (SyncOpSym.barSyncAt 9 256) (SymTerm.var (Var.iter 0)),
          .op 976 55 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 976 56 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t142),
          .op 983 57 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 983 58 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t143),
          .op 989 59 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 989 60 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t144),
          .op 995 61 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 995 62 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t145),
          .op 1001 63 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1001 64 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t146),
          .op 1007 65 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1007 66 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t147),
          .op 1013 67 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1013 68 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t148),
          .op 1019 69 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1019 70 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t149),
          .op 1020 71 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1020 72 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 1021 73 (SymTerm.const 1) (SyncOpSym.wgWait 1 1) (t150),
          .op 1021 74 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1024 75 (t152) (SyncOpSym.mbarArrive 231488 (SymTerm.const 1) (SymTerm.const 0)) (t109),
          .op 1024 75 (t153) (SyncOpSym.mbarArrive 231496 (SymTerm.const 1) (SymTerm.const 0)) (t107),
          .op 1031 76 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1031 77 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t154),
          .op 1035 78 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1035 79 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t155),
          .op 1039 80 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1039 81 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t156),
          .op 1043 82 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1043 83 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t157),
          .op 1047 84 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1047 85 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t158),
          .op 1048 86 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1048 87 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 1049 88 (SymTerm.const 1) (SyncOpSym.wgWait 1 1) (t159),
          .op 1049 89 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1051 90 (SymTerm.const 1) (SyncOpSym.barSyncAt 10 160) (SymTerm.var (Var.iter 0)),
          .op 1114 91 (SymTerm.const 1) (SyncOpSym.barArrive 13 160) (SymTerm.var (Var.iter 0)),
          .op 1115 92 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t160),
          .op 1115 93 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1118 94 (t162) (SyncOpSym.mbarArrive 231456 (SymTerm.const 1) (SymTerm.const 0)) (t109),
          .op 1118 94 (t163) (SyncOpSym.mbarArrive 231464 (SymTerm.const 1) (SymTerm.const 0)) (t107)
        ],
        .op 1633 15 (t1) (SyncOpSym.barSyncAt 1 256) (SymTerm.const 0),
        .op 1674 16 (t1) (SyncOpSym.barArrive 1 288) (t1),
        .op 1677 17 (t1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0)
      ] },
    { threads := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
      items := [
        .op 5 0 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 11 1 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 37 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 46 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 49 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 52 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 77 6 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 80 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 83 8 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 110 9 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 117 10 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 136 11 (t1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 166 12 (t1) (SyncOpSym.mbarWaitParity 231424 (SymTerm.const 0)) (SymTerm.const 0),
        .loop 0 346 13 (t99) (t101) (t102) [
          .op 354 0 (t105) (SyncOpSym.mbarWaitParity 231440 (t106)) (t107),
          .op 354 0 (t108) (SyncOpSym.mbarWaitParity 231448 (t106)) (t110),
          .op 416 1 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 416 2 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t116),
          .op 423 3 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 423 4 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t117),
          .op 429 5 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 429 6 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t118),
          .op 435 7 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 435 8 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t119),
          .op 441 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 441 10 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t120),
          .op 447 11 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 447 12 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t121),
          .op 453 13 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 453 14 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t122),
          .op 459 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 459 16 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t123),
          .op 460 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 460 18 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 481 19 (t125) (SyncOpSym.mbarWaitParity 231472 (t106)) (t107),
          .op 481 19 (t126) (SyncOpSym.mbarWaitParity 231480 (t106)) (t110),
          .op 541 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 541 21 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t127),
          .op 548 22 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 548 23 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t128),
          .op 554 24 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 554 25 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t129),
          .op 560 26 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 560 27 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t130),
          .op 566 28 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 566 29 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t131),
          .op 572 30 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 572 31 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t132),
          .op 578 32 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 578 33 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t133),
          .op 584 34 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 584 35 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t134),
          .op 585 36 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 585 37 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 586 38 (SymTerm.const 1) (SyncOpSym.wgWait 1 1) (t135),
          .op 586 39 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 761 40 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t137),
          .op 761 41 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 901 42 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 901 43 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t136),
          .op 905 44 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 905 45 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t138),
          .op 909 46 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 909 47 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t139),
          .op 913 48 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 913 49 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t140),
          .op 917 50 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 917 51 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t141),
          .op 918 52 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 918 53 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 921 54 (SymTerm.const 1) (SyncOpSym.barSyncAt 9 256) (SymTerm.var (Var.iter 0)),
          .op 976 55 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 976 56 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t142),
          .op 983 57 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 983 58 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t143),
          .op 989 59 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 989 60 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t144),
          .op 995 61 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 995 62 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t145),
          .op 1001 63 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1001 64 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t146),
          .op 1007 65 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1007 66 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t147),
          .op 1013 67 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1013 68 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t148),
          .op 1019 69 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1019 70 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t149),
          .op 1020 71 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1020 72 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 1021 73 (SymTerm.const 1) (SyncOpSym.wgWait 1 1) (t150),
          .op 1021 74 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1024 75 (t152) (SyncOpSym.mbarArrive 231488 (SymTerm.const 1) (SymTerm.const 0)) (t109),
          .op 1024 75 (t153) (SyncOpSym.mbarArrive 231496 (SymTerm.const 1) (SymTerm.const 0)) (t107),
          .op 1031 76 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1031 77 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t154),
          .op 1035 78 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1035 79 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t155),
          .op 1039 80 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1039 81 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t156),
          .op 1043 82 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1043 83 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t157),
          .op 1047 84 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1047 85 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t158),
          .op 1048 86 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1048 87 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 1049 88 (SymTerm.const 1) (SyncOpSym.wgWait 1 1) (t159),
          .op 1049 89 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1051 90 (SymTerm.const 1) (SyncOpSym.barSyncAt 10 160) (SymTerm.var (Var.iter 0)),
          .op 1114 91 (SymTerm.const 1) (SyncOpSym.barArrive 13 160) (SymTerm.var (Var.iter 0)),
          .op 1115 92 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t160),
          .op 1115 93 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1118 94 (t162) (SyncOpSym.mbarArrive 231456 (SymTerm.const 1) (SymTerm.const 0)) (t109),
          .op 1118 94 (t163) (SyncOpSym.mbarArrive 231464 (SymTerm.const 1) (SymTerm.const 0)) (t107)
        ],
        .op 1633 14 (t1) (SyncOpSym.barSyncAt 1 256) (SymTerm.const 0),
        .op 1674 15 (t1) (SyncOpSym.barArrive 1 288) (t1),
        .op 1677 16 (t1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0)
      ] },
    { threads := [256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287]
      items := [
        .op 5 0 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 11 1 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 37 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 46 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 49 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 52 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 77 6 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 80 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 83 8 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 110 9 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 117 10 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 122 11 (SymTerm.const 1) (SyncOpSym.barArrive 11 160) (SymTerm.const 0),
        .op 136 12 (t1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 166 13 (t1) (SyncOpSym.mbarWaitParity 231424 (SymTerm.const 0)) (SymTerm.const 0),
        .loop 0 346 14 (t99) (t101) (t102) [
          .op 354 0 (t105) (SyncOpSym.mbarWaitParity 231440 (t106)) (t107),
          .op 354 0 (t108) (SyncOpSym.mbarWaitParity 231448 (t106)) (t110),
          .op 416 1 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 416 2 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t116),
          .op 423 3 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 423 4 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t117),
          .op 429 5 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 429 6 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t118),
          .op 435 7 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 435 8 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t119),
          .op 441 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 441 10 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t120),
          .op 447 11 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 447 12 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t121),
          .op 453 13 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 453 14 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t122),
          .op 459 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 459 16 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t123),
          .op 460 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 460 18 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 481 19 (t125) (SyncOpSym.mbarWaitParity 231472 (t106)) (t107),
          .op 481 19 (t126) (SyncOpSym.mbarWaitParity 231480 (t106)) (t110),
          .op 541 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 541 21 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t127),
          .op 548 22 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 548 23 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t128),
          .op 554 24 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 554 25 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t129),
          .op 560 26 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 560 27 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t130),
          .op 566 28 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 566 29 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t131),
          .op 572 30 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 572 31 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t132),
          .op 578 32 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 578 33 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t133),
          .op 584 34 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 584 35 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t134),
          .op 585 36 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 585 37 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 586 38 (SymTerm.const 1) (SyncOpSym.wgWait 2 1) (t135),
          .op 586 39 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 761 40 (SymTerm.const 1) (SyncOpSym.wgWait 2 0) (t137),
          .op 761 41 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 901 42 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 901 43 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t136),
          .op 905 44 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 905 45 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t138),
          .op 909 46 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 909 47 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t139),
          .op 913 48 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 913 49 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t140),
          .op 917 50 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 917 51 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t141),
          .op 918 52 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 918 53 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 921 54 (SymTerm.const 1) (SyncOpSym.barSyncAt 9 256) (SymTerm.var (Var.iter 0)),
          .op 976 55 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 976 56 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t142),
          .op 983 57 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 983 58 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t143),
          .op 989 59 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 989 60 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t144),
          .op 995 61 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 995 62 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t145),
          .op 1001 63 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1001 64 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t146),
          .op 1007 65 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1007 66 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t147),
          .op 1013 67 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1013 68 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t148),
          .op 1019 69 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1019 70 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t149),
          .op 1020 71 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1020 72 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 1021 73 (SymTerm.const 1) (SyncOpSym.wgWait 2 1) (t150),
          .op 1021 74 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1024 75 (t152) (SyncOpSym.mbarArrive 231488 (SymTerm.const 1) (SymTerm.const 0)) (t109),
          .op 1024 75 (t153) (SyncOpSym.mbarArrive 231496 (SymTerm.const 1) (SymTerm.const 0)) (t107),
          .op 1031 76 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1031 77 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t154),
          .op 1035 78 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1035 79 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t155),
          .op 1039 80 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1039 81 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t156),
          .op 1043 82 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1043 83 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t157),
          .op 1047 84 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1047 85 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t158),
          .op 1048 86 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1048 87 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 1049 88 (SymTerm.const 1) (SyncOpSym.wgWait 2 1) (t159),
          .op 1049 89 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1051 90 (SymTerm.const 1) (SyncOpSym.barSyncAt 11 160) (SymTerm.var (Var.iter 0)),
          .op 1114 91 (SymTerm.const 1) (SyncOpSym.barArrive 14 160) (SymTerm.var (Var.iter 0)),
          .op 1115 92 (SymTerm.const 1) (SyncOpSym.wgWait 2 0) (t160),
          .op 1115 93 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1118 94 (t162) (SyncOpSym.mbarArrive 231456 (SymTerm.const 1) (SymTerm.const 0)) (t109),
          .op 1118 94 (t163) (SyncOpSym.mbarArrive 231464 (SymTerm.const 1) (SymTerm.const 0)) (t107)
        ],
        .op 1633 15 (t1) (SyncOpSym.barSyncAt 1 256) (SymTerm.const 0),
        .op 1674 16 (t1) (SyncOpSym.barArrive 1 288) (t1),
        .op 1677 17 (t1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0)
      ] },
    { threads := [288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351]
      items := [
        .op 5 0 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 11 1 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 37 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 46 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 49 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 52 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 77 6 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 80 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 83 8 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 110 9 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 117 10 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 136 11 (t1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 166 12 (t1) (SyncOpSym.mbarWaitParity 231424 (SymTerm.const 0)) (SymTerm.const 0),
        .loop 0 346 13 (t99) (t101) (t102) [
          .op 354 0 (t105) (SyncOpSym.mbarWaitParity 231440 (t106)) (t107),
          .op 354 0 (t108) (SyncOpSym.mbarWaitParity 231448 (t106)) (t110),
          .op 416 1 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 416 2 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t116),
          .op 423 3 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 423 4 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t117),
          .op 429 5 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 429 6 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t118),
          .op 435 7 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 435 8 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t119),
          .op 441 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 441 10 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t120),
          .op 447 11 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 447 12 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t121),
          .op 453 13 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 453 14 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t122),
          .op 459 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 459 16 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t123),
          .op 460 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 460 18 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 481 19 (t125) (SyncOpSym.mbarWaitParity 231472 (t106)) (t107),
          .op 481 19 (t126) (SyncOpSym.mbarWaitParity 231480 (t106)) (t110),
          .op 541 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 541 21 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t127),
          .op 548 22 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 548 23 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t128),
          .op 554 24 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 554 25 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t129),
          .op 560 26 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 560 27 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t130),
          .op 566 28 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 566 29 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t131),
          .op 572 30 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 572 31 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t132),
          .op 578 32 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 578 33 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t133),
          .op 584 34 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 584 35 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t134),
          .op 585 36 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 585 37 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 586 38 (SymTerm.const 1) (SyncOpSym.wgWait 2 1) (t135),
          .op 586 39 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 761 40 (SymTerm.const 1) (SyncOpSym.wgWait 2 0) (t137),
          .op 761 41 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 901 42 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 901 43 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t136),
          .op 905 44 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 905 45 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t138),
          .op 909 46 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 909 47 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t139),
          .op 913 48 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 913 49 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t140),
          .op 917 50 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 917 51 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t141),
          .op 918 52 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 918 53 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 921 54 (SymTerm.const 1) (SyncOpSym.barSyncAt 9 256) (SymTerm.var (Var.iter 0)),
          .op 976 55 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 976 56 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t142),
          .op 983 57 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 983 58 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t143),
          .op 989 59 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 989 60 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t144),
          .op 995 61 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 995 62 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t145),
          .op 1001 63 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1001 64 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t146),
          .op 1007 65 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1007 66 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t147),
          .op 1013 67 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1013 68 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t148),
          .op 1019 69 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1019 70 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t149),
          .op 1020 71 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1020 72 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 1021 73 (SymTerm.const 1) (SyncOpSym.wgWait 2 1) (t150),
          .op 1021 74 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1024 75 (t152) (SyncOpSym.mbarArrive 231488 (SymTerm.const 1) (SymTerm.const 0)) (t109),
          .op 1024 75 (t153) (SyncOpSym.mbarArrive 231496 (SymTerm.const 1) (SymTerm.const 0)) (t107),
          .op 1031 76 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1031 77 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t154),
          .op 1035 78 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1035 79 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t155),
          .op 1039 80 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1039 81 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t156),
          .op 1043 82 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1043 83 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t157),
          .op 1047 84 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1047 85 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t158),
          .op 1048 86 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1048 87 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 1049 88 (SymTerm.const 1) (SyncOpSym.wgWait 2 1) (t159),
          .op 1049 89 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1051 90 (SymTerm.const 1) (SyncOpSym.barSyncAt 11 160) (SymTerm.var (Var.iter 0)),
          .op 1114 91 (SymTerm.const 1) (SyncOpSym.barArrive 14 160) (SymTerm.var (Var.iter 0)),
          .op 1115 92 (SymTerm.const 1) (SyncOpSym.wgWait 2 0) (t160),
          .op 1115 93 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1118 94 (t162) (SyncOpSym.mbarArrive 231456 (SymTerm.const 1) (SymTerm.const 0)) (t109),
          .op 1118 94 (t163) (SyncOpSym.mbarArrive 231464 (SymTerm.const 1) (SymTerm.const 0)) (t107)
        ],
        .op 1633 14 (t1) (SyncOpSym.barSyncAt 1 256) (SymTerm.const 0),
        .op 1674 15 (t1) (SyncOpSym.barArrive 1 288) (t1),
        .op 1677 16 (t1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0)
      ] },
    { threads := [352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]
      items := [
        .op 5 0 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 11 1 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 37 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 46 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 49 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 52 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 77 6 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 80 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 83 8 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 110 9 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 117 10 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 136 11 (t1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 166 12 (t1) (SyncOpSym.mbarWaitParity 231424 (SymTerm.const 0)) (SymTerm.const 0),
        .loop 0 346 13 (t99) (t101) (t102) [
          .op 354 0 (t105) (SyncOpSym.mbarWaitParity 231440 (t106)) (t107),
          .op 354 0 (t108) (SyncOpSym.mbarWaitParity 231448 (t106)) (t110),
          .op 416 1 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 416 2 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t116),
          .op 423 3 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 423 4 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t117),
          .op 429 5 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 429 6 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t118),
          .op 435 7 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 435 8 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t119),
          .op 441 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 441 10 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t120),
          .op 447 11 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 447 12 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t121),
          .op 453 13 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 453 14 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t122),
          .op 459 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 459 16 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t123),
          .op 460 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 460 18 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 481 19 (t125) (SyncOpSym.mbarWaitParity 231472 (t106)) (t107),
          .op 481 19 (t126) (SyncOpSym.mbarWaitParity 231480 (t106)) (t110),
          .op 541 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 541 21 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t127),
          .op 548 22 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 548 23 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t128),
          .op 554 24 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 554 25 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t129),
          .op 560 26 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 560 27 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t130),
          .op 566 28 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 566 29 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t131),
          .op 572 30 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 572 31 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t132),
          .op 578 32 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 578 33 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t133),
          .op 584 34 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 584 35 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t134),
          .op 585 36 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 585 37 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 586 38 (SymTerm.const 1) (SyncOpSym.wgWait 2 1) (t135),
          .op 586 39 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 761 40 (SymTerm.const 1) (SyncOpSym.wgWait 2 0) (t137),
          .op 761 41 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 901 42 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 901 43 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t136),
          .op 905 44 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 905 45 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t138),
          .op 909 46 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 909 47 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t139),
          .op 913 48 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 913 49 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t140),
          .op 917 50 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 917 51 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t141),
          .op 918 52 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 918 53 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 921 54 (SymTerm.const 1) (SyncOpSym.barSyncAt 9 256) (SymTerm.var (Var.iter 0)),
          .op 976 55 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 976 56 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t142),
          .op 983 57 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 983 58 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t143),
          .op 989 59 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 989 60 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t144),
          .op 995 61 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 995 62 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t145),
          .op 1001 63 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1001 64 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t146),
          .op 1007 65 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1007 66 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t147),
          .op 1013 67 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1013 68 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t148),
          .op 1019 69 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1019 70 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t149),
          .op 1020 71 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1020 72 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 1021 73 (SymTerm.const 1) (SyncOpSym.wgWait 2 1) (t150),
          .op 1021 74 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1024 75 (t152) (SyncOpSym.mbarArrive 231488 (SymTerm.const 1) (SymTerm.const 0)) (t109),
          .op 1024 75 (t153) (SyncOpSym.mbarArrive 231496 (SymTerm.const 1) (SymTerm.const 0)) (t107),
          .op 1031 76 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1031 77 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t154),
          .op 1035 78 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1035 79 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t155),
          .op 1039 80 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1039 81 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t156),
          .op 1043 82 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1043 83 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t157),
          .op 1047 84 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1047 85 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t158),
          .op 1048 86 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1048 87 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 1049 88 (SymTerm.const 1) (SyncOpSym.wgWait 2 1) (t159),
          .op 1049 89 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1051 90 (SymTerm.const 1) (SyncOpSym.barSyncAt 11 160) (SymTerm.var (Var.iter 0)),
          .op 1114 91 (SymTerm.const 1) (SyncOpSym.barArrive 14 160) (SymTerm.var (Var.iter 0)),
          .op 1115 92 (SymTerm.const 1) (SyncOpSym.wgWait 2 0) (t160),
          .op 1115 93 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 1118 94 (t162) (SyncOpSym.mbarArrive 231456 (SymTerm.const 1) (SymTerm.const 0)) (t109),
          .op 1118 94 (t163) (SyncOpSym.mbarArrive 231464 (SymTerm.const 1) (SymTerm.const 0)) (t107)
        ],
        .op 1633 14 (t1) (SyncOpSym.barSyncAt 1 256) (SymTerm.const 0),
        .op 1674 15 (t1) (SyncOpSym.barArrive 1 288) (t1),
        .op 1677 16 (t1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 1680 17 (t1) (SyncOpSym.barSyncAt 1 288) (t1),
        .op 1682 18 (t1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0)
      ] }
  ]
    objects := [
    { objId := 1157280, need := SymTerm.const 256, phases := t165, symmetric := false },
    { objId := 1157200, need := SymTerm.const 20801, phases := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t1) (t28), symmetric := false },
    { objId := 1157120, need := SymTerm.const 65537, phases := t1, symmetric := false },
    { objId := 1157440, need := SymTerm.const 256, phases := t165, symmetric := false },
    { objId := 1157360, need := SymTerm.const 20801, phases := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t28) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t20) (t31)), symmetric := false },
    { objId := 1157320, need := SymTerm.const 256, phases := t166, symmetric := false },
    { objId := 1157240, need := SymTerm.const 20801, phases := t40, symmetric := false },
    { objId := 1157480, need := SymTerm.const 256, phases := t166, symmetric := false },
    { objId := 1157400, need := SymTerm.const 20801, phases := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t28) (t37), symmetric := false },
    { objId := 1, need := SymTerm.const 384, phases := SymTerm.const 1, symmetric := false },
    { objId := 66, need := SymTerm.const 160, phases := t167, symmetric := false },
    { objId := 71, need := SymTerm.const 160, phases := t167, symmetric := false },
    { objId := 51, need := SymTerm.const 160, phases := t168, symmetric := false },
    { objId := 56, need := SymTerm.const 160, phases := t168, symmetric := false },
    { objId := 46, need := SymTerm.const 256, phases := t168, symmetric := false },
    { objId := 6, need := SymTerm.const 256, phases := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t1) (t1), symmetric := false, roundNeeds := [(1, SymTerm.const 288)] }
  ]
    cutLines := []
    cutFacts := []
    hasDynamicObjects := true }

end FA_3.FlashAttnBwdSm90.«0fb4469546».DLF
