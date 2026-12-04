import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_hdim128_bf16_sm80.sm100.flash_fwd_hdim128_bf16_sm80
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_2.flash_fwd_kernel.sm100_1baba86277.DLF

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
private def t49 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 20) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t50 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 21) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t51 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t18) (t42))
private def t52 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 22) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t53 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 23) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t54 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t11) (SymTerm.const 33)))
private def t55 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 24) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t56 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 25) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t57 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 26) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t58 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 27) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.const 4294967294)
private def t60 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t59)
private def t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t60)
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t61) (SymTerm.const 1)
private def t63 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t54) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0))
private def t64 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t54) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t59) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1))) (SymTerm.const (-1)))) (SymTerm.const 0)))
private def t65 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 1) (SymTerm.var (Var.iter 0))) (t64)
private def t66 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 36)
private def t67 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t12) (t12)
private def t68 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t67) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))
private def t69 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 36)
private def t70 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t69) (SymTerm.const 28)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t71 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t69) (SymTerm.const 29)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t72 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t69) (SymTerm.const 30)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t73 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t69) (SymTerm.const 31)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t74 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t54) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t59) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1)))) (SymTerm.const 0)))
private def t75 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t69) (SymTerm.const 32)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t76 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t69) (SymTerm.const 33)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t77 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t69) (SymTerm.const 34)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t78 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t69) (SymTerm.const 35)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))

def summary : DlfSummary :=
  { ntid := 128
    params := [(224, Width.w64), (232, Width.w64), (442, Width.w8), (240, Width.w64), (248, Width.w64), (180, Width.w32), (184, Width.w32), (264, Width.w64), (188, Width.w32), (0, Width.w64), (48, Width.w64), (24, Width.w64), (72, Width.w64), (8, Width.w64), (56, Width.w64), (32, Width.w64), (80, Width.w64), (104, Width.w32), (16, Width.w64), (64, Width.w64), (40, Width.w64), (88, Width.w64), (160, Width.w64), (464, Width.w8), (465, Width.w8), (212, Width.w32), (176, Width.w32), (96, Width.w32), (112, Width.w64), (136, Width.w64), (128, Width.w64), (144, Width.w64)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
      items := [
        .op 408 152 (t15) (SyncOpSym.cpIssue (t16) (t16)) (SymTerm.const 0),
        .op 411 155 (t15) (SyncOpSym.cpIssue (t17) (t17)) (SymTerm.const 0),
        .op 421 164 (t19) (SyncOpSym.cpIssue (t20) (t20)) (SymTerm.const 0),
        .op 424 167 (t19) (SyncOpSym.cpIssue (t21) (t21)) (SymTerm.const 0),
        .op 434 176 (t22) (SyncOpSym.cpIssue (t23) (t23)) (SymTerm.const 0),
        .op 437 179 (t22) (SyncOpSym.cpIssue (t24) (t24)) (SymTerm.const 0),
        .op 447 188 (t25) (SyncOpSym.cpIssue (t26) (t26)) (SymTerm.const 0),
        .op 450 191 (t25) (SyncOpSym.cpIssue (t27) (t27)) (SymTerm.const 0),
        .op 460 200 (t28) (SyncOpSym.cpIssue (t29) (t29)) (SymTerm.const 0),
        .op 463 203 (t28) (SyncOpSym.cpIssue (t30) (t30)) (SymTerm.const 0),
        .op 473 212 (t31) (SyncOpSym.cpIssue (t32) (t32)) (SymTerm.const 0),
        .op 476 215 (t31) (SyncOpSym.cpIssue (t33) (t33)) (SymTerm.const 0),
        .op 486 224 (t34) (SyncOpSym.cpIssue (t35) (t35)) (SymTerm.const 0),
        .op 489 227 (t34) (SyncOpSym.cpIssue (t36) (t36)) (SymTerm.const 0),
        .op 499 236 (t37) (SyncOpSym.cpIssue (t38) (t38)) (SymTerm.const 0),
        .op 502 239 (t37) (SyncOpSym.cpIssue (t39) (t39)) (SymTerm.const 0),
        .op 514 250 (t43) (SyncOpSym.cpIssue (t44) (t44)) (SymTerm.const 0),
        .op 517 253 (t43) (SyncOpSym.cpIssue (t45) (t45)) (SymTerm.const 0),
        .op 524 259 (t46) (SyncOpSym.cpIssue (t47) (t47)) (SymTerm.const 0),
        .op 527 262 (t46) (SyncOpSym.cpIssue (t48) (t48)) (SymTerm.const 0),
        .op 530 265 (t15) (SyncOpSym.cpWait (t16)) (SymTerm.const 0),
        .op 530 265 (t15) (SyncOpSym.cpWait (t17)) (SymTerm.const 0),
        .op 530 265 (t19) (SyncOpSym.cpWait (t20)) (SymTerm.const 0),
        .op 530 265 (t19) (SyncOpSym.cpWait (t21)) (SymTerm.const 0),
        .op 530 265 (t22) (SyncOpSym.cpWait (t23)) (SymTerm.const 0),
        .op 530 265 (t22) (SyncOpSym.cpWait (t24)) (SymTerm.const 0),
        .op 530 265 (t25) (SyncOpSym.cpWait (t26)) (SymTerm.const 0),
        .op 530 265 (t25) (SyncOpSym.cpWait (t27)) (SymTerm.const 0),
        .op 530 265 (t28) (SyncOpSym.cpWait (t29)) (SymTerm.const 0),
        .op 530 265 (t28) (SyncOpSym.cpWait (t30)) (SymTerm.const 0),
        .op 530 265 (t31) (SyncOpSym.cpWait (t32)) (SymTerm.const 0),
        .op 530 265 (t31) (SyncOpSym.cpWait (t33)) (SymTerm.const 0),
        .op 530 265 (t34) (SyncOpSym.cpWait (t35)) (SymTerm.const 0),
        .op 530 265 (t34) (SyncOpSym.cpWait (t36)) (SymTerm.const 0),
        .op 530 265 (t37) (SyncOpSym.cpWait (t38)) (SymTerm.const 0),
        .op 530 265 (t37) (SyncOpSym.cpWait (t39)) (SymTerm.const 0),
        .op 530 265 (t43) (SyncOpSym.cpWait (t44)) (SymTerm.const 0),
        .op 530 265 (t43) (SyncOpSym.cpWait (t45)) (SymTerm.const 0),
        .op 530 265 (t46) (SyncOpSym.cpWait (t47)) (SymTerm.const 0),
        .op 530 265 (t46) (SyncOpSym.cpWait (t48)) (SymTerm.const 0),
        .op 531 10000 (t12) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 538 10275 (t43) (SyncOpSym.cpIssue (t49) (t49)) (SymTerm.const 0),
        .op 541 10278 (t43) (SyncOpSym.cpIssue (t50) (t50)) (SymTerm.const 0),
        .op 556 10284 (t51) (SyncOpSym.cpIssue (t52) (t52)) (SymTerm.const 0),
        .op 559 10287 (t51) (SyncOpSym.cpIssue (t53) (t53)) (SymTerm.const 0),
        .op 751 10482 (t43) (SyncOpSym.cpWait (t49)) (SymTerm.const 0),
        .op 751 10482 (t43) (SyncOpSym.cpWait (t50)) (SymTerm.const 0),
        .op 751 10482 (t51) (SyncOpSym.cpWait (t52)) (SymTerm.const 0),
        .op 751 10482 (t51) (SyncOpSym.cpWait (t53)) (SymTerm.const 0),
        .op 752 20000 (t12) (SyncOpSym.barSync 0 (none)) (t12),
        .op 762 20492 (t54) (SyncOpSym.cpIssue (t55) (t55)) (SymTerm.const 0),
        .op 765 20495 (t54) (SyncOpSym.cpIssue (t56) (t56)) (SymTerm.const 0),
        .op 770 20500 (t54) (SyncOpSym.cpIssue (t57) (t57)) (SymTerm.const 0),
        .op 773 20503 (t54) (SyncOpSym.cpIssue (t58) (t58)) (SymTerm.const 0),
        .op 818 30000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 822 40000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 826 50000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 830 60000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 834 70000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 838 80000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 842 90000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 846 100000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .loop 0 1125 110000 (t54) (t62) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t60) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t61))) (SymTerm.const (-2147483648))) [
          .op 1160 889 (t63) (SyncOpSym.cpWait (t55)) (SymTerm.const 0),
          .op 1160 889 (t63) (SyncOpSym.cpWait (t56)) (SymTerm.const 0),
          .op 1160 889 (t63) (SyncOpSym.cpWait (t57)) (SymTerm.const 0),
          .op 1160 889 (t63) (SyncOpSym.cpWait (t58)) (SymTerm.const 0),
          .op 1160 889 (t65) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t66) (SymTerm.const 32)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1160 889 (t65) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t66) (SymTerm.const 33)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1160 889 (t65) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t66) (SymTerm.const 34)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1160 889 (t65) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t66) (SymTerm.const 35)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 1161 10000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (t68),
          .op 1168 10897 (t54) (SyncOpSym.cpIssue (t70) (t70)) (SymTerm.const 0),
          .op 1170 10899 (t54) (SyncOpSym.cpIssue (t71) (t71)) (SymTerm.const 0),
          .op 1174 10903 (t54) (SyncOpSym.cpIssue (t72) (t72)) (SymTerm.const 0),
          .op 1176 10905 (t54) (SyncOpSym.cpIssue (t73) (t73)) (SymTerm.const 0),
          .op 1275 11004 (t54) (SyncOpSym.cpWait (t70)) (SymTerm.const 0),
          .op 1275 11004 (t54) (SyncOpSym.cpWait (t71)) (SymTerm.const 0),
          .op 1275 11004 (t54) (SyncOpSym.cpWait (t72)) (SymTerm.const 0),
          .op 1275 11004 (t54) (SyncOpSym.cpWait (t73)) (SymTerm.const 0),
          .op 1276 20000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t68) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t54) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0)))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t62)))),
          .op 1292 21020 (t74) (SyncOpSym.cpIssue (t75) (t75)) (SymTerm.const 0),
          .op 1294 21022 (t74) (SyncOpSym.cpIssue (t76) (t76)) (SymTerm.const 0),
          .op 1299 21027 (t74) (SyncOpSym.cpIssue (t77) (t77)) (SymTerm.const 0),
          .op 1301 21029 (t74) (SyncOpSym.cpIssue (t78) (t78)) (SymTerm.const 0),
          .op 1349 30000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1353 40000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1357 50000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1361 60000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1365 70000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1369 80000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1373 90000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 1377 100000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0)
        ],
        .op 1766 120000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1770 130000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1774 140000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1778 150000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1782 160000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1786 170000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1790 180000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1794 190000 (t12) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 2182 200000 (t12) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t67) (SymTerm.app3 (Fn3.selp) (t54) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t62) (t62)) (SymTerm.const 0)))
      ] }
  ]
    objects := []
    cutLines := []
    cutFacts := []
    hasDynamicObjects := true }

end FA_2.flash_fwd_kernel.sm100_1baba86277.DLF
