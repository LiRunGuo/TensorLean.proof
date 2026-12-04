import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_hdim128_bf16_sm80.sm100.flash_bwd_hdim128_bf16_sm80
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.sm100_f1c1de48c8.DLF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 184 (Width.w32))) (SymTerm.const 63)
private def t1 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 31)) (SymTerm.const 26))) (SymTerm.const 6)
private def t2 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (t1))
private def t3 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.var (Var.sreg (SReg.nctaidX))))
private def t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t1)) (t3)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.nctaidX))) (SymTerm.const 1))) (SymTerm.var (Var.sreg (SReg.nctaidX)))
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t4)
private def t6 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))) (SymTerm.const 2)
private def t7 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (t6)))
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 184 (Width.w32))) (t7)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 264 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.var (Var.param 188 (Width.w32))))
private def t9 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (SymTerm.const 0)) (t8) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (t6))) (t7))
private def t10 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.var (Var.sreg (SReg.nctaidX))))) (SymTerm.const 6)) (t9)
private def t11 : SymTerm := SymTerm.app1 (Fn1.pnot) (t10)
private def t12 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 632 (Width.w8)))) (SymTerm.const 0))
private def t13 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t11) (t12)
private def t14 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.bound 900000)) (SymTerm.var (Var.sreg (SReg.nctaidX))))) (SymTerm.const 6)) (t9)
private def t15 : SymTerm := SymTerm.app1 (Fn1.pnot) (t14)
private def t16 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 1))
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 63)
private def t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.const 31)) (SymTerm.const 26))) (SymTerm.const 6)) (SymTerm.const 4294967295)
private def t19 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t18)
private def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t19)
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t20) (SymTerm.const 1)
private def t22 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t21) (t21)) (t21)
private def t23 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t12)) (t15)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t16)) (t22) (SymTerm.const 0))) (t15)) (t15))
private def t24 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (t11)
private def t25 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 24)
private def t26 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 0)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t27 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 1)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t28 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 2)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t29 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 3)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t30 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 4)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t31 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 5)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t32 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 6)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t33 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 7)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t34 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 8)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t35 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 9)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t36 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 10)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t37 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 11)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t38 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 12)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t39 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 13)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t40 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 14)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t41 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t25) (SymTerm.const 15)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t42 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t43 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t11) (t16)
private def t44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t24) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 1)) (SymTerm.const 0))
private def t45 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t18) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 1)) (SymTerm.const (-1))) (SymTerm.const (-1)))) (SymTerm.const 1)) (SymTerm.const 1)
private def t46 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 1) (SymTerm.var (Var.iter 1))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app1 (Fn1.pnot) (t45))))
private def t47 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (t21)
private def t48 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t47) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 1)) (SymTerm.const 1))) (SymTerm.const 24)
private def t49 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t13) (t11)
private def t50 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t49) (SymTerm.var (Var.iter 1))) (SymTerm.var (Var.iter 1))) (SymTerm.var (Var.iter 1))
private def t51 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t18) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const (-1)))) (SymTerm.const 1)) (SymTerm.const 1))
private def t52 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (t51))
private def t53 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t47) (SymTerm.var (Var.iter 1))) (SymTerm.const 24)
private def t54 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 16)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t55 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 17)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t56 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 18)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t57 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 19)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t58 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 1)))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 1)) (t21))
private def t59 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t50) (t58)
private def t60 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 20)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t61 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 21)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t62 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 22)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t63 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.const 23)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t64 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t49) (SymTerm.app3 (Fn3.selp) (t43) (t22) (SymTerm.const 0))

def summary : DlfSummary :=
  { ntid := 256
    params := [(184, Width.w32), (240, Width.w64), (248, Width.w64), (264, Width.w64), (188, Width.w32), (16, Width.w64), (64, Width.w64), (40, Width.w64), (88, Width.w64), (104, Width.w32), (472, Width.w64), (528, Width.w64), (536, Width.w64), (180, Width.w32), (544, Width.w64), (0, Width.w64), (48, Width.w64), (24, Width.w64), (72, Width.w64), (160, Width.w64), (464, Width.w8), (96, Width.w32), (212, Width.w32), (8, Width.w64), (56, Width.w64), (32, Width.w64), (80, Width.w64), (624, Width.w64), (196, Width.w32), (176, Width.w32), (504, Width.w64), (204, Width.w32), (224, Width.w64), (632, Width.w8), (640, Width.w64), (488, Width.w64), (584, Width.w64), (560, Width.w64), (608, Width.w64), (496, Width.w64), (592, Width.w64), (568, Width.w64), (616, Width.w64), (232, Width.w64), (448, Width.w64), (456, Width.w64)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
      items := [
        .loop 0 120 10000 (t2) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t5) (SymTerm.const 1)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t3) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.nctaidX))) (t5))) (SymTerm.const 2147483647)) [
          .op 277 10000 (t13) (SyncOpSym.barSync 0 (none)) (t23),
          .op 319 10310 (t24) (SyncOpSym.cpIssue (t26) (t26)) (SymTerm.const 0),
          .op 321 10312 (t24) (SyncOpSym.cpIssue (t27) (t27)) (SymTerm.const 0),
          .op 327 10318 (t24) (SyncOpSym.cpIssue (t28) (t28)) (SymTerm.const 0),
          .op 329 10320 (t24) (SyncOpSym.cpIssue (t29) (t29)) (SymTerm.const 0),
          .op 331 10322 (t24) (SyncOpSym.cpIssue (t30) (t30)) (SymTerm.const 0),
          .op 333 10324 (t24) (SyncOpSym.cpIssue (t31) (t31)) (SymTerm.const 0),
          .op 337 10328 (t24) (SyncOpSym.cpIssue (t32) (t32)) (SymTerm.const 0),
          .op 339 10330 (t24) (SyncOpSym.cpIssue (t33) (t33)) (SymTerm.const 0),
          .op 340 10331 (t24) (SyncOpSym.cpIssue (t34) (t34)) (SymTerm.const 0),
          .op 343 10334 (t24) (SyncOpSym.cpIssue (t35) (t35)) (SymTerm.const 0),
          .op 348 10339 (t24) (SyncOpSym.cpIssue (t36) (t36)) (SymTerm.const 0),
          .op 351 10342 (t24) (SyncOpSym.cpIssue (t37) (t37)) (SymTerm.const 0),
          .op 365 10356 (t24) (SyncOpSym.cpIssue (t38) (t38)) (SymTerm.const 0),
          .op 367 10358 (t24) (SyncOpSym.cpIssue (t39) (t39)) (SymTerm.const 0),
          .op 373 10364 (t24) (SyncOpSym.cpIssue (t40) (t40)) (SymTerm.const 0),
          .op 375 10366 (t24) (SyncOpSym.cpIssue (t41) (t41)) (SymTerm.const 0),
          .op 377 10368 (t24) (SyncOpSym.cpWait (t26)) (SymTerm.const 0),
          .op 377 10368 (t24) (SyncOpSym.cpWait (t27)) (SymTerm.const 0),
          .op 377 10368 (t24) (SyncOpSym.cpWait (t28)) (SymTerm.const 0),
          .op 377 10368 (t24) (SyncOpSym.cpWait (t29)) (SymTerm.const 0),
          .op 378 20000 (t11) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t42) (t13) (SymTerm.const 0))),
          .loop 1 472 30000 (t43) (t21) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t19) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t20))) (SymTerm.const (-2147483648))) [
            .op 495 485 (t44) (SyncOpSym.cpWait (t30)) (SymTerm.const 0),
            .op 495 485 (t44) (SyncOpSym.cpWait (t31)) (SymTerm.const 0),
            .op 495 485 (t44) (SyncOpSym.cpWait (t32)) (SymTerm.const 0),
            .op 495 485 (t44) (SyncOpSym.cpWait (t33)) (SymTerm.const 0),
            .op 495 485 (t44) (SyncOpSym.cpWait (t34)) (SymTerm.const 0),
            .op 495 485 (t44) (SyncOpSym.cpWait (t35)) (SymTerm.const 0),
            .op 495 485 (t44) (SyncOpSym.cpWait (t36)) (SymTerm.const 0),
            .op 495 485 (t44) (SyncOpSym.cpWait (t37)) (SymTerm.const 0),
            .op 495 485 (t44) (SyncOpSym.cpWait (t38)) (SymTerm.const 0),
            .op 495 485 (t44) (SyncOpSym.cpWait (t39)) (SymTerm.const 0),
            .op 495 485 (t44) (SyncOpSym.cpWait (t40)) (SymTerm.const 0),
            .op 495 485 (t44) (SyncOpSym.cpWait (t41)) (SymTerm.const 0),
            .op 495 485 (t46) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t48) (SymTerm.const 16)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
            .op 495 485 (t46) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t48) (SymTerm.const 17)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
            .op 495 485 (t46) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t48) (SymTerm.const 18)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
            .op 495 485 (t46) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t48) (SymTerm.const 19)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
            .op 495 485 (t46) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t48) (SymTerm.const 20)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
            .op 495 485 (t46) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t48) (SymTerm.const 21)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
            .op 495 485 (t46) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t48) (SymTerm.const 22)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
            .op 495 485 (t46) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t48) (SymTerm.const 23)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
            .op 496 10000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t42) (t50) (SymTerm.const 0))),
            .op 731 10720 (t52) (SyncOpSym.cpIssue (t54) (t54)) (SymTerm.const 0),
            .op 734 10723 (t52) (SyncOpSym.cpIssue (t55) (t55)) (SymTerm.const 0),
            .op 738 10727 (t52) (SyncOpSym.cpIssue (t56) (t56)) (SymTerm.const 0),
            .op 741 10730 (t52) (SyncOpSym.cpIssue (t57) (t57)) (SymTerm.const 0),
            .op 780 20000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t42) (t59) (SymTerm.const 0))),
            .op 829 30000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t42) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t59) (t58)) (SymTerm.const 0))),
            .op 840 30828 (t52) (SyncOpSym.cpIssue (t60) (t60)) (SymTerm.const 0),
            .op 842 30830 (t52) (SyncOpSym.cpIssue (t61) (t61)) (SymTerm.const 0),
            .op 845 30833 (t52) (SyncOpSym.cpIssue (t62) (t62)) (SymTerm.const 0),
            .op 847 30835 (t52) (SyncOpSym.cpIssue (t63) (t63)) (SymTerm.const 0)
          ],
          .op 1131 40000 (t11) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t42) (t64) (SymTerm.const 0))),
          .op 1185 50000 (t11) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t42) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t64) (t11)) (SymTerm.const 0)))
        ]
      ] }
  ]
    objects := []
    cutLines := []
    cutFacts := []
    hasDynamicObjects := true }

end FA_2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.sm100_f1c1de48c8.DLF
