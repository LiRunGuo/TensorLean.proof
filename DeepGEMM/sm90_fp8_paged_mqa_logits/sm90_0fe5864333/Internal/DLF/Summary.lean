import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_paged_mqa_logits.sm90.sm90_fp8_paged_mqa_logits
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».DLF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 8))
private def t1 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t0)
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t0) (SymTerm.const 8)
private def t3 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t2)
private def t4 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t0) (SymTerm.const 4))) (SymTerm.const 2)
private def t5 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t2) (SymTerm.const 4))) (SymTerm.const 2)
private def t6 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t1) (t3)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t4) (t5))
private def t7 : SymTerm := SymTerm.app1 (Fn1.pnot) (t6)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w64) (Width.w64)) (SymTerm.var (Var.ctaTrips 343))) (SymTerm.const 1))
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t8) (SymTerm.const 1)
private def t10 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.u, width := Width.w64 }) (t8) (SymTerm.const 18446744073709551614)
private def t11 : SymTerm := SymTerm.app2 (Fn2.carried 343 3 1011) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 343 3 1010) (SymTerm.const 0) (SymTerm.var (Var.iter 0))) (t11)
private def t13 : SymTerm := SymTerm.app1 (Fn1.pnot) (t12)
private def t14 : SymTerm := SymTerm.app2 (Fn2.carried 343 3 1015) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 0)))
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 4294967295)
private def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t16) (SymTerm.const 2863311531)) (SymTerm.const 33))) (SymTerm.const 3)
private def t18 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t16) (t17)) (SymTerm.const 3)
private def t19 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t18) (SymTerm.const 0))
private def t20 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 343 3 1010) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))) (SymTerm.app2 (Fn2.carried 343 3 1011) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))))
private def t21 : SymTerm := SymTerm.app2 (Fn2.carried 343 3 1015) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))
private def t22 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t20) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t21) (SymTerm.const 0)))
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t21) (SymTerm.const 4294967295)
private def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t23) (SymTerm.const 2863311531)) (SymTerm.const 33))) (SymTerm.const 3)
private def t25 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t23) (t24)) (SymTerm.const 3)
private def t26 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t22) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t25) (SymTerm.const 0))
private def t27 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t26)
private def t28 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t18) (SymTerm.const 8))
private def t29 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t22) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t25) (SymTerm.const 8))
private def t30 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t29)
private def t31 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t18) (SymTerm.const 16))
private def t32 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t22) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t25) (SymTerm.const 16))
private def t33 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t32)
private def t34 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t14) (SymTerm.const 2863311531)) (SymTerm.const 33)
private def t35 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (t34)
private def t36 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t35) (SymTerm.const 3))) (SymTerm.const 3)
private def t37 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.const 0))
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t35) (SymTerm.const 1)
private def t39 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t40 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 343 3 1015) (SymTerm.const 0) (SymTerm.const 0)) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t41 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.const (-1)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t40) (SymTerm.const 1)) (SymTerm.const 1))
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t21) (SymTerm.const 2863311531)) (SymTerm.const 33))) (SymTerm.const 3)
private def t43 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t21) (t42)) (SymTerm.const 3)
private def t44 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t41) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t20) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 0))) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)
private def t45 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t44) (SymTerm.const 0)
private def t46 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.const 8))
private def t47 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t41) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t20) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 8))) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)
private def t48 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t47) (SymTerm.const 0)
private def t49 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.const 16))
private def t50 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t41) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t20) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 16))) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)
private def t51 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t50) (SymTerm.const 0)
private def t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def t53 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t52) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t54 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t52) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t53) (SymTerm.const 3))) (SymTerm.const 3)
private def t55 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t54) (SymTerm.const 0)
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t53) (SymTerm.const 1)
private def t57 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
private def t58 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)
private def t59 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)
private def t60 : SymTerm := SymTerm.app3 (Fn3.selp) (t57) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t58) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t59)) (SymTerm.const 1) (SymTerm.const 0)))
private def t61 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t60) (SymTerm.const 0)
private def t62 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t54) (SymTerm.const 8)
private def t63 : SymTerm := SymTerm.app3 (Fn3.selp) (t57) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t58) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t59)) (SymTerm.const 1) (SymTerm.const 0)))
private def t64 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t63) (SymTerm.const 0)
private def t65 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t54) (SymTerm.const 16)
private def t66 : SymTerm := SymTerm.app3 (Fn3.selp) (t57) (SymTerm.const 0) (t58)
private def t67 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t66) (SymTerm.const 0)
private def t68 : SymTerm := SymTerm.app3 (Fn3.selp) (t57) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t68) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.const 1) (SymTerm.const 0))) (SymTerm.const 1)
private def t70 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app3 (Fn3.selp) (t6) (SymTerm.const 1) (SymTerm.const 0))
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w64) (Width.w64)) (SymTerm.var (Var.ctaTrips 183))) (SymTerm.const 1))
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t71) (SymTerm.const 1)
private def t73 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.u, width := Width.w64 }) (t71) (SymTerm.const 18446744073709551614)
private def t74 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1011) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t75 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 183 3 1010) (SymTerm.const 0) (SymTerm.var (Var.iter 0))) (t74)
private def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t74) (SymTerm.const 1)
private def t77 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.const 0)
private def t78 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t76) (t3)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t76) (t3)) (t77))
private def t79 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (t75)) (SymTerm.app1 (Fn1.pnot) (t78))
private def t80 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1031) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t81 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t80) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t82 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t80) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t81) (SymTerm.const 3))) (SymTerm.const 3)
private def t83 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t82) (SymTerm.const 0))
private def t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.not) { basic := Basic.b, width := Width.w32 }) (t81)) (SymTerm.const 1)
private def t85 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 183 3 1031) (SymTerm.const 0) (SymTerm.const 0)) (SymTerm.const 2863311531)) (SymTerm.const 33))
private def t86 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.const (-1)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.not) { basic := Basic.b, width := Width.w32 }) (t85)) (SymTerm.const 1)) (SymTerm.const 1))
private def t87 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1011) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))
private def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t87) (SymTerm.const 1)
private def t89 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 183 3 1010) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))) (t87))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t88) (t3)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t88) (t3)) (t77))))
private def t90 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1031) (SymTerm.const 0) (SymTerm.var (Var.bound 900000))
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w64)) (Width.w32) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t90) (SymTerm.const 2863311531)) (SymTerm.const 33))) (SymTerm.const 3)
private def t92 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t90) (t91)) (SymTerm.const 3)
private def t93 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t89) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t92) (SymTerm.const 0))
private def t94 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t86) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (t93) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)) (SymTerm.const 0)
private def t95 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t82) (SymTerm.const 8))
private def t96 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t89) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t92) (SymTerm.const 8))
private def t97 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t86) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (t96) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)) (SymTerm.const 0)
private def t98 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t79) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t82) (SymTerm.const 16))
private def t99 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t89) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t92) (SymTerm.const 16))
private def t100 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t86) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (SymTerm.app3 (Fn3.selp) (t99) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 1)) (SymTerm.const 0)
private def t101 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 67108864) (SymTerm.var (Var.iter 0))
private def t102 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 237568) (SymTerm.var (Var.tid))) (t101)
private def t103 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t93))
private def t104 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t96)
private def t105 : SymTerm := SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (SymTerm.var (Var.iter 0)) (t99)
private def t106 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 241664) (SymTerm.var (Var.tid))) (t101)
private def t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.not) { basic := Basic.b, width := Width.w32 }) (t53)) (SymTerm.const 1)
private def t108 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t60) (SymTerm.const 1)) (SymTerm.const 0)
private def t109 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t63) (SymTerm.const 1)) (SymTerm.const 0)
private def t110 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t66) (SymTerm.const 1)) (SymTerm.const 0)
private def t111 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 291840) (SymTerm.var (Var.tid))) (t101)
private def t112 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 295936) (SymTerm.var (Var.tid))) (t101)
private def t113 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t72) (SymTerm.const 0)
private def t114 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t72) (SymTerm.const 3)
private def t115 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t72) (SymTerm.const 3)
private def t116 : SymTerm := SymTerm.app3 (Fn3.selp) (t70) (SymTerm.app3 (Fn3.selp) (t113) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t114) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t115)) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 0)
private def t117 : SymTerm := SymTerm.app3 (Fn3.selp) (t70) (SymTerm.app3 (Fn3.selp) (t113) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t114) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t115)) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 0)
private def t118 : SymTerm := SymTerm.app3 (Fn3.selp) (t70) (SymTerm.app3 (Fn3.selp) (t113) (SymTerm.const 0) (t114)) (SymTerm.const 0)
private def t119 : SymTerm := SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t9) (SymTerm.const 0)
private def t120 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t9) (SymTerm.const 3)
private def t121 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t9) (SymTerm.const 3)
private def t122 : SymTerm := SymTerm.app3 (Fn3.selp) (t7) (SymTerm.app3 (Fn3.selp) (t119) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t120) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t121)) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 0)
private def t123 : SymTerm := SymTerm.app3 (Fn3.selp) (t7) (SymTerm.app3 (Fn3.selp) (t119) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t120) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t121)) (SymTerm.const 1) (SymTerm.const 0)))) (SymTerm.const 0)
private def t124 : SymTerm := SymTerm.app3 (Fn3.selp) (t7) (SymTerm.app3 (Fn3.selp) (t119) (SymTerm.const 0) (t120)) (SymTerm.const 0)
private def t125 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 343 3 1007) (SymTerm.const 0) (SymTerm.var (Var.iter 0))) (SymTerm.const 4)
private def t126 : SymTerm := SymTerm.app2 (Fn2.carried 343 3 1013) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t127 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t125) (t126)
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 1)
private def t129 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1034) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t130 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t1) (SymTerm.const 4)))) (SymTerm.const 63)) (SymTerm.const 6)
private def t131 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t128) (SymTerm.const 4)))) (SymTerm.const 63)) (SymTerm.const 6)
private def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.const 4)
private def t133 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t132) (t130)
private def t134 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 1)
private def t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 183 3 1035) (SymTerm.const 0) (SymTerm.var (Var.iter 0))) (SymTerm.const 4)
private def t136 : SymTerm := SymTerm.app2 (Fn2.carried 183 3 1036) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t137 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t135) (t136)
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t129) (SymTerm.const 1)
private def t139 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t134) (SymTerm.const 4)))) (SymTerm.const 63)) (SymTerm.const 6)
private def t140 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t138) (SymTerm.const 4)))) (SymTerm.const 63)) (SymTerm.const 6)

def summary : DlfSummary :=
  { ntid := 640
    params := [(48, Width.w64), (16, Width.w64), (32, Width.w64), (8, Width.w32), (24, Width.w64), (4, Width.w32)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 94 3 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .loop 0 343 4 (t7) (t9) (t10) [
          .op 376 0 (t19) (SyncOpSym.mbarArrive 27672 (SymTerm.const 1) (SymTerm.const 0)) (t27),
          .op 376 1 (t28) (SyncOpSym.mbarArrive 27680 (SymTerm.const 1) (SymTerm.const 0)) (t30),
          .op 376 2 (t31) (SyncOpSym.mbarArrive 27688 (SymTerm.const 1) (SymTerm.const 0)) (t33),
          .op 388 3 (t37) (SyncOpSym.mbarWaitParity 27648 (t38)) (t45),
          .op 388 4 (t46) (SyncOpSym.mbarWaitParity 27656 (t38)) (t48),
          .op 388 5 (t49) (SyncOpSym.mbarWaitParity 27664 (t38)) (t51),
          .op 462 6 (t55) (SyncOpSym.mbarWaitParity 56320 (t56)) (t61),
          .op 462 7 (t62) (SyncOpSym.mbarWaitParity 56328 (t56)) (t64),
          .op 462 8 (t65) (SyncOpSym.mbarWaitParity 56336 (t56)) (t67),
          .op 481 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 481 10 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
          .op 493 11 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 493 12 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
          .op 505 13 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 505 14 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
          .op 517 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 517 16 (SymTerm.const 1) (SyncOpSym.wgIssue 0) (t68),
          .op 518 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 518 18 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
          .op 531 19 (SymTerm.const 1) (SyncOpSym.wgWait 0 0) (t69),
          .op 531 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 533 21 (t55) (SyncOpSym.mbarArrive 56344 (SymTerm.const 1) (SymTerm.const 0)) (t60),
          .op 533 22 (t62) (SyncOpSym.mbarArrive 56352 (SymTerm.const 1) (SymTerm.const 0)) (t63),
          .op 533 23 (t65) (SyncOpSym.mbarArrive 56360 (SymTerm.const 1) (SymTerm.const 0)) (t66),
          .op 607 24 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 611 25 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 615 26 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 619 27 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0)
        ]
      ] },
    { threads := [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 94 3 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .loop 0 343 4 (t7) (t9) (t10) [
          .op 376 0 (t19) (SyncOpSym.mbarArrive 27672 (SymTerm.const 1) (SymTerm.const 0)) (t27),
          .op 376 1 (t28) (SyncOpSym.mbarArrive 27680 (SymTerm.const 1) (SymTerm.const 0)) (t30),
          .op 376 2 (t31) (SyncOpSym.mbarArrive 27688 (SymTerm.const 1) (SymTerm.const 0)) (t33),
          .op 388 3 (t37) (SyncOpSym.mbarWaitParity 27648 (t38)) (t45),
          .op 388 4 (t46) (SyncOpSym.mbarWaitParity 27656 (t38)) (t48),
          .op 388 5 (t49) (SyncOpSym.mbarWaitParity 27664 (t38)) (t51),
          .op 462 6 (t55) (SyncOpSym.mbarWaitParity 84992 (t56)) (t61),
          .op 462 7 (t62) (SyncOpSym.mbarWaitParity 85000 (t56)) (t64),
          .op 462 8 (t65) (SyncOpSym.mbarWaitParity 85008 (t56)) (t67),
          .op 481 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 481 10 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 493 11 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 493 12 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 505 13 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 505 14 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 517 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 517 16 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t68),
          .op 518 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 518 18 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
          .op 531 19 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t69),
          .op 531 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 533 21 (t55) (SyncOpSym.mbarArrive 85016 (SymTerm.const 1) (SymTerm.const 0)) (t60),
          .op 533 22 (t62) (SyncOpSym.mbarArrive 85024 (SymTerm.const 1) (SymTerm.const 0)) (t63),
          .op 533 23 (t65) (SyncOpSym.mbarArrive 85032 (SymTerm.const 1) (SymTerm.const 0)) (t66),
          .op 607 24 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 611 25 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 615 26 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 619 27 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0)
        ]
      ] },
    { threads := [256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 94 3 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .loop 0 343 4 (t7) (t9) (t10) [
          .op 376 0 (t19) (SyncOpSym.mbarArrive 27672 (SymTerm.const 1) (SymTerm.const 0)) (t27),
          .op 376 1 (t28) (SyncOpSym.mbarArrive 27680 (SymTerm.const 1) (SymTerm.const 0)) (t30),
          .op 376 2 (t31) (SyncOpSym.mbarArrive 27688 (SymTerm.const 1) (SymTerm.const 0)) (t33),
          .op 388 3 (t37) (SyncOpSym.mbarWaitParity 27648 (t38)) (t45),
          .op 388 4 (t46) (SyncOpSym.mbarWaitParity 27656 (t38)) (t48),
          .op 388 5 (t49) (SyncOpSym.mbarWaitParity 27664 (t38)) (t51),
          .op 462 6 (t55) (SyncOpSym.mbarWaitParity 113664 (t56)) (t61),
          .op 462 7 (t62) (SyncOpSym.mbarWaitParity 113672 (t56)) (t64),
          .op 462 8 (t65) (SyncOpSym.mbarWaitParity 113680 (t56)) (t67),
          .op 481 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 481 10 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 493 11 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 493 12 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 505 13 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 505 14 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 517 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 517 16 (SymTerm.const 1) (SyncOpSym.wgIssue 2) (t68),
          .op 518 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 518 18 (SymTerm.const 1) (SyncOpSym.wgCommit 2) (SymTerm.const 0),
          .op 531 19 (SymTerm.const 1) (SyncOpSym.wgWait 2 0) (t69),
          .op 531 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 533 21 (t55) (SyncOpSym.mbarArrive 113688 (SymTerm.const 1) (SymTerm.const 0)) (t60),
          .op 533 22 (t62) (SyncOpSym.mbarArrive 113696 (SymTerm.const 1) (SymTerm.const 0)) (t63),
          .op 533 23 (t65) (SyncOpSym.mbarArrive 113704 (SymTerm.const 1) (SymTerm.const 0)) (t66),
          .op 607 24 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 611 25 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 615 26 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 619 27 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0)
        ]
      ] },
    { threads := [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 94 3 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .loop 0 343 4 (t7) (t9) (t10) [
          .op 376 0 (t19) (SyncOpSym.mbarArrive 27672 (SymTerm.const 1) (SymTerm.const 0)) (t27),
          .op 376 1 (t28) (SyncOpSym.mbarArrive 27680 (SymTerm.const 1) (SymTerm.const 0)) (t30),
          .op 376 2 (t31) (SyncOpSym.mbarArrive 27688 (SymTerm.const 1) (SymTerm.const 0)) (t33),
          .op 388 3 (t37) (SyncOpSym.mbarWaitParity 27648 (t38)) (t45),
          .op 388 4 (t46) (SyncOpSym.mbarWaitParity 27656 (t38)) (t48),
          .op 388 5 (t49) (SyncOpSym.mbarWaitParity 27664 (t38)) (t51),
          .op 462 6 (t55) (SyncOpSym.mbarWaitParity 142336 (t56)) (t61),
          .op 462 7 (t62) (SyncOpSym.mbarWaitParity 142344 (t56)) (t64),
          .op 462 8 (t65) (SyncOpSym.mbarWaitParity 142352 (t56)) (t67),
          .op 481 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 481 10 (SymTerm.const 1) (SyncOpSym.wgCommit 3) (SymTerm.const 0),
          .op 493 11 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 493 12 (SymTerm.const 1) (SyncOpSym.wgCommit 3) (SymTerm.const 0),
          .op 505 13 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 505 14 (SymTerm.const 1) (SyncOpSym.wgCommit 3) (SymTerm.const 0),
          .op 517 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 517 16 (SymTerm.const 1) (SyncOpSym.wgIssue 3) (t68),
          .op 518 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 518 18 (SymTerm.const 1) (SyncOpSym.wgCommit 3) (SymTerm.const 0),
          .op 531 19 (SymTerm.const 1) (SyncOpSym.wgWait 3 0) (t69),
          .op 531 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
          .op 533 21 (t55) (SyncOpSym.mbarArrive 142360 (SymTerm.const 1) (SymTerm.const 0)) (t60),
          .op 533 22 (t62) (SyncOpSym.mbarArrive 142368 (SymTerm.const 1) (SymTerm.const 0)) (t63),
          .op 533 23 (t65) (SyncOpSym.mbarArrive 142376 (SymTerm.const 1) (SymTerm.const 0)) (t66),
          .op 607 24 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 611 25 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 615 26 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 619 27 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0)
        ]
      ] },
    { threads := [512]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 23 1 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 36 2 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 52 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 94 17 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .op 152 18 (t70) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 162 19 (t70) (SyncOpSym.tmaLoadAt 27648 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 165888) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 64))) (SymTerm.const 0),
        .op 165 20 (t70) (SyncOpSym.tmaLoadAt 27648 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 168960) (SymTerm.var (Var.tid))) (SymTerm.var (Var.tmapBytes 448))) (SymTerm.const 0),
        .op 167 21 (t70) (SyncOpSym.mbarArrive 27648 (SymTerm.const 1) (SymTerm.const 8448)) (SymTerm.const 0),
        .loop 0 183 22 (t70) (t72) (t73) [
          .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
          .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
          .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
          .op 221 3 (t79) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
          .op 232 4 (t83) (SyncOpSym.tmaLoadAt 27648 (t102) (SymTerm.var (Var.tmapBytes 64))) (t103),
          .op 232 5 (t95) (SyncOpSym.tmaLoadAt 27656 (t102) (SymTerm.var (Var.tmapBytes 64))) (t104),
          .op 232 6 (t98) (SyncOpSym.tmaLoadAt 27664 (t102) (SymTerm.var (Var.tmapBytes 64))) (t105),
          .op 236 7 (t83) (SyncOpSym.tmaLoadAt 27648 (t106) (SymTerm.var (Var.tmapBytes 448))) (t103),
          .op 236 8 (t95) (SyncOpSym.tmaLoadAt 27656 (t106) (SymTerm.var (Var.tmapBytes 448))) (t104),
          .op 236 9 (t98) (SyncOpSym.tmaLoadAt 27664 (t106) (SymTerm.var (Var.tmapBytes 448))) (t105),
          .op 238 10 (t83) (SyncOpSym.mbarArrive 27648 (SymTerm.const 1) (SymTerm.const 8448)) (t103),
          .op 238 11 (t95) (SyncOpSym.mbarArrive 27656 (SymTerm.const 1) (SymTerm.const 8448)) (t104),
          .op 238 12 (t98) (SyncOpSym.mbarArrive 27664 (SymTerm.const 1) (SymTerm.const 8448)) (t105),
          .op 258 13 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 271 14 (t55) (SyncOpSym.mbarWaitParity 56344 (t107)) (t108),
          .op 271 15 (t62) (SyncOpSym.mbarWaitParity 56352 (t107)) (t109),
          .op 271 16 (t65) (SyncOpSym.mbarWaitParity 56360 (t107)) (t110),
          .op 276 17 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
          .op 285 18 (t55) (SyncOpSym.tmaLoadAt 56320 (t111) (SymTerm.var (Var.tmapBytes 192))) (t60),
          .op 285 19 (t62) (SyncOpSym.tmaLoadAt 56328 (t111) (SymTerm.var (Var.tmapBytes 192))) (t63),
          .op 285 20 (t65) (SyncOpSym.tmaLoadAt 56336 (t111) (SymTerm.var (Var.tmapBytes 192))) (t66),
          .op 289 21 (t55) (SyncOpSym.tmaLoadAt 56320 (t112) (SymTerm.var (Var.tmapBytes 320))) (t60),
          .op 289 22 (t62) (SyncOpSym.tmaLoadAt 56328 (t112) (SymTerm.var (Var.tmapBytes 320))) (t63),
          .op 289 23 (t65) (SyncOpSym.tmaLoadAt 56336 (t112) (SymTerm.var (Var.tmapBytes 320))) (t66),
          .op 291 24 (t55) (SyncOpSym.mbarArrive 56320 (SymTerm.const 1) (SymTerm.const 8448)) (t60),
          .op 291 25 (t62) (SyncOpSym.mbarArrive 56328 (SymTerm.const 1) (SymTerm.const 8448)) (t63),
          .op 291 26 (t65) (SyncOpSym.mbarArrive 56336 (SymTerm.const 1) (SymTerm.const 8448)) (t66)
        ]
      ] },
    { threads := [513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 23 1 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 36 2 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 52 4 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 94 5 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .op 152 6 (t70) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .loop 0 183 7 (t70) (t72) (t73) [
          .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
          .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
          .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
          .op 221 3 (t79) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
          .op 258 4 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 271 5 (t55) (SyncOpSym.mbarWaitParity 56344 (t107)) (t108),
          .op 271 6 (t62) (SyncOpSym.mbarWaitParity 56352 (t107)) (t109),
          .op 271 7 (t65) (SyncOpSym.mbarWaitParity 56360 (t107)) (t110),
          .op 276 8 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0)
        ]
      ] },
    { threads := [544]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 52 3 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 94 10 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .loop 0 183 11 (t70) (t72) (t73) [
          .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
          .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
          .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
          .op 258 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 271 4 (t55) (SyncOpSym.mbarWaitParity 85016 (t107)) (t108),
          .op 271 5 (t62) (SyncOpSym.mbarWaitParity 85024 (t107)) (t109),
          .op 271 6 (t65) (SyncOpSym.mbarWaitParity 85032 (t107)) (t110),
          .op 276 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
          .op 285 8 (t55) (SyncOpSym.tmaLoadAt 84992 (t111) (SymTerm.var (Var.tmapBytes 192))) (t60),
          .op 285 9 (t62) (SyncOpSym.tmaLoadAt 85000 (t111) (SymTerm.var (Var.tmapBytes 192))) (t63),
          .op 285 10 (t65) (SyncOpSym.tmaLoadAt 85008 (t111) (SymTerm.var (Var.tmapBytes 192))) (t66),
          .op 289 11 (t55) (SyncOpSym.tmaLoadAt 84992 (t112) (SymTerm.var (Var.tmapBytes 320))) (t60),
          .op 289 12 (t62) (SyncOpSym.tmaLoadAt 85000 (t112) (SymTerm.var (Var.tmapBytes 320))) (t63),
          .op 289 13 (t65) (SyncOpSym.tmaLoadAt 85008 (t112) (SymTerm.var (Var.tmapBytes 320))) (t66),
          .op 291 14 (t55) (SyncOpSym.mbarArrive 84992 (SymTerm.const 1) (SymTerm.const 8448)) (t60),
          .op 291 15 (t62) (SyncOpSym.mbarArrive 85000 (SymTerm.const 1) (SymTerm.const 8448)) (t63),
          .op 291 16 (t65) (SyncOpSym.mbarArrive 85008 (SymTerm.const 1) (SymTerm.const 8448)) (t66)
        ]
      ] },
    { threads := [545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 52 3 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 94 4 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .loop 0 183 5 (t70) (t72) (t73) [
          .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
          .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
          .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
          .op 258 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 271 4 (t55) (SyncOpSym.mbarWaitParity 85016 (t107)) (t108),
          .op 271 5 (t62) (SyncOpSym.mbarWaitParity 85024 (t107)) (t109),
          .op 271 6 (t65) (SyncOpSym.mbarWaitParity 85032 (t107)) (t110),
          .op 276 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0)
        ]
      ] },
    { threads := [576]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 52 3 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 94 10 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .loop 0 183 11 (t70) (t72) (t73) [
          .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
          .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
          .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
          .op 258 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 271 4 (t55) (SyncOpSym.mbarWaitParity 113688 (t107)) (t108),
          .op 271 5 (t62) (SyncOpSym.mbarWaitParity 113696 (t107)) (t109),
          .op 271 6 (t65) (SyncOpSym.mbarWaitParity 113704 (t107)) (t110),
          .op 276 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
          .op 285 8 (t55) (SyncOpSym.tmaLoadAt 113664 (t111) (SymTerm.var (Var.tmapBytes 192))) (t60),
          .op 285 9 (t62) (SyncOpSym.tmaLoadAt 113672 (t111) (SymTerm.var (Var.tmapBytes 192))) (t63),
          .op 285 10 (t65) (SyncOpSym.tmaLoadAt 113680 (t111) (SymTerm.var (Var.tmapBytes 192))) (t66),
          .op 289 11 (t55) (SyncOpSym.tmaLoadAt 113664 (t112) (SymTerm.var (Var.tmapBytes 320))) (t60),
          .op 289 12 (t62) (SyncOpSym.tmaLoadAt 113672 (t112) (SymTerm.var (Var.tmapBytes 320))) (t63),
          .op 289 13 (t65) (SyncOpSym.tmaLoadAt 113680 (t112) (SymTerm.var (Var.tmapBytes 320))) (t66),
          .op 291 14 (t55) (SyncOpSym.mbarArrive 113664 (SymTerm.const 1) (SymTerm.const 8448)) (t60),
          .op 291 15 (t62) (SyncOpSym.mbarArrive 113672 (SymTerm.const 1) (SymTerm.const 8448)) (t63),
          .op 291 16 (t65) (SyncOpSym.mbarArrive 113680 (SymTerm.const 1) (SymTerm.const 8448)) (t66)
        ]
      ] },
    { threads := [577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 52 3 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 94 4 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .loop 0 183 5 (t70) (t72) (t73) [
          .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
          .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
          .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
          .op 258 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 271 4 (t55) (SyncOpSym.mbarWaitParity 113688 (t107)) (t108),
          .op 271 5 (t62) (SyncOpSym.mbarWaitParity 113696 (t107)) (t109),
          .op 271 6 (t65) (SyncOpSym.mbarWaitParity 113704 (t107)) (t110),
          .op 276 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0)
        ]
      ] },
    { threads := [608]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 52 3 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 94 10 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .loop 0 183 11 (t70) (t72) (t73) [
          .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
          .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
          .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
          .op 258 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 271 4 (t55) (SyncOpSym.mbarWaitParity 142360 (t107)) (t108),
          .op 271 5 (t62) (SyncOpSym.mbarWaitParity 142368 (t107)) (t109),
          .op 271 6 (t65) (SyncOpSym.mbarWaitParity 142376 (t107)) (t110),
          .op 276 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
          .op 285 8 (t55) (SyncOpSym.tmaLoadAt 142336 (t111) (SymTerm.var (Var.tmapBytes 192))) (t60),
          .op 285 9 (t62) (SyncOpSym.tmaLoadAt 142344 (t111) (SymTerm.var (Var.tmapBytes 192))) (t63),
          .op 285 10 (t65) (SyncOpSym.tmaLoadAt 142352 (t111) (SymTerm.var (Var.tmapBytes 192))) (t66),
          .op 289 11 (t55) (SyncOpSym.tmaLoadAt 142336 (t112) (SymTerm.var (Var.tmapBytes 320))) (t60),
          .op 289 12 (t62) (SyncOpSym.tmaLoadAt 142344 (t112) (SymTerm.var (Var.tmapBytes 320))) (t63),
          .op 289 13 (t65) (SyncOpSym.tmaLoadAt 142352 (t112) (SymTerm.var (Var.tmapBytes 320))) (t66),
          .op 291 14 (t55) (SyncOpSym.mbarArrive 142336 (SymTerm.const 1) (SymTerm.const 8448)) (t60),
          .op 291 15 (t62) (SyncOpSym.mbarArrive 142344 (SymTerm.const 1) (SymTerm.const 8448)) (t63),
          .op 291 16 (t65) (SyncOpSym.mbarArrive 142352 (SymTerm.const 1) (SymTerm.const 8448)) (t66)
        ]
      ] },
    { threads := [609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639]
      items := [
        .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 36 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 42 2 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 52 3 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 94 4 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 640) (SymTerm.const 0),
        .loop 0 183 5 (t70) (t72) (t73) [
          .op 212 0 (t83) (SyncOpSym.mbarWaitParity 27672 (t84)) (t94),
          .op 212 1 (t95) (SyncOpSym.mbarWaitParity 27680 (t84)) (t97),
          .op 212 2 (t98) (SyncOpSym.mbarWaitParity 27688 (t84)) (t100),
          .op 258 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 271 4 (t55) (SyncOpSym.mbarWaitParity 142360 (t107)) (t108),
          .op 271 5 (t62) (SyncOpSym.mbarWaitParity 142368 (t107)) (t109),
          .op 271 6 (t65) (SyncOpSym.mbarWaitParity 142376 (t107)) (t110),
          .op 276 7 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0)
        ]
      ] }
  ]
    objects := [
    { objId := 138360, need := SymTerm.const 512, phases := SymTerm.app3 (Fn3.selp) (t7) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (t9) (t26)) (SymTerm.const 0), symmetric := false },
    { objId := 138400, need := SymTerm.const 512, phases := SymTerm.app3 (Fn3.selp) (t7) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (t9) (t29)) (SymTerm.const 0), symmetric := false },
    { objId := 138440, need := SymTerm.const 512, phases := SymTerm.app3 (Fn3.selp) (t7) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (t9) (t32)) (SymTerm.const 0), symmetric := false },
    { objId := 138240, need := SymTerm.const 8449, phases := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t70) (SymTerm.app3 (Fn3.selp) (t70) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (t72) (t93)) (SymTerm.const 0)), symmetric := false },
    { objId := 138280, need := SymTerm.const 8449, phases := SymTerm.app3 (Fn3.selp) (t70) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (t72) (t96)) (SymTerm.const 0), symmetric := false },
    { objId := 138320, need := SymTerm.const 8449, phases := SymTerm.app3 (Fn3.selp) (t70) (SymTerm.app3 (Fn3.reduce (RedOp.iadd) 900000) (SymTerm.const 0) (t72) (t99)) (SymTerm.const 0), symmetric := false },
    { objId := 281600, need := SymTerm.const 8449, phases := t116, symmetric := false },
    { objId := 281640, need := SymTerm.const 8449, phases := t117, symmetric := false },
    { objId := 281680, need := SymTerm.const 8449, phases := t118, symmetric := false },
    { objId := 281720, need := SymTerm.const 128, phases := t122, symmetric := false },
    { objId := 281760, need := SymTerm.const 128, phases := t123, symmetric := false },
    { objId := 281800, need := SymTerm.const 128, phases := t124, symmetric := false },
    { objId := 424960, need := SymTerm.const 8449, phases := t116, symmetric := false },
    { objId := 425000, need := SymTerm.const 8449, phases := t117, symmetric := false },
    { objId := 425040, need := SymTerm.const 8449, phases := t118, symmetric := false },
    { objId := 425080, need := SymTerm.const 128, phases := t122, symmetric := false },
    { objId := 425120, need := SymTerm.const 128, phases := t123, symmetric := false },
    { objId := 425160, need := SymTerm.const 128, phases := t124, symmetric := false },
    { objId := 568320, need := SymTerm.const 8449, phases := t116, symmetric := false },
    { objId := 568360, need := SymTerm.const 8449, phases := t117, symmetric := false },
    { objId := 568400, need := SymTerm.const 8449, phases := t118, symmetric := false },
    { objId := 568440, need := SymTerm.const 128, phases := t122, symmetric := false },
    { objId := 568480, need := SymTerm.const 128, phases := t123, symmetric := false },
    { objId := 568520, need := SymTerm.const 128, phases := t124, symmetric := false },
    { objId := 711680, need := SymTerm.const 8449, phases := t116, symmetric := false },
    { objId := 711720, need := SymTerm.const 8449, phases := t117, symmetric := false },
    { objId := 711760, need := SymTerm.const 8449, phases := t118, symmetric := false },
    { objId := 711800, need := SymTerm.const 128, phases := t122, symmetric := false },
    { objId := 711840, need := SymTerm.const 128, phases := t123, symmetric := false },
    { objId := 711880, need := SymTerm.const 128, phases := t124, symmetric := false },
    { objId := 1, need := SymTerm.const 640, phases := SymTerm.const 1, symmetric := false }
  ]
    cutLines := []
    cutFacts := []
    hasDynamicObjects := true
    carriedFolds := [
    { site := 343, regClass := 3, regIdx := 1010, depth := 0, init := SymTerm.var (Var.param 0 (Width.w32)), update := t11 },
    { site := 343, regClass := 3, regIdx := 1011, depth := 0, init := t1, update := SymTerm.app3 (Fn3.selp) (t127) (t11) (t128) },
    { site := 343, regClass := 3, regIdx := 1015, depth := 0, init := SymTerm.const 0, update := SymTerm.app3 (Fn3.selp) (t12) (t14) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 1)) },
    { site := 183, regClass := 3, regIdx := 1010, depth := 0, init := SymTerm.var (Var.param 0 (Width.w32)), update := t74 },
    { site := 183, regClass := 3, regIdx := 1011, depth := 0, init := t1, update := t129 },
    { site := 183, regClass := 3, regIdx := 1031, depth := 0, init := SymTerm.const 1, update := SymTerm.app3 (Fn3.selp) (t75) (t80) (SymTerm.app3 (Fn3.selp) (t78) (t80) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t80) (SymTerm.const 1))) },
    { site := 343, regClass := 3, regIdx := 1007, depth := 0, init := t4, update := SymTerm.app3 (Fn3.selp) (t127) (t125) (SymTerm.const 0) },
    { site := 343, regClass := 3, regIdx := 1013, depth := 0, init := t130, update := SymTerm.app3 (Fn3.selp) (t127) (t126) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t128) (t3)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t128) (t3)) (t77))) (t126) (t131)) },
    { site := 183, regClass := 3, regIdx := 1034, depth := 0, init := SymTerm.app3 (Fn3.selp) (t133) (t1) (t134), update := SymTerm.app3 (Fn3.selp) (t137) (t129) (t138) },
    { site := 183, regClass := 3, regIdx := 1035, depth := 0, init := SymTerm.app3 (Fn3.selp) (t133) (t132) (SymTerm.const 0), update := SymTerm.app3 (Fn3.selp) (t137) (t135) (SymTerm.const 0) },
    { site := 183, regClass := 3, regIdx := 1036, depth := 0, init := SymTerm.app3 (Fn3.selp) (t133) (t130) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t134) (t3)) (t139) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t134) (t3)) (t77)) (t130) (t139))), update := SymTerm.app3 (Fn3.selp) (t137) (t136) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t138) (t3)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t138) (t3)) (t77))) (t136) (t140)) },
    { site := 343, regClass := 3, regIdx := 1014, depth := 0, init := SymTerm.unknown, update := SymTerm.app3 (Fn3.selp) (t12) (SymTerm.app2 (Fn2.carried 343 3 1014) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t34)) (SymTerm.const 3))) }
  ]
    hasIntReduce := true }

end DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».DLF
