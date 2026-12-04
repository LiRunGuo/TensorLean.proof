import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm.sm90.sm90_bf16_gemm
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace DeepGEMM.sm90_bf16_gemm_impl.«527e958456».DLF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.const 127)) (SymTerm.const 7)) (SymTerm.const 5)
private def t1 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (t0))
private def t2 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 132) (SymTerm.var (Var.sreg (SReg.ctaidX))))
private def t3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t0)) (t2)) (SymTerm.const 131)) (SymTerm.const 132))
private def t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t3) (SymTerm.const 1)
private def t5 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t2) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 132) (t3))) (SymTerm.const 4294967295)
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)
private def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t6) (SymTerm.const 6)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const 4)
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t7) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t8) (SymTerm.const 6))) (SymTerm.const 6)
private def t10 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t9) (SymTerm.const 3)
private def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 229376)
private def t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.const 229376)
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t7) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t8) (SymTerm.const 12))) (SymTerm.const 12)) (SymTerm.const 6)) (SymTerm.const 1)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t6) (SymTerm.const 12)) (SymTerm.const 6)) (SymTerm.const 1)) (t13)
private def t15 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t16 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3)
private def t17 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t16) (SymTerm.const 0))
private def t18 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 32) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 3))
private def t19 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t16)
private def t20 : SymTerm := SymTerm.app3 (Fn3.selp) (t19) (SymTerm.const 11) (SymTerm.const 0)
private def t21 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t16)
private def t22 : SymTerm := SymTerm.app3 (Fn3.selp) (t21) (SymTerm.const 11) (SymTerm.const 0)
private def t23 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t18) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t20) (t22))
private def t24 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (t15) (t23) (SymTerm.const 0)) (SymTerm.const 1)
private def t25 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t24) (SymTerm.const 2)) (SymTerm.const 0)
private def t26 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 2) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.iter 1)) (SymTerm.const 3))
private def t27 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.iter 1)) (SymTerm.const 3)
private def t28 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t27)
private def t29 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t26) (t28)
private def t30 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t29) (SymTerm.const 1)
private def t31 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t16) (SymTerm.const 1))
private def t32 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t27)
private def t33 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t26) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t32) (t28))
private def t34 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (SymTerm.var (Var.iter 1))
private def t35 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 1)) (SymTerm.const 1)
private def t36 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 2) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t35) (SymTerm.const 3))
private def t37 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t35) (SymTerm.const 3)
private def t38 : SymTerm := SymTerm.app3 (Fn3.selp) (t34) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t36) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t37))) (SymTerm.const 0)
private def t39 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t16) (SymTerm.const 2))
private def t40 : SymTerm := SymTerm.app3 (Fn3.selp) (t34) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t36) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t37))) (SymTerm.const 0)
private def t41 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t26) (t32)
private def t42 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t24) (SymTerm.app3 (Fn3.selp) (t25) (t29) (t30))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t24) (SymTerm.app3 (Fn3.selp) (t25) (t33) (t38))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t24) (SymTerm.app3 (Fn3.selp) (t25) (t40) (t41))) (SymTerm.const 0)))
private def t43 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.const 229408)
private def t44 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t18) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (t19) (SymTerm.const 10) (SymTerm.const 0)) (t22))
private def t45 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (t15) (t44) (SymTerm.const 0)) (SymTerm.const 1)
private def t46 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t45) (SymTerm.const 2)) (SymTerm.const 0)
private def t47 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.app3 (Fn3.selp) (t46) (t40) (t41))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.app3 (Fn3.selp) (t46) (t29) (t30))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.app3 (Fn3.selp) (t46) (t33) (t38))) (SymTerm.const 0)))
private def t48 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.const 229392)
private def t49 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t18) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t20) (SymTerm.app3 (Fn3.selp) (t21) (SymTerm.const 10) (SymTerm.const 0)))
private def t50 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (t15) (t49) (SymTerm.const 0)) (SymTerm.const 1)
private def t51 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t50) (SymTerm.const 2)) (SymTerm.const 0)
private def t52 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t50) (SymTerm.app3 (Fn3.selp) (t51) (t38) (t33))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t50) (SymTerm.app3 (Fn3.selp) (t51) (t41) (t40))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t50) (SymTerm.app3 (Fn3.selp) (t51) (t30) (t29))) (SymTerm.const 0)))
private def t53 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 64) (SymTerm.var (Var.iter 0))
private def t54 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 1)) (SymTerm.var (Var.iter 1))) (SymTerm.var (Var.iter 1))) (SymTerm.var (Var.iter 1))
private def t55 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.app3 (Fn3.selp) (t15) (t54) (SymTerm.const 0))
private def t56 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.app3 (Fn3.selp) (t15) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t54) (SymTerm.const 1)) (SymTerm.const 0))
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t56) (SymTerm.const 1)
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 48)
private def t59 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t58) (SymTerm.const 229424)
private def t60 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t23) (SymTerm.app3 (Fn3.selp) (t17) (t33) (SymTerm.app3 (Fn3.selp) (t31) (t41) (SymTerm.app3 (Fn3.selp) (t39) (t29) (SymTerm.const 0))))
private def t61 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t58) (SymTerm.const 229456)
private def t62 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t44) (SymTerm.app3 (Fn3.selp) (t17) (t29) (SymTerm.app3 (Fn3.selp) (t31) (t33) (SymTerm.app3 (Fn3.selp) (t39) (t41) (SymTerm.const 0))))
private def t63 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t58) (SymTerm.const 229440)
private def t64 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t49) (SymTerm.app3 (Fn3.selp) (t17) (t41) (SymTerm.app3 (Fn3.selp) (t31) (t29) (SymTerm.app3 (Fn3.selp) (t39) (t33) (SymTerm.const 0))))
private def t65 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 5)) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 1))
private def t66 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t65) (SymTerm.const 3)
private def t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t66) (SymTerm.const 229376)
private def t68 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t67) (SymTerm.const 229384)
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t14) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t65) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.const 0))
private def t70 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t67) (SymTerm.const 229416)
private def t71 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t67) (SymTerm.const 229400)
private def t72 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.app3 (Fn3.selp) (t15) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t54) (SymTerm.const 2)) (SymTerm.const 0))
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t72) (SymTerm.const 1)
private def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t67) (SymTerm.const 48)
private def t75 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t74) (SymTerm.const 229432)
private def t76 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t74) (SymTerm.const 229464)
private def t77 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t74) (SymTerm.const 229448)
private def t78 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t65) (SymTerm.const 5)) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t65) (SymTerm.const 1))
private def t79 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t78) (SymTerm.const 3)
private def t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t79) (SymTerm.const 229376)
private def t81 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t80) (SymTerm.const 229376)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t69) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t78) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.const 0))
private def t83 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t41) (SymTerm.const 1)
private def t84 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t24) (SymTerm.app3 (Fn3.selp) (t25) (t41) (t83))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t24) (SymTerm.app3 (Fn3.selp) (t25) (t30) (t29))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t24) (SymTerm.app3 (Fn3.selp) (t25) (t38) (t33))) (SymTerm.const 0)))
private def t85 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t80) (SymTerm.const 229408)
private def t86 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.app3 (Fn3.selp) (t46) (t38) (t33))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.app3 (Fn3.selp) (t46) (t41) (t83))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.app3 (Fn3.selp) (t46) (t30) (t29))) (SymTerm.const 0)))
private def t87 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t80) (SymTerm.const 229392)
private def t88 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t50) (SymTerm.app3 (Fn3.selp) (t51) (t29) (t30))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t50) (SymTerm.app3 (Fn3.selp) (t51) (t33) (t38))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t50) (SymTerm.app3 (Fn3.selp) (t51) (t83) (t41))) (SymTerm.const 0)))
private def t89 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.app3 (Fn3.selp) (t15) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t54) (SymTerm.const 3)) (SymTerm.const 0))
private def t90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t89) (SymTerm.const 1)
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t80) (SymTerm.const 48)
private def t92 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t91) (SymTerm.const 229424)
private def t93 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t91) (SymTerm.const 229456)
private def t94 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t91) (SymTerm.const 229440)
private def t95 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t78) (SymTerm.const 5)) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t78) (SymTerm.const 1))
private def t96 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t95) (SymTerm.const 3)
private def t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t96) (SymTerm.const 229376)
private def t98 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t97) (SymTerm.const 229384)
private def t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t82) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t95) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.const 0))
private def t100 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t97) (SymTerm.const 229416)
private def t101 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t97) (SymTerm.const 229400)
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t53) (SymTerm.app3 (Fn3.selp) (t15) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t54) (SymTerm.const 4)) (SymTerm.const 0))) (SymTerm.const 1)
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t97) (SymTerm.const 48)
private def t104 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t103) (SymTerm.const 229432)
private def t105 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t103) (SymTerm.const 229464)
private def t106 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t103) (SymTerm.const 229448)
private def t107 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 2) (SymTerm.var (Var.iter 0))
private def t108 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t107) (SymTerm.app3 (Fn3.selp) (t15) (SymTerm.const 1) (SymTerm.const 0))
private def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 229376) (t10)
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t109) (SymTerm.const 48)
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t14) (SymTerm.const 1)
private def t112 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def t113 : SymTerm := SymTerm.app3 (Fn3.selp) (t112) (SymTerm.const 10) (SymTerm.const 0)
private def t114 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (SymTerm.var (Var.iter 0))
private def t115 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def t116 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 32) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t115) (SymTerm.const 3))
private def t117 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t115) (SymTerm.const 3)
private def t118 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t117)
private def t119 : SymTerm := SymTerm.app3 (Fn3.selp) (t118) (SymTerm.const 11) (SymTerm.const 0)
private def t120 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t117)
private def t121 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t113) (SymTerm.app3 (Fn3.selp) (t114) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t119) (SymTerm.app3 (Fn3.selp) (t120) (SymTerm.const 10) (SymTerm.const 0)))) (SymTerm.const 0))) (SymTerm.const 1)
private def t122 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t121) (SymTerm.const 2)) (SymTerm.const 0)
private def t123 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t121) (SymTerm.app3 (Fn3.selp) (t122) (t30) (t29))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t121) (SymTerm.app3 (Fn3.selp) (t122) (t38) (t33))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t121) (SymTerm.app3 (Fn3.selp) (t122) (t41) (t40))) (SymTerm.const 0)))
private def t124 : SymTerm := SymTerm.app3 (Fn3.selp) (t120) (SymTerm.const 11) (SymTerm.const 0)
private def t125 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (t112) (SymTerm.const 9) (SymTerm.const 0)) (SymTerm.app3 (Fn3.selp) (t114) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t119) (t124))) (SymTerm.const 0))) (SymTerm.const 1)
private def t126 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t125) (SymTerm.const 2)) (SymTerm.const 0)
private def t127 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t125) (SymTerm.app3 (Fn3.selp) (t126) (t41) (t40))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t125) (SymTerm.app3 (Fn3.selp) (t126) (t30) (t29))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t125) (SymTerm.app3 (Fn3.selp) (t126) (t38) (t33))) (SymTerm.const 0)))
private def t128 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t113) (SymTerm.app3 (Fn3.selp) (t114) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t116) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (t118) (SymTerm.const 10) (SymTerm.const 0)) (t124))) (SymTerm.const 0))) (SymTerm.const 1)
private def t129 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t128) (SymTerm.const 2)) (SymTerm.const 0)
private def t130 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t128) (SymTerm.app3 (Fn3.selp) (t129) (t33) (t38))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t128) (SymTerm.app3 (Fn3.selp) (t129) (t40) (t41))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t128) (SymTerm.app3 (Fn3.selp) (t129) (t29) (t30))) (SymTerm.const 0)))
private def t131 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t109) (SymTerm.const 229376)
private def t132 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 67108864) (SymTerm.var (Var.iter 1))
private def t133 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 288230376151711744) (SymTerm.var (Var.iter 0))
private def t134 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t109) (SymTerm.const 229408)
private def t135 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t109) (SymTerm.const 229392)
private def t136 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 229376) (t66)
private def t137 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t136) (SymTerm.const 48)
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t69) (SymTerm.const 1)
private def t139 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t136) (SymTerm.const 229384)
private def t140 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t136) (SymTerm.const 229416)
private def t141 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t136) (SymTerm.const 229400)
private def t142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 229376) (t79)
private def t143 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t142) (SymTerm.const 48)
private def t144 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t82) (SymTerm.const 1)
private def t145 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t121) (SymTerm.app3 (Fn3.selp) (t122) (t83) (t41))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t121) (SymTerm.app3 (Fn3.selp) (t122) (t29) (t30))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t121) (SymTerm.app3 (Fn3.selp) (t122) (t33) (t38))) (SymTerm.const 0)))
private def t146 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t125) (SymTerm.app3 (Fn3.selp) (t126) (t33) (t38))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t125) (SymTerm.app3 (Fn3.selp) (t126) (t83) (t41))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t125) (SymTerm.app3 (Fn3.selp) (t126) (t29) (t30))) (SymTerm.const 0)))
private def t147 : SymTerm := SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t128) (SymTerm.app3 (Fn3.selp) (t129) (t30) (t29))) (SymTerm.app3 (Fn3.selp) (t31) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t128) (SymTerm.app3 (Fn3.selp) (t129) (t38) (t33))) (SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t128) (SymTerm.app3 (Fn3.selp) (t129) (t41) (t83))) (SymTerm.const 0)))
private def t148 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t142) (SymTerm.const 229376)
private def t149 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t142) (SymTerm.const 229408)
private def t150 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t142) (SymTerm.const 229392)
private def t151 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 229376) (t96)
private def t152 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t151) (SymTerm.const 48)
private def t153 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t99) (SymTerm.const 1)
private def t154 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t151) (SymTerm.const 229384)
private def t155 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t151) (SymTerm.const 229416)
private def t156 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t151) (SymTerm.const 229400)
private def t157 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 32) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t4) (SymTerm.const 3))
private def t158 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t4) (SymTerm.const 3)
private def t159 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t158)
private def t160 : SymTerm := SymTerm.app3 (Fn3.selp) (t159) (SymTerm.const 11) (SymTerm.const 0)
private def t161 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t158)
private def t162 : SymTerm := SymTerm.app3 (Fn3.selp) (t161) (SymTerm.const 11) (SymTerm.const 0)
private def t163 : SymTerm := SymTerm.app3 (Fn3.selp) (t1) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t157) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t160) (t162))) (SymTerm.const 0)
private def t164 : SymTerm := SymTerm.app3 (Fn3.selp) (t1) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t157) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (t159) (SymTerm.const 10) (SymTerm.const 0)) (t162))) (SymTerm.const 0)
private def t165 : SymTerm := SymTerm.app3 (Fn3.selp) (t1) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t157) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t160) (SymTerm.app3 (Fn3.selp) (t161) (SymTerm.const 10) (SymTerm.const 0)))) (SymTerm.const 0)

def summary : DlfSummary :=
  { ntid := 384
    params := [(8, Width.w32), (0, Width.w64)]
    groups := [
    { threads := [0, 32, 64, 96]
      items := [
        .op 10 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 26 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 65 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 227 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 237 4 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 243 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .loop 0 315 6 (t1) (t4) (t5) [
          .loop 1 389 0 (SymTerm.const 1) (SymTerm.const 16) (SymTerm.const 1) [
            .op 393 0 (t12) (SyncOpSym.mbarWaitParity 229376 (t14)) (t42),
            .op 393 0 (t43) (SyncOpSym.mbarWaitParity 229408 (t14)) (t47),
            .op 393 0 (t48) (SyncOpSym.mbarWaitParity 229392 (t14)) (t52),
            .op 405 1 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 405 2 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 411 3 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 411 4 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 417 5 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 417 6 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 423 7 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 423 8 (SymTerm.const 1) (SyncOpSym.wgIssue 0) (t55),
            .op 424 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 424 10 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 425 11 (SymTerm.const 1) (SyncOpSym.wgWait 0 0) (t57),
            .op 425 12 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 429 13 (t59) (SyncOpSym.mbarArrive 229424 (SymTerm.const 1) (SymTerm.const 0)) (t60),
            .op 429 13 (t61) (SyncOpSym.mbarArrive 229456 (SymTerm.const 1) (SymTerm.const 0)) (t62),
            .op 429 13 (t63) (SyncOpSym.mbarArrive 229440 (SymTerm.const 1) (SymTerm.const 0)) (t64),
            .op 440 14 (t68) (SyncOpSym.mbarWaitParity 229384 (t69)) (t42),
            .op 440 14 (t70) (SyncOpSym.mbarWaitParity 229416 (t69)) (t47),
            .op 440 14 (t71) (SyncOpSym.mbarWaitParity 229400 (t69)) (t52),
            .op 449 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 449 16 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 455 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 455 18 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 461 19 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 461 20 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 467 21 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 467 22 (SymTerm.const 1) (SyncOpSym.wgIssue 0) (t56),
            .op 468 23 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 468 24 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 469 25 (SymTerm.const 1) (SyncOpSym.wgWait 0 0) (t73),
            .op 469 26 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 472 27 (t75) (SyncOpSym.mbarArrive 229432 (SymTerm.const 1) (SymTerm.const 0)) (t60),
            .op 472 27 (t76) (SyncOpSym.mbarArrive 229464 (SymTerm.const 1) (SymTerm.const 0)) (t62),
            .op 472 27 (t77) (SyncOpSym.mbarArrive 229448 (SymTerm.const 1) (SymTerm.const 0)) (t64),
            .op 485 28 (t81) (SyncOpSym.mbarWaitParity 229376 (t82)) (t84),
            .op 485 28 (t85) (SyncOpSym.mbarWaitParity 229408 (t82)) (t86),
            .op 485 28 (t87) (SyncOpSym.mbarWaitParity 229392 (t82)) (t88),
            .op 495 29 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 495 30 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 501 31 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 501 32 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 507 33 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 507 34 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 513 35 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 513 36 (SymTerm.const 1) (SyncOpSym.wgIssue 0) (t72),
            .op 514 37 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 514 38 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 515 39 (SymTerm.const 1) (SyncOpSym.wgWait 0 0) (t90),
            .op 515 40 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 518 41 (t92) (SyncOpSym.mbarArrive 229424 (SymTerm.const 1) (SymTerm.const 0)) (t60),
            .op 518 41 (t93) (SyncOpSym.mbarArrive 229456 (SymTerm.const 1) (SymTerm.const 0)) (t62),
            .op 518 41 (t94) (SyncOpSym.mbarArrive 229440 (SymTerm.const 1) (SymTerm.const 0)) (t64),
            .op 529 42 (t98) (SyncOpSym.mbarWaitParity 229384 (t99)) (t84),
            .op 529 42 (t100) (SyncOpSym.mbarWaitParity 229416 (t99)) (t86),
            .op 529 42 (t101) (SyncOpSym.mbarWaitParity 229400 (t99)) (t88),
            .op 538 43 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 538 44 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 544 45 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 544 46 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 550 47 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 550 48 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 556 49 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 556 50 (SymTerm.const 1) (SyncOpSym.wgIssue 0) (t89),
            .op 557 51 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 557 52 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 558 53 (SymTerm.const 1) (SyncOpSym.wgWait 0 0) (t102),
            .op 558 54 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 561 55 (t104) (SyncOpSym.mbarArrive 229432 (SymTerm.const 1) (SymTerm.const 0)) (t60),
            .op 561 55 (t105) (SyncOpSym.mbarArrive 229464 (SymTerm.const 1) (SymTerm.const 0)) (t62),
            .op 561 55 (t106) (SyncOpSym.mbarArrive 229448 (SymTerm.const 1) (SymTerm.const 0)) (t64)
          ],
          .op 587 1 (SymTerm.const 1) (SyncOpSym.barSyncAt 8 256) (t107),
          .op 637 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 8 256) (t108),
          .op 644 3 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0)
        ]
      ] },
    { threads := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
      items := [
        .op 10 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 26 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 65 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 227 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 237 4 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 243 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .loop 0 315 6 (t1) (t4) (t5) [
          .loop 1 389 0 (SymTerm.const 1) (SymTerm.const 16) (SymTerm.const 1) [
            .op 393 0 (t12) (SyncOpSym.mbarWaitParity 229376 (t14)) (t42),
            .op 393 0 (t43) (SyncOpSym.mbarWaitParity 229408 (t14)) (t47),
            .op 393 0 (t48) (SyncOpSym.mbarWaitParity 229392 (t14)) (t52),
            .op 405 1 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 405 2 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 411 3 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 411 4 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 417 5 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 417 6 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 423 7 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 423 8 (SymTerm.const 1) (SyncOpSym.wgIssue 0) (t55),
            .op 424 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 424 10 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 425 11 (SymTerm.const 1) (SyncOpSym.wgWait 0 0) (t57),
            .op 425 12 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 440 13 (t68) (SyncOpSym.mbarWaitParity 229384 (t69)) (t42),
            .op 440 13 (t70) (SyncOpSym.mbarWaitParity 229416 (t69)) (t47),
            .op 440 13 (t71) (SyncOpSym.mbarWaitParity 229400 (t69)) (t52),
            .op 449 14 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 449 15 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 455 16 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 455 17 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 461 18 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 461 19 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 467 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 467 21 (SymTerm.const 1) (SyncOpSym.wgIssue 0) (t56),
            .op 468 22 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 468 23 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 469 24 (SymTerm.const 1) (SyncOpSym.wgWait 0 0) (t73),
            .op 469 25 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 485 26 (t81) (SyncOpSym.mbarWaitParity 229376 (t82)) (t84),
            .op 485 26 (t85) (SyncOpSym.mbarWaitParity 229408 (t82)) (t86),
            .op 485 26 (t87) (SyncOpSym.mbarWaitParity 229392 (t82)) (t88),
            .op 495 27 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 495 28 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 501 29 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 501 30 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 507 31 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 507 32 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 513 33 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 513 34 (SymTerm.const 1) (SyncOpSym.wgIssue 0) (t72),
            .op 514 35 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 514 36 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 515 37 (SymTerm.const 1) (SyncOpSym.wgWait 0 0) (t90),
            .op 515 38 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 529 39 (t98) (SyncOpSym.mbarWaitParity 229384 (t99)) (t84),
            .op 529 39 (t100) (SyncOpSym.mbarWaitParity 229416 (t99)) (t86),
            .op 529 39 (t101) (SyncOpSym.mbarWaitParity 229400 (t99)) (t88),
            .op 538 40 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 538 41 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 544 42 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 544 43 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 550 44 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 550 45 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 556 46 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 556 47 (SymTerm.const 1) (SyncOpSym.wgIssue 0) (t89),
            .op 557 48 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 557 49 (SymTerm.const 1) (SyncOpSym.wgCommit 0) (SymTerm.const 0),
            .op 558 50 (SymTerm.const 1) (SyncOpSym.wgWait 0 0) (t102),
            .op 558 51 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0)
          ],
          .op 587 1 (SymTerm.const 1) (SyncOpSym.barSyncAt 8 256) (t107),
          .op 637 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 8 256) (t108),
          .op 644 3 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0)
        ]
      ] },
    { threads := [128, 160, 192, 224]
      items := [
        .op 10 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 26 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 65 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 227 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 237 4 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 243 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .loop 0 315 6 (t1) (t4) (t5) [
          .loop 1 389 0 (SymTerm.const 1) (SymTerm.const 16) (SymTerm.const 1) [
            .op 393 0 (t12) (SyncOpSym.mbarWaitParity 229376 (t14)) (t42),
            .op 393 0 (t43) (SyncOpSym.mbarWaitParity 229408 (t14)) (t47),
            .op 393 0 (t48) (SyncOpSym.mbarWaitParity 229392 (t14)) (t52),
            .op 405 1 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 405 2 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 411 3 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 411 4 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 417 5 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 417 6 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 423 7 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 423 8 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t55),
            .op 424 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 424 10 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 425 11 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t57),
            .op 425 12 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 429 13 (t59) (SyncOpSym.mbarArrive 229424 (SymTerm.const 1) (SymTerm.const 0)) (t60),
            .op 429 13 (t61) (SyncOpSym.mbarArrive 229456 (SymTerm.const 1) (SymTerm.const 0)) (t62),
            .op 429 13 (t63) (SyncOpSym.mbarArrive 229440 (SymTerm.const 1) (SymTerm.const 0)) (t64),
            .op 440 14 (t68) (SyncOpSym.mbarWaitParity 229384 (t69)) (t42),
            .op 440 14 (t70) (SyncOpSym.mbarWaitParity 229416 (t69)) (t47),
            .op 440 14 (t71) (SyncOpSym.mbarWaitParity 229400 (t69)) (t52),
            .op 449 15 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 449 16 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 455 17 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 455 18 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 461 19 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 461 20 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 467 21 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 467 22 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t56),
            .op 468 23 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 468 24 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 469 25 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t73),
            .op 469 26 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 472 27 (t75) (SyncOpSym.mbarArrive 229432 (SymTerm.const 1) (SymTerm.const 0)) (t60),
            .op 472 27 (t76) (SyncOpSym.mbarArrive 229464 (SymTerm.const 1) (SymTerm.const 0)) (t62),
            .op 472 27 (t77) (SyncOpSym.mbarArrive 229448 (SymTerm.const 1) (SymTerm.const 0)) (t64),
            .op 485 28 (t81) (SyncOpSym.mbarWaitParity 229376 (t82)) (t84),
            .op 485 28 (t85) (SyncOpSym.mbarWaitParity 229408 (t82)) (t86),
            .op 485 28 (t87) (SyncOpSym.mbarWaitParity 229392 (t82)) (t88),
            .op 495 29 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 495 30 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 501 31 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 501 32 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 507 33 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 507 34 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 513 35 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 513 36 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t72),
            .op 514 37 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 514 38 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 515 39 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t90),
            .op 515 40 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 518 41 (t92) (SyncOpSym.mbarArrive 229424 (SymTerm.const 1) (SymTerm.const 0)) (t60),
            .op 518 41 (t93) (SyncOpSym.mbarArrive 229456 (SymTerm.const 1) (SymTerm.const 0)) (t62),
            .op 518 41 (t94) (SyncOpSym.mbarArrive 229440 (SymTerm.const 1) (SymTerm.const 0)) (t64),
            .op 529 42 (t98) (SyncOpSym.mbarWaitParity 229384 (t99)) (t84),
            .op 529 42 (t100) (SyncOpSym.mbarWaitParity 229416 (t99)) (t86),
            .op 529 42 (t101) (SyncOpSym.mbarWaitParity 229400 (t99)) (t88),
            .op 538 43 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 538 44 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 544 45 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 544 46 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 550 47 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 550 48 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 556 49 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 556 50 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t89),
            .op 557 51 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 557 52 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 558 53 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t102),
            .op 558 54 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 561 55 (t104) (SyncOpSym.mbarArrive 229432 (SymTerm.const 1) (SymTerm.const 0)) (t60),
            .op 561 55 (t105) (SyncOpSym.mbarArrive 229464 (SymTerm.const 1) (SymTerm.const 0)) (t62),
            .op 561 55 (t106) (SyncOpSym.mbarArrive 229448 (SymTerm.const 1) (SymTerm.const 0)) (t64)
          ],
          .op 587 1 (SymTerm.const 1) (SyncOpSym.barSyncAt 8 256) (t107),
          .op 637 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 8 256) (t108),
          .op 644 3 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0)
        ]
      ] },
    { threads := [129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
      items := [
        .op 10 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 26 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 65 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 227 3 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 237 4 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 243 5 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .loop 0 315 6 (t1) (t4) (t5) [
          .loop 1 389 0 (SymTerm.const 1) (SymTerm.const 16) (SymTerm.const 1) [
            .op 393 0 (t12) (SyncOpSym.mbarWaitParity 229376 (t14)) (t42),
            .op 393 0 (t43) (SyncOpSym.mbarWaitParity 229408 (t14)) (t47),
            .op 393 0 (t48) (SyncOpSym.mbarWaitParity 229392 (t14)) (t52),
            .op 405 1 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 405 2 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 411 3 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 411 4 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 417 5 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 417 6 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 423 7 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 423 8 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t55),
            .op 424 9 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 424 10 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 425 11 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t57),
            .op 425 12 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 440 13 (t68) (SyncOpSym.mbarWaitParity 229384 (t69)) (t42),
            .op 440 13 (t70) (SyncOpSym.mbarWaitParity 229416 (t69)) (t47),
            .op 440 13 (t71) (SyncOpSym.mbarWaitParity 229400 (t69)) (t52),
            .op 449 14 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 449 15 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 455 16 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 455 17 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 461 18 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 461 19 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 467 20 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 467 21 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t56),
            .op 468 22 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 468 23 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 469 24 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t73),
            .op 469 25 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 485 26 (t81) (SyncOpSym.mbarWaitParity 229376 (t82)) (t84),
            .op 485 26 (t85) (SyncOpSym.mbarWaitParity 229408 (t82)) (t86),
            .op 485 26 (t87) (SyncOpSym.mbarWaitParity 229392 (t82)) (t88),
            .op 495 27 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 495 28 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 501 29 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 501 30 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 507 31 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 507 32 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 513 33 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 513 34 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t72),
            .op 514 35 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 514 36 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 515 37 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t90),
            .op 515 38 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 529 39 (t98) (SyncOpSym.mbarWaitParity 229384 (t99)) (t84),
            .op 529 39 (t100) (SyncOpSym.mbarWaitParity 229416 (t99)) (t86),
            .op 529 39 (t101) (SyncOpSym.mbarWaitParity 229400 (t99)) (t88),
            .op 538 40 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 538 41 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 544 42 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 544 43 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 550 44 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 550 45 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 556 46 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 556 47 (SymTerm.const 1) (SyncOpSym.wgIssue 1) (t89),
            .op 557 48 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0),
            .op 557 49 (SymTerm.const 1) (SyncOpSym.wgCommit 1) (SymTerm.const 0),
            .op 558 50 (SymTerm.const 1) (SyncOpSym.wgWait 1 0) (t102),
            .op 558 51 (SymTerm.const 1) (SyncOpSym.warpCollective 11 4294967295) (SymTerm.const 0)
          ],
          .op 587 1 (SymTerm.const 1) (SyncOpSym.barSyncAt 8 256) (t107),
          .op 637 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 8 256) (t108),
          .op 644 3 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0)
        ]
      ] },
    { threads := [256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287]
      items := [
        .op 10 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 15 1 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 26 2 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 65 3 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0)
      ] },
    { threads := [288]
      items := [
        .op 10 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 26 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 32 2 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 65 15 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0)
      ] },
    { threads := [289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319]
      items := [
        .op 10 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 26 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 32 2 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .op 65 3 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0)
      ] },
    { threads := [320]
      items := [
        .op 10 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 26 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 65 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 79 3 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0),
        .loop 0 95 4 (t1) (t4) (t5) [
          .loop 1 110 0 (SymTerm.const 1) (SymTerm.const 16) (SymTerm.const 1) [
            .op 117 0 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t110) (SymTerm.const 229424)) (SyncOpSym.mbarWaitParity 229424 (t111)) (t123),
            .op 117 0 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t110) (SymTerm.const 229456)) (SyncOpSym.mbarWaitParity 229456 (t111)) (t127),
            .op 117 0 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t110) (SymTerm.const 229440)) (SyncOpSym.mbarWaitParity 229440 (t111)) (t130),
            .op 129 1 (t131) (SyncOpSym.tmaLoadAt 229376 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 4227072) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t60),
            .op 129 1 (t134) (SyncOpSym.tmaLoadAt 229408 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 4228096) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t62),
            .op 129 1 (t135) (SyncOpSym.tmaLoadAt 229392 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 4229120) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t64),
            .op 131 2 (t131) (SyncOpSym.tmaLoadAt 229376 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 4292608) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t60),
            .op 131 2 (t134) (SyncOpSym.tmaLoadAt 229408 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 4293632) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t62),
            .op 131 2 (t135) (SyncOpSym.tmaLoadAt 229392 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 4294656) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t64),
            .op 132 3 (t131) (SyncOpSym.mbarArrive 229376 (SymTerm.const 1) (SymTerm.const 32768)) (t60),
            .op 132 3 (t134) (SyncOpSym.mbarArrive 229408 (SymTerm.const 1) (SymTerm.const 32768)) (t62),
            .op 132 3 (t135) (SyncOpSym.mbarArrive 229392 (SymTerm.const 1) (SymTerm.const 32768)) (t64),
            .op 143 4 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t137) (SymTerm.const 229432)) (SyncOpSym.mbarWaitParity 229432 (t138)) (t123),
            .op 143 4 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t137) (SymTerm.const 229464)) (SyncOpSym.mbarWaitParity 229464 (t138)) (t127),
            .op 143 4 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t137) (SymTerm.const 229448)) (SyncOpSym.mbarWaitParity 229448 (t138)) (t130),
            .op 154 5 (t139) (SyncOpSym.tmaLoadAt 229384 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5052416) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t60),
            .op 154 5 (t140) (SyncOpSym.tmaLoadAt 229416 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5053440) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t62),
            .op 154 5 (t141) (SyncOpSym.tmaLoadAt 229400 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5054464) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t64),
            .op 156 6 (t139) (SyncOpSym.tmaLoadAt 229384 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5117952) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t60),
            .op 156 6 (t140) (SyncOpSym.tmaLoadAt 229416 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5118976) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t62),
            .op 156 6 (t141) (SyncOpSym.tmaLoadAt 229400 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5120000) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t64),
            .op 157 7 (t139) (SyncOpSym.mbarArrive 229384 (SymTerm.const 1) (SymTerm.const 32768)) (t60),
            .op 157 7 (t140) (SyncOpSym.mbarArrive 229416 (SymTerm.const 1) (SymTerm.const 32768)) (t62),
            .op 157 7 (t141) (SyncOpSym.mbarArrive 229400 (SymTerm.const 1) (SymTerm.const 32768)) (t64),
            .op 168 8 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t143) (SymTerm.const 229424)) (SyncOpSym.mbarWaitParity 229424 (t144)) (t145),
            .op 168 8 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t143) (SymTerm.const 229456)) (SyncOpSym.mbarWaitParity 229456 (t144)) (t146),
            .op 168 8 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t143) (SymTerm.const 229440)) (SyncOpSym.mbarWaitParity 229440 (t144)) (t147),
            .op 178 9 (t148) (SyncOpSym.tmaLoadAt 229376 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5832704) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t60),
            .op 178 9 (t149) (SyncOpSym.tmaLoadAt 229408 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5833728) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t62),
            .op 178 9 (t150) (SyncOpSym.tmaLoadAt 229392 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5834752) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t64),
            .op 180 10 (t148) (SyncOpSym.tmaLoadAt 229376 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5898240) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t60),
            .op 180 10 (t149) (SyncOpSym.tmaLoadAt 229408 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5899264) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t62),
            .op 180 10 (t150) (SyncOpSym.tmaLoadAt 229392 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 5900288) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t64),
            .op 181 11 (t148) (SyncOpSym.mbarArrive 229376 (SymTerm.const 1) (SymTerm.const 32768)) (t60),
            .op 181 11 (t149) (SyncOpSym.mbarArrive 229408 (SymTerm.const 1) (SymTerm.const 32768)) (t62),
            .op 181 11 (t150) (SyncOpSym.mbarArrive 229392 (SymTerm.const 1) (SymTerm.const 32768)) (t64),
            .op 192 12 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t152) (SymTerm.const 229432)) (SyncOpSym.mbarWaitParity 229432 (t153)) (t145),
            .op 192 12 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t152) (SymTerm.const 229464)) (SyncOpSym.mbarWaitParity 229464 (t153)) (t146),
            .op 192 12 (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t152) (SymTerm.const 229448)) (SyncOpSym.mbarWaitParity 229448 (t153)) (t147),
            .op 203 13 (t154) (SyncOpSym.tmaLoadAt 229384 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 6658048) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t60),
            .op 203 13 (t155) (SyncOpSym.tmaLoadAt 229416 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 6659072) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t62),
            .op 203 13 (t156) (SyncOpSym.tmaLoadAt 229400 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 6660096) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 64))) (t64),
            .op 205 14 (t154) (SyncOpSym.tmaLoadAt 229384 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 6723584) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t60),
            .op 205 14 (t155) (SyncOpSym.tmaLoadAt 229416 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 6724608) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t62),
            .op 205 14 (t156) (SyncOpSym.tmaLoadAt 229400 (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 6725632) (SymTerm.var (Var.tid))) (t132)) (t133)) (SymTerm.var (Var.tmapBytes 192))) (t64),
            .op 206 15 (t154) (SyncOpSym.mbarArrive 229384 (SymTerm.const 1) (SymTerm.const 32768)) (t60),
            .op 206 15 (t155) (SyncOpSym.mbarArrive 229416 (SymTerm.const 1) (SymTerm.const 32768)) (t62),
            .op 206 15 (t156) (SyncOpSym.mbarArrive 229400 (SymTerm.const 1) (SymTerm.const 32768)) (t64)
          ]
        ]
      ] },
    { threads := [321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351]
      items := [
        .op 10 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 26 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 65 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0),
        .op 79 3 (SymTerm.const 1) (SyncOpSym.warpCollective 9 4294967295) (SymTerm.const 0)
      ] },
    { threads := [352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]
      items := [
        .op 10 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 26 1 (SymTerm.const 1) (SyncOpSym.warpCollective 10 4294967295) (SymTerm.const 0),
        .op 65 2 (SymTerm.const 1) (SyncOpSym.barSyncAt 0 384) (SymTerm.const 0)
      ] }
  ]
    objects := [
    { objId := 1146880, need := SymTerm.const 32769, phases := t163, symmetric := false },
    { objId := 1147040, need := SymTerm.const 32769, phases := t164, symmetric := false },
    { objId := 1146960, need := SymTerm.const 32769, phases := t165, symmetric := false },
    { objId := 1147120, need := SymTerm.const 8, phases := t163, symmetric := false },
    { objId := 1147280, need := SymTerm.const 8, phases := t164, symmetric := false },
    { objId := 1147200, need := SymTerm.const 8, phases := t165, symmetric := false },
    { objId := 1146920, need := SymTerm.const 32769, phases := t163, symmetric := false },
    { objId := 1147080, need := SymTerm.const 32769, phases := t164, symmetric := false },
    { objId := 1147000, need := SymTerm.const 32769, phases := t165, symmetric := false },
    { objId := 1147160, need := SymTerm.const 8, phases := t163, symmetric := false },
    { objId := 1147320, need := SymTerm.const 8, phases := t164, symmetric := false },
    { objId := 1147240, need := SymTerm.const 8, phases := t165, symmetric := false },
    { objId := 1, need := SymTerm.const 384, phases := SymTerm.const 1, symmetric := false },
    { objId := 41, need := SymTerm.const 256, phases := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t4))) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 2) (t4)) (SymTerm.const 0), symmetric := false }
  ]
    cutLines := []
    cutFacts := []
    hasDynamicObjects := true }

end DeepGEMM.sm90_bf16_gemm_impl.«527e958456».DLF
