import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_fp8_fp4_gemm_1d1d.sm100.sm100_fp8_fp4_gemm_1d1d
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_fa29f25f61.Disproof

def ptx : String :=
  include_str "../../kernel.ptx"

def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 4294967295) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1))) (SymTerm.const 1)
def t1 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 148) (SymTerm.var (Var.sreg (SReg.ctaidX)))
def t2 : SymTerm := SymTerm.app2 (Fn2.carried 109 3 774) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
def t3 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 18446744073709551616) (SymTerm.var (Var.iter 0))
def t4 : SymTerm := SymTerm.app2 (Fn2.tripsOf 111) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 140737488355328)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 2147483648)) (SymTerm.var (Var.sreg (SReg.ctaidX))))) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.const 0) (t3))
def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t4) (SymTerm.const 1)
def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.const 1))
def t7 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t6) (SymTerm.const 4)))) (SymTerm.const 255)) (SymTerm.const 8)
def t8 : SymTerm := SymTerm.app2 (Fn2.carried 111 3 773) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t5) (t3))
def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t7) (t8)
def t10 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t1) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t9) (SymTerm.const 5))
def t11 : SymTerm := SymTerm.app3 (Fn3.selp) (t10) (SymTerm.const 0) (SymTerm.const 1)
def t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w32 }) (t11) (SymTerm.const 0)
def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t10) (t8) (t9)) (SymTerm.const 5))
def t14 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) (t13)
def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t13) (SymTerm.const 5)) (SymTerm.const 134217720)
def t16 : SymTerm := SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t7) (t15)) (SymTerm.const 8))
def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (t14) (SymTerm.const 255)) (t16)
def t18 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w16 }) (t17) (SymTerm.const 128)
def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)
def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t18) (t19)
def t21 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t20) (SymTerm.var (Var.tmapDim 576 0)))
def t22 : SymTerm := SymTerm.app3 (Fn3.selp) (t10) (t6) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t6) (SymTerm.const 1))
def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w32)) (CTy.int false (Width.w16)) (Width.w32) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t17) (t16)))) (SymTerm.const 255)
def t24 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t15) (t23)) (SymTerm.const 8)
def t25 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t22) (SymTerm.var (Var.param 8 (Width.w32))) (t24)
def t26 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.const 1)) (SymTerm.const 0)
def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 15) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const (-2)))
def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const 2)
def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 64)) (SymTerm.const 16)
def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t25) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t26) (t27) (t28)) (SymTerm.const 4))) (t29)
def t31 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t30) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t30) (SymTerm.var (Var.tmapDim 576 1)))
def t32 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t20)
def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 576)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t32) (SymTerm.const 2))
def t34 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t30)
def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 576 1)) (SymTerm.const 2)) (SymTerm.const 2)
def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t34) (t35)
def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.var (Var.param 8 (Width.w32)))
def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.var (Var.param 8 (Width.w32)))
def t39 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.max) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.ctaTrips 109)) (SymTerm.const 1)) (SymTerm.const 0)
def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t18) (SymTerm.const 64)) (t19)
def t41 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t40) (SymTerm.var (Var.tmapDim 576 0)))
def t42 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t40)
def t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 576)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t42) (SymTerm.const 2))
def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t25) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t26) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.const 4294967295)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t28) (SymTerm.const 1))) (SymTerm.const 4))) (t29)
def t45 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t44) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t44) (SymTerm.var (Var.tmapDim 576 1)))
def t46 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t44)
def t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t46) (t35)
def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t46) (SymTerm.var (Var.param 8 (Width.w32)))
def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t46) (SymTerm.var (Var.param 8 (Width.w32)))
def t50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 1)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 1)) (t4))
def t51 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
def t52 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t51) (SymTerm.const 2)
def t53 : SymTerm := SymTerm.app1 (Fn1.pnot) (t52)
def t54 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t51) (SymTerm.const 1)
def t55 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t53) (SymTerm.app1 (Fn1.pnot) (t54))
def t56 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t51) (SymTerm.const 0)
def t57 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.const 0)) (SymTerm.const 0)
def t58 : SymTerm := SymTerm.app1 (Fn1.pnot) (t57)
def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const 1))) (SymTerm.const 4))
def t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 1))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t2))
def t61 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t53) (t54)
def t62 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t55) (t56)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t51) (SymTerm.const 4294967292)) (SymTerm.const 4))
def t63 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t51) (SymTerm.const 4)
def t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 256)
def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t24) (t64)
def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const 4)
def t67 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t66) (SymTerm.const 2)
def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 3)) (t67)
def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t68) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 256)) (SymTerm.const 1))
def t70 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t2)
def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-8)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t70) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t4) (SymTerm.const 8))) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t67))
def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t71) (SymTerm.const 8)
def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t15)) (SymTerm.const 256)
def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t23)) (SymTerm.const 256)
def t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t71) (SymTerm.const 8)
def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 128)
def t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t18) (t76)
def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 128)
def t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t68) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t78) (SymTerm.const 1))
def t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t17))) (SymTerm.const 128)
def t81 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t76)
def t82 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t66) (SymTerm.const 7)
def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t82) (t76)
def t84 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t83) (SymTerm.const 0)
def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t78) (SymTerm.const 256)
def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t25) (t85)
def t87 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t86) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t86) (SymTerm.var (Var.tmapDim 64 1)))
def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t83)) (SymTerm.const 1)
def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t86)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 64 1)) (SymTerm.const 1)) (SymTerm.const 1))
def t90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t73) (t74)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t85))
def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t70)) (t11)) (t4)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t90) (SymTerm.var (Var.param 8 (Width.w32))))
def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t90) (SymTerm.var (Var.param 8 (Width.w32)))
def t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 1))) (SymTerm.const 512)
def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t93) (t81)
def t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t78) (SymTerm.const 128)
def t96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 12)) (t18)) (t95)
def t97 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t96) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t96) (SymTerm.var (Var.tmapDim 192 1)))
def t98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t96)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 192 1)) (SymTerm.const 1)) (SymTerm.const 1))
def t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-4096)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t95))) (t80)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t70) (SymTerm.const 4096))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.const 4096))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t4) (SymTerm.const 4096))
def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.const 4096)
def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.const 4096)
def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t82) (SymTerm.const 128)) (t76)
def t103 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t102) (SymTerm.const 0)
def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t102)) (SymTerm.const 1)
def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 128) (t93)) (t81)
def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t82) (SymTerm.const 256)) (t76)
def t107 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t106) (SymTerm.const 0)
def t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t106)) (SymTerm.const 1)
def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 256) (t93)) (t81)
def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t82) (SymTerm.const 384)) (t76)
def t111 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t110) (SymTerm.const 0)
def t112 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t110)) (SymTerm.const 1)
def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 384) (t93)) (t81)

def summary : StructuralSummary :=
  { ntid := 256
    params := [(0, Width.w64), (8, Width.w32)]
    writes := [
  { site := 885
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t21) (t31))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t33) (t36)
    bytes := 2
    span := 1
    elem := { view := 0, indices := [t37, t38, t32] }
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 818, entry := t12, outers := [(750, t39, SymTerm.const 1)] }
    boxElems := some 1024
    atomic := false
    writerCta := []
    writerThread := SymTerm.const 128
    writerInst := []
    writerDomain := [] },
  { site := 887
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t41) (t31))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t43) (t36)
    bytes := 2
    span := 1
    elem := { view := 0, indices := [t37, t38, t42] }
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 818, entry := t12, outers := [(750, t39, SymTerm.const 1)] }
    boxElems := some 1024
    atomic := false
    writerCta := []
    writerThread := SymTerm.const 128
    writerInst := []
    writerDomain := [] },
  { site := 960
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t21) (t45))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t33) (t47)
    bytes := 2
    span := 1
    elem := { view := 0, indices := [t48, t49, t32] }
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 818, entry := t12, outers := [(750, t39, SymTerm.const 1)] }
    boxElems := some 1024
    atomic := false
    writerCta := []
    writerThread := SymTerm.const 128
    writerInst := []
    writerDomain := [] },
  { site := 962
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t41) (t45))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t43) (t47)
    bytes := 2
    span := 1
    elem := { view := 0, indices := [t48, t49, t42] }
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 818, entry := t12, outers := [(750, t39, SymTerm.const 1)] }
    boxElems := some 1024
    atomic := false
    writerCta := []
    writerThread := SymTerm.const 128
    writerInst := []
    writerDomain := [] }
  ]
    reads := [
  { site := 113
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t55) (SymTerm.app1 (Fn1.pnot) (t56))) (t58))
    addr := t59
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.var (Var.ctaTrips 109), tripsHold := SymTerm.const 1, site := 109, entry := SymTerm.const 1 }
    lift := .elems ({ view := 4, indices := [t60] }) 1
    cells := [] },
  { site := 277
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t61) (t58))
    addr := t59
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.var (Var.ctaTrips 109), tripsHold := SymTerm.const 1, site := 272, entry := SymTerm.const 1 }
    lift := .elems ({ view := 4, indices := [t60] }) 1
    cells := [] },
  { site := 277
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t61) (t57))
    addr := t59
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.var (Var.ctaTrips 109), tripsHold := SymTerm.const 1, site := 272, entry := SymTerm.const 1 }
    lift := .elems ({ view := 4, indices := [t60] }) 1
    cells := [] },
  { site := 623
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (t52)
    addr := t59
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.var (Var.ctaTrips 109), tripsHold := SymTerm.const 1, site := 619, entry := SymTerm.const 1 }
    lift := .elems ({ view := 4, indices := [t60] }) 1
    cells := [] },
  { site := 754
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t62) (SymTerm.app1 (Fn1.pnot) (t63)))
    addr := t59
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.var (Var.ctaTrips 109), tripsHold := SymTerm.const 1, site := 750, entry := SymTerm.const 1 }
    lift := .elems ({ view := 4, indices := [t60] }) 1
    cells := [] },
  { site := 754
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t62) (t63))
    addr := t59
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.var (Var.ctaTrips 109), tripsHold := SymTerm.const 1, site := 750, entry := SymTerm.const 1 }
    lift := .elems ({ view := 4, indices := [t60] }) 1
    cells := [] },
  { site := 161
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t65) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t65) (SymTerm.var (Var.tmapDim 320 0)))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t69) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t69) (SymTerm.var (Var.tmapDim 320 1)))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 320)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t65)) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t69)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 320 1)) (SymTerm.const 4)) (SymTerm.const 4)))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 147, entry := t12, outers := [(109, t39, SymTerm.const 1)] }
    boxElems := some 256
    lift := .elems ({ view := 1, indices := [t72, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t73) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t64))) (t74), t75] }) 1
    cells := [] },
  { site := 163
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t77) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t77) (SymTerm.var (Var.tmapDim 448 0)))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t79) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t79) (SymTerm.var (Var.tmapDim 448 1)))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 448)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t77)) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t79)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 448 1)) (SymTerm.const 4)) (SymTerm.const 4)))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 147, entry := t12, outers := [(109, t39, SymTerm.const 1)] }
    boxElems := some 128
    lift := .elems ({ view := 3, indices := [t72, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t80) (t81), t75] }) 1
    cells := [] },
  { site := 168
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t84) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t83) (SymTerm.var (Var.tmapDim 64 0)))) (t87))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t88)) (t89)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 147, entry := t12, outers := [(109, t39, SymTerm.const 1)] }
    boxElems := some 32768
    lift := .elems ({ view := 0, indices := [t91, t92, t94] }) 1
    cells := [] },
  { site := 170
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t84) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t83) (SymTerm.var (Var.tmapDim 192 0)))) (t97))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t88)) (t98)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 147, entry := t12, outers := [(109, t39, SymTerm.const 1)] }
    boxElems := some 16384
    lift := .elems ({ view := 2, indices := [t100, t101, t94] }) 1
    cells := [] },
  { site := 191
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t103) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t102) (SymTerm.var (Var.tmapDim 64 0)))) (t87))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t104)) (t89)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 147, entry := t12, outers := [(109, t39, SymTerm.const 1)] }
    boxElems := some 32768
    lift := .elems ({ view := 0, indices := [t91, t92, t105] }) 1
    cells := [] },
  { site := 193
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t103) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t102) (SymTerm.var (Var.tmapDim 192 0)))) (t97))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t104)) (t98)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 147, entry := t12, outers := [(109, t39, SymTerm.const 1)] }
    boxElems := some 16384
    lift := .elems ({ view := 2, indices := [t100, t101, t105] }) 1
    cells := [] },
  { site := 214
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t107) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t106) (SymTerm.var (Var.tmapDim 64 0)))) (t87))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t108)) (t89)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 147, entry := t12, outers := [(109, t39, SymTerm.const 1)] }
    boxElems := some 32768
    lift := .elems ({ view := 0, indices := [t91, t92, t109] }) 1
    cells := [] },
  { site := 216
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t107) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t106) (SymTerm.var (Var.tmapDim 192 0)))) (t97))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t108)) (t98)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 147, entry := t12, outers := [(109, t39, SymTerm.const 1)] }
    boxElems := some 16384
    lift := .elems ({ view := 2, indices := [t100, t101, t109] }) 1
    cells := [] },
  { site := 237
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t111) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t110) (SymTerm.var (Var.tmapDim 64 0)))) (t87))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t112)) (t89)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 147, entry := t12, outers := [(109, t39, SymTerm.const 1)] }
    boxElems := some 32768
    lift := .elems ({ view := 0, indices := [t91, t92, t113] }) 1
    cells := [] },
  { site := 239
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t111) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t110) (SymTerm.var (Var.tmapDim 192 0)))) (t97))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t112)) (t98)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 147, entry := t12, outers := [(109, t39, SymTerm.const 1)] }
    boxElems := some 16384
    lift := .elems ({ view := 2, indices := [t100, t101, t113] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_fa29f25f61.Disproof
