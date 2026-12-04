import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d1d.sm90.sm90_fp8_gemm_1d1d
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace DeepGEMM.sm90_fp8_gemm_1d1d_impl.«58105840a4».Structural

def ptx : String :=
  include_str "../../kernel.ptx"

def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 32 (Width.w32))) (SymTerm.const 127)
def t1 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t0) (SymTerm.const 7)
def t2 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t1) (SymTerm.const 5)
def t3 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (t2))
def t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 1)) (SymTerm.const 1)
def t5 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.const 132) (SymTerm.var (Var.sreg (SReg.ctaidX)))
def t6 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (t5)
def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t6) (SymTerm.const 255)
def t8 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t6) (SymTerm.const 8)) (SymTerm.const 3)
def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t1) (t8)) (SymTerm.const 8)
def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 128)
def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t7) (t9)) (SymTerm.const 7)) (t10)
def t12 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t11) (SymTerm.var (Var.tmapDim 576 0)))
def t13 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t7) (t9)) (t8)) (SymTerm.const 7)
def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 128)
def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t14) (SymTerm.const 64)
def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (t15)
def t17 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t16) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t16) (SymTerm.var (Var.tmapDim 576 1)))
def t18 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t11)
def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 576)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t18) (SymTerm.const 4))
def t20 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t16)
def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 576 1)) (SymTerm.const 4)) (SymTerm.const 4)
def t22 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t0) (SymTerm.const 2)) (SymTerm.const 1073741792))
def t23 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 132) (SymTerm.var (Var.sreg (SReg.ctaidX))))
def t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t22) (t23)) (SymTerm.const 131)) (SymTerm.const 132)
def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t24)
def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t25) (SymTerm.const 1)
def t27 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 132) (t25))) (SymTerm.const 4294967295)
def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 0)) (SymTerm.const 8)
def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.const 0) (t28))) (SymTerm.const 128)
def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 2))) (t29)
def t31 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.const 0)) (SymTerm.const 127)) (SymTerm.const 0)
def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (t31)
def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.const 0) (t28))) (SymTerm.const 128)
def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 1))) (t33)
def t35 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 0)) (SymTerm.const 63)) (SymTerm.const 7)
def t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t32) (t35)) (SymTerm.const 0)
def t37 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 0))) (SymTerm.const 0)
def t38 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t36) (SymTerm.const 128)) (SymTerm.const 64))
def t39 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t36) (SymTerm.const 128)))
def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 64)) (t15)
def t41 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t40) (SymTerm.var (Var.tmapDim 576 1)))
def t42 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t40)
def t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 64)
def t44 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t43) (SymTerm.const 0)) (SymTerm.const 63)) (SymTerm.const 7)
def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t32) (t44)) (SymTerm.const 0)
def t46 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t45) (SymTerm.const 128)) (SymTerm.const 64))
def t47 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t45) (SymTerm.const 128)))
def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t6) (SymTerm.const 5)) (SymTerm.const 134217720)
def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t1) (t48)) (SymTerm.const 8)
def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t7) (t49)
def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t7) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t50) (t49))) (t48)
def t52 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t51) (SymTerm.const 7)
def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t52) (t10)
def t54 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t53) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t53) (SymTerm.var (Var.tmapDim 320 0)))
def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const 4)
def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t14) (SymTerm.const 1)
def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t55) (t56)
def t58 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t57) (SymTerm.const 0)
def t59 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t54) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t58) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t57) (SymTerm.var (Var.tmapDim 320 1)))))
def t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 320)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t53)) (SymTerm.const 4))
def t61 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t57)
def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 320 1)) (SymTerm.const 4)) (SymTerm.const 4)
def t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t2)) (t23)) (SymTerm.const 131)
def t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t63) (SymTerm.const 132))
def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t64) (SymTerm.const 1)
def t66 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 132) (t64))) (SymTerm.const 4294967295)
def t67 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
def t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 255)
def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 5)) (SymTerm.const 134217720)
def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t1) (t69)) (SymTerm.const 8)
def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t68) (t70))) (SymTerm.const 128)
def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t71) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t69)) (SymTerm.const 128))
def t73 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t10)
def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t5) (SymTerm.const 255)
def t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t5) (SymTerm.const 5)) (SymTerm.const 134217720)
def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t1) (t75)) (SymTerm.const 8)
def t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t74) (t76))) (SymTerm.const 128)
def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t77) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t75)) (SymTerm.const 128))
def t79 : SymTerm := SymTerm.app3 (Fn3.selp) (t67) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t72) (t73)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t78) (t73))
def t80 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 1))
def t81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t80) (SymTerm.const 4)
def t82 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t50) (SymTerm.const 7)
def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t82) (t10)
def t84 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t83) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t83) (SymTerm.var (Var.tmapDim 448 0)))
def t85 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t84) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t58) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t57) (SymTerm.var (Var.tmapDim 448 1)))))
def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 448)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t83)) (SymTerm.const 4))
def t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 448 1)) (SymTerm.const 4)) (SymTerm.const 4)
def t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t68) (t70))) (SymTerm.const 128)
def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t74) (t76))) (SymTerm.const 128)
def t90 : SymTerm := SymTerm.app3 (Fn3.selp) (t67) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t88) (t73)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t89) (t73))
def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 384) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const 512))
def t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t91) (SymTerm.const 4294966912)) (t10)
def t93 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t92) (SymTerm.const 0)
def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t14) (SymTerm.const 128)
def t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t52) (t94)
def t96 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t95) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t95) (SymTerm.var (Var.tmapDim 64 1)))
def t97 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t93) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t92) (SymTerm.var (Var.tmapDim 64 0)))) (t96))
def t98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t92)) (SymTerm.const 1)
def t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t95)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 64 1)) (SymTerm.const 1)) (SymTerm.const 1))
def t100 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t94)
def t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t48)) (SymTerm.const 128))
def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t7) (t49))) (SymTerm.const 128)
def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t101) (t102)
def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t80) (SymTerm.const 512)
def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t104) (t73)
def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t82) (t94)
def t107 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t106) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t106) (SymTerm.var (Var.tmapDim 192 1)))
def t108 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t93) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t92) (SymTerm.var (Var.tmapDim 192 0)))) (t107))
def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t106)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 192 1)) (SymTerm.const 1)) (SymTerm.const 1))
def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t50)) (SymTerm.const 128))
def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t55) (SymTerm.const 1)) (t56)
def t112 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t111) (SymTerm.const 0)
def t113 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t54) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t112) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t111) (SymTerm.var (Var.tmapDim 320 1)))))
def t114 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t111)
def t115 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t81)
def t116 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t84) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t112) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t111) (SymTerm.var (Var.tmapDim 448 1)))))
def t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t91) (SymTerm.const 4294967040)) (t10)
def t118 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t117) (SymTerm.const 0)
def t119 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t118) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t117) (SymTerm.var (Var.tmapDim 64 0)))) (t96))
def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t117)) (SymTerm.const 1)
def t121 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 128) (t104)) (t73)
def t122 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t118) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t117) (SymTerm.var (Var.tmapDim 192 0)))) (t107))
def t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t55) (SymTerm.const 2)) (t56)
def t124 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t123) (SymTerm.const 0)
def t125 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t54) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t124) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t123) (SymTerm.var (Var.tmapDim 320 1)))))
def t126 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t123)
def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t81)
def t128 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t84) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t124) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t123) (SymTerm.var (Var.tmapDim 448 1)))))
def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t91) (SymTerm.const 4294967168)) (t10)
def t130 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t129) (SymTerm.const 0)
def t131 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t130) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t129) (SymTerm.var (Var.tmapDim 64 0)))) (t96))
def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t129)) (SymTerm.const 1)
def t133 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 256) (t104)) (t73)
def t134 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t130) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t129) (SymTerm.var (Var.tmapDim 192 0)))) (t107))
def t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t55) (SymTerm.const 3)) (t56)
def t136 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t135) (SymTerm.const 0)
def t137 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t54) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t136) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t135) (SymTerm.var (Var.tmapDim 320 1)))))
def t138 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t135)
def t139 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t81)
def t140 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t84) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t136) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t135) (SymTerm.var (Var.tmapDim 448 1)))))
def t141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t91) (t10)
def t142 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t141) (SymTerm.const 0)
def t143 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t142) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t141) (SymTerm.var (Var.tmapDim 64 0)))) (t96))
def t144 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t141)) (SymTerm.const 1)
def t145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 384) (t104)) (t73)
def t146 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t142) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t141) (SymTerm.var (Var.tmapDim 192 0)))) (t107))

def summary : StructuralSummary :=
  { ntid := 384
    params := [(32, Width.w32)]
    writes := [
  { site := 1403
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (t17))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t20) (t21))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0, t20, t18] }
    loop := some { depth := 0, trips := t26, tripsHold := t27, site := 284, entry := t3 }
    boxElems := some 8192
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 0
    writerInst := [(Var.boxElem, t36), (Var.iter 0, SymTerm.const 0)]
    writerDomain := [t37, SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 8192), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t34) (t38), t39] },
  { site := 1403
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (t41))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t42) (t21))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0, t42, t18] }
    loop := some { depth := 0, trips := t26, tripsHold := t27, site := 284, entry := t3 }
    boxElems := some 8192
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, t45), (Var.iter 0, SymTerm.const 0)]
    writerDomain := [t37, SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t45) (SymTerm.const 8192), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t43) (t46), t47] }
  ]
    reads := [
  { site := 115
    guard := t59
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t60) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t61) (t62))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 128
    lift := .elems ({ view := 1, indices := [t79, t81] }) 1
    cells := [] },
  { site := 117
    guard := t85
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t86) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t61) (t87))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 128
    lift := .elems ({ view := 3, indices := [t90, t81] }) 1
    cells := [] },
  { site := 120
    guard := t97
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t98)) (t99)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 16384
    lift := .elems ({ view := 0, indices := [t103, t105] }) 1
    cells := [] },
  { site := 122
    guard := t108
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t98)) (t109)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 16384
    lift := .elems ({ view := 2, indices := [t110, t105] }) 1
    cells := [] },
  { site := 132
    guard := t113
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t60) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t114) (t62))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 128
    lift := .elems ({ view := 1, indices := [t79, t115] }) 1
    cells := [] },
  { site := 134
    guard := t116
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t86) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t114) (t87))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 128
    lift := .elems ({ view := 3, indices := [t90, t115] }) 1
    cells := [] },
  { site := 137
    guard := t119
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t120)) (t99)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 16384
    lift := .elems ({ view := 0, indices := [t103, t121] }) 1
    cells := [] },
  { site := 139
    guard := t122
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t120)) (t109)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 16384
    lift := .elems ({ view := 2, indices := [t110, t121] }) 1
    cells := [] },
  { site := 148
    guard := t125
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t60) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t126) (t62))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 128
    lift := .elems ({ view := 1, indices := [t79, t127] }) 1
    cells := [] },
  { site := 150
    guard := t128
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t86) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t126) (t87))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 128
    lift := .elems ({ view := 3, indices := [t90, t127] }) 1
    cells := [] },
  { site := 153
    guard := t131
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t132)) (t99)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 16384
    lift := .elems ({ view := 0, indices := [t103, t133] }) 1
    cells := [] },
  { site := 155
    guard := t134
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t132)) (t109)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 16384
    lift := .elems ({ view := 2, indices := [t110, t133] }) 1
    cells := [] },
  { site := 164
    guard := t137
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t60) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t138) (t62))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 128
    lift := .elems ({ view := 1, indices := [t79, t139] }) 1
    cells := [] },
  { site := 166
    guard := t140
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t86) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t138) (t87))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 128
    lift := .elems ({ view := 3, indices := [t90, t139] }) 1
    cells := [] },
  { site := 168
    guard := t143
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t144)) (t99)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 16384
    lift := .elems ({ view := 0, indices := [t103, t145] }) 1
    cells := [] },
  { site := 170
    guard := t146
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t144)) (t109)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 104, entry := SymTerm.const 1, outers := [(90, t65, t66)] }
    boxElems := some 16384
    lift := .elems ({ view := 2, indices := [t110, t145] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end DeepGEMM.sm90_fp8_gemm_1d1d_impl.«58105840a4».Structural
