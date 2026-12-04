import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_fp8_fp4_gemm_1d1d.sm100.sm100_fp8_fp4_gemm_1d1d
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Structural

def ptx : String :=
  include_str "../../kernel.ptx"

set_option maxRecDepth 200000 in
def summary : StructuralSummary :=
  let t0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.const 127)) (SymTerm.const 7)
  let t1 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.const 4)
  let t2 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (t1))
  let t3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 148))
  let t4 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t3)
  let t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t3) (SymTerm.const 4)) (SymTerm.const 268435440)
  let t6 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t0) (t5)) (SymTerm.const 16))
  let t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (t4) (SymTerm.const 255)) (t6)
  let t8 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w16 }) (t7) (SymTerm.const 256)
  let t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 4294967295) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1))) (SymTerm.const 1)) (SymTerm.const 1)
  let t10 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 0)
  let t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 32)
  let t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.app3 (Fn3.selp) (t10) (SymTerm.const 224) (SymTerm.const 0))) (t11)
  let t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t4) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t7) (t6)))) (SymTerm.const 255))) (SymTerm.const 7)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 32)) (SymTerm.const 128))
  let t14 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t13) (SymTerm.var (Var.tmapDim 576 1)))
  let t15 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t12)
  let t16 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t13)
  let t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t16) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 576 1)) (SymTerm.const 4)) (SymTerm.const 4))
  let t18 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.app1 (Fn1.iun (IUn.not) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))))) (SymTerm.const 2)) (SymTerm.const 464320789)) (SymTerm.const 2)
  let t19 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w32 }) (t18)) (SymTerm.const 1))
  let t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t19)
  let t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t20) (SymTerm.const 1)
  let t22 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t19) (SymTerm.const 1)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t20) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t19) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t20))) (SymTerm.const 2147483647))
  let t23 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 0))) (SymTerm.const 0)
  let t24 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 0)) (SymTerm.const 16))
  let t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (SymTerm.const 0) (t24)
  let t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t25))) (SymTerm.const 256))
  let t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 224)
  let t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.outIndex 1))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t25) (t24)))) (SymTerm.const 255))) (SymTerm.const 128))
  let t29 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.const 0)) (SymTerm.const 127)) (SymTerm.const 5)
  let t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t29)) (SymTerm.const 0)
  let t31 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.const 4096)
  let t32 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t30) (SymTerm.const 32)) (SymTerm.const 128)))
  let t33 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t30) (SymTerm.const 32)))
  let t34 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t23) (t31)) (t32)) (t33)
  let t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t29)) (SymTerm.const 0)
  let t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.app3 (Fn3.selp) (t10) (SymTerm.const 192) (SymTerm.const 32))) (t11)
  let t37 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t36)
  let t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 192)
  let t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t29)) (SymTerm.const 0)
  let t40 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t39) (SymTerm.const 4096)
  let t41 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t39) (SymTerm.const 32)) (SymTerm.const 128)))
  let t42 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t39) (SymTerm.const 32)))
  let t43 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t23) (t40)) (t41)) (t42)
  let t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 32)
  let t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t29)) (SymTerm.const 0)
  let t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.app3 (Fn3.selp) (t10) (SymTerm.const 160) (SymTerm.const 64))) (t11)
  let t47 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t46)
  let t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 160)
  let t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t29)) (SymTerm.const 0)
  let t50 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t49) (SymTerm.const 4096)
  let t51 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t49) (SymTerm.const 32)) (SymTerm.const 128)))
  let t52 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t49) (SymTerm.const 32)))
  let t53 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t23) (t50)) (t51)) (t52)
  let t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 64)
  let t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t29)) (SymTerm.const 0)
  let t56 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t9) (SymTerm.const 5)
  let t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 128) (t56))) (t11)
  let t58 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t57)
  let t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 128)
  let t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t59) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t29)) (SymTerm.const 0)
  let t61 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t60) (SymTerm.const 4096)
  let t62 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t60) (SymTerm.const 32)) (SymTerm.const 128)))
  let t63 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t59) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t60) (SymTerm.const 32)))
  let t64 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t23) (t61)) (t62)) (t63)
  let t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 96)
  let t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t65) (SymTerm.const 0)) (SymTerm.const 31)) (SymTerm.const 0))) (t29)) (SymTerm.const 0)
  let t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t56) (SymTerm.const 96))) (t11)
  let t68 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t67)
  let t69 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t66) (SymTerm.const 4096)
  let t70 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t66) (SymTerm.const 32)) (SymTerm.const 128)))
  let t71 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t65) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t66) (SymTerm.const 32)))
  let t72 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t23) (t69)) (t70)) (t71)
  let t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.app3 (Fn3.selp) (t10) (SymTerm.const 64) (SymTerm.const 160))) (t11)
  let t74 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t73)
  let t75 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t55) (SymTerm.const 4096)
  let t76 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t55) (SymTerm.const 32)) (SymTerm.const 128)))
  let t77 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t55) (SymTerm.const 32)))
  let t78 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t23) (t75)) (t76)) (t77)
  let t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.app3 (Fn3.selp) (t10) (SymTerm.const 32) (SymTerm.const 192))) (t11)
  let t80 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t79)
  let t81 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t45) (SymTerm.const 4096)
  let t82 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t45) (SymTerm.const 32)) (SymTerm.const 128)))
  let t83 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t45) (SymTerm.const 32)))
  let t84 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t23) (t81)) (t82)) (t83)
  let t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.app3 (Fn3.selp) (t10) (SymTerm.const 0) (SymTerm.const 224))) (t11)
  let t86 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t85)
  let t87 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 4096)
  let t88 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t35) (SymTerm.const 32)) (SymTerm.const 128)))
  let t89 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t35) (SymTerm.const 32)))
  let t90 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t23) (t87)) (t88)) (t89)
  let t91 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 1)) (SymTerm.const 1)) (SymTerm.const 148) (SymTerm.var (Var.sreg (SReg.ctaidX)))
  let t92 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (t91)
  let t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t92) (SymTerm.const 4)) (SymTerm.const 268435440)
  let t94 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t92)
  let t95 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t0) (t93)) (SymTerm.const 16))
  let t96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (t94) (SymTerm.const 255)) (t95)
  let t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t94) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t96) (t95)))) (SymTerm.const 255)
  let t98 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t93) (t97)) (SymTerm.const 7)
  let t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 128)
  let t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t98) (t99)
  let t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const 1)
  let t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 128)
  let t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t101) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t102) (SymTerm.const 1))
  let t104 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t18)
  let t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t104) (SymTerm.const 1)
  let t106 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t104)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t104) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t104)) (SymTerm.const 4294967295))
  let t107 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 0)
  let t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4)) (SymTerm.const 268435440)
  let t109 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.var (Var.sreg (SReg.ctaidX)))
  let t110 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t0) (t108)) (SymTerm.const 16))
  let t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (t109) (SymTerm.const 255)) (t110)
  let t112 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t99)
  let t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t91) (SymTerm.const 4)) (SymTerm.const 268435440)
  let t114 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t91)
  let t115 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t0) (t113)) (SymTerm.const 16))
  let t116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (t114) (SymTerm.const 255)) (t115)
  let t117 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 1))
  let t118 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w16 }) (t96) (SymTerm.const 256)
  let t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 256)
  let t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t118) (t119)
  let t121 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t101) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.boxElem)) (SymTerm.const 256)) (SymTerm.const 1))
  let t122 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t119)
  let t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 256) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 1)) (SymTerm.const 512))
  let t124 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t123) (SymTerm.const 4294967040)) (t99)
  let t125 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t124) (SymTerm.const 0)
  let t126 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t102) (SymTerm.const 128)
  let t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t98) (t126)
  let t128 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t127) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t127) (SymTerm.var (Var.tmapDim 64 1)))
  let t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t124)) (SymTerm.const 1)
  let t130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t127)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 64 1)) (SymTerm.const 1)) (SymTerm.const 1))
  let t131 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t93)) (SymTerm.const 128)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t126))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t97)) (SymTerm.const 128))
  let t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t117) (SymTerm.const 512)
  let t133 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t132) (t112)
  let t134 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t102) (SymTerm.const 256)
  let t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t118) (t134)
  let t136 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t135) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t135) (SymTerm.var (Var.tmapDim 192 1)))
  let t137 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t135)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 192 1)) (SymTerm.const 1)) (SymTerm.const 1))
  let t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t134)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t96))) (SymTerm.const 256))
  let t139 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t123) (SymTerm.const 4294967168)) (t99)
  let t140 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t139) (SymTerm.const 0)
  let t141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t139)) (SymTerm.const 1)
  let t142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 128) (t132)) (t112)
  let t143 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t123) (t99)
  let t144 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t143) (SymTerm.const 0)
  let t145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t143)) (SymTerm.const 1)
  let t146 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 256) (t132)) (t112)
  let t147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t123) (SymTerm.const 128)) (t99)
  let t148 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t147) (SymTerm.const 0)
  let t149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t147)) (SymTerm.const 1)
  let t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 384) (t132)) (t112)
  { ntid := 256
    params := [(8, Width.w32)]
    writes := [
  { site := 969
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t12) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t12) (SymTerm.var (Var.tmapDim 576 0)))) (t14))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 576)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t15) (SymTerm.const 4))) (t17)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0, t16, t15] }
    loop := some { depth := 0, trips := t21, tripsHold := t22, site := 824, entry := t2 }
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, SymTerm.app3 (Fn3.selp) (t34) (t30) (t35)), (Var.iter 0, SymTerm.const 0)]
    writerDomain := [t34, SymTerm.app3 (Fn3.selp) (t34) (t23) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t34) (t31) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t34) (t32) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t34) (t33) (SymTerm.const 1), SymTerm.const 1, SymTerm.const 1, SymTerm.const 1, SymTerm.const 1] },
  { site := 1043
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t36) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t36) (SymTerm.var (Var.tmapDim 576 0)))) (t14))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 576)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t37) (SymTerm.const 4))) (t17)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0, t16, t37] }
    loop := some { depth := 0, trips := t21, tripsHold := t22, site := 824, entry := t2 }
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, SymTerm.app3 (Fn3.selp) (t43) (t39) (t45)), (Var.iter 0, SymTerm.const 0)]
    writerDomain := [t43, SymTerm.app3 (Fn3.selp) (t43) (t23) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t43) (t40) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t43) (t41) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t43) (t42) (SymTerm.const 1), SymTerm.const 1, SymTerm.const 1, SymTerm.const 1, SymTerm.const 1] },
  { site := 1100
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t46) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t46) (SymTerm.var (Var.tmapDim 576 0)))) (t14))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 576)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.const 4))) (t17)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0, t16, t47] }
    loop := some { depth := 0, trips := t21, tripsHold := t22, site := 824, entry := t2 }
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, SymTerm.app3 (Fn3.selp) (t53) (t49) (t55)), (Var.iter 0, SymTerm.const 0)]
    writerDomain := [t53, SymTerm.app3 (Fn3.selp) (t53) (t23) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t53) (t50) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t53) (t51) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t53) (t52) (SymTerm.const 1), SymTerm.const 1, SymTerm.const 1, SymTerm.const 1, SymTerm.const 1] },
  { site := 1158
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t57) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t57) (SymTerm.var (Var.tmapDim 576 0)))) (t14))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 576)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 4))) (t17)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0, t16, t58] }
    loop := some { depth := 0, trips := t21, tripsHold := t22, site := 824, entry := t2 }
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, SymTerm.app3 (Fn3.selp) (t64) (t60) (t66)), (Var.iter 0, SymTerm.const 0)]
    writerDomain := [t64, SymTerm.app3 (Fn3.selp) (t64) (t23) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t64) (t61) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t64) (t62) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t64) (t63) (SymTerm.const 1), SymTerm.const 1, SymTerm.const 1, SymTerm.const 1, SymTerm.const 1] },
  { site := 1214
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t67) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t67) (SymTerm.var (Var.tmapDim 576 0)))) (t14))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 576)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 4))) (t17)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0, t16, t68] }
    loop := some { depth := 0, trips := t21, tripsHold := t22, site := 824, entry := t2 }
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, SymTerm.app3 (Fn3.selp) (t72) (t66) (t60)), (Var.iter 0, SymTerm.const 0)]
    writerDomain := [t72, SymTerm.app3 (Fn3.selp) (t72) (t23) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t72) (t69) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t72) (t70) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t72) (t71) (SymTerm.const 1), SymTerm.const 1, SymTerm.const 1, SymTerm.const 1, SymTerm.const 1] },
  { site := 1272
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t73) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t73) (SymTerm.var (Var.tmapDim 576 0)))) (t14))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 576)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t74) (SymTerm.const 4))) (t17)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0, t16, t74] }
    loop := some { depth := 0, trips := t21, tripsHold := t22, site := 824, entry := t2 }
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, SymTerm.app3 (Fn3.selp) (t78) (t55) (t49)), (Var.iter 0, SymTerm.const 0)]
    writerDomain := [t78, SymTerm.app3 (Fn3.selp) (t78) (t23) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t78) (t75) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t78) (t76) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t78) (t77) (SymTerm.const 1), SymTerm.const 1, SymTerm.const 1, SymTerm.const 1, SymTerm.const 1] },
  { site := 1329
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t79) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t79) (SymTerm.var (Var.tmapDim 576 0)))) (t14))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 576)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t80) (SymTerm.const 4))) (t17)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0, t16, t80] }
    loop := some { depth := 0, trips := t21, tripsHold := t22, site := 824, entry := t2 }
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, SymTerm.app3 (Fn3.selp) (t84) (t45) (t39)), (Var.iter 0, SymTerm.const 0)]
    writerDomain := [t84, SymTerm.app3 (Fn3.selp) (t84) (t23) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t84) (t81) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t84) (t82) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t84) (t83) (SymTerm.const 1), SymTerm.const 1, SymTerm.const 1, SymTerm.const 1, SymTerm.const 1] },
  { site := 1392
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t85) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t85) (SymTerm.var (Var.tmapDim 576 0)))) (t14))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 576)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t86) (SymTerm.const 4))) (t17)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.const 0, t16, t86] }
    loop := some { depth := 0, trips := t21, tripsHold := t22, site := 824, entry := t2 }
    boxElems := some 4096
    atomic := true
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.const 0)]
    writerThread := SymTerm.const 128
    writerInst := [(Var.boxElem, SymTerm.app3 (Fn3.selp) (t90) (t35) (t30)), (Var.iter 0, SymTerm.const 0)]
    writerDomain := [t90, SymTerm.app3 (Fn3.selp) (t90) (t23) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t90) (t87) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t90) (t88) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t90) (t89) (SymTerm.const 1), SymTerm.const 1, SymTerm.const 1, SymTerm.const 1, SymTerm.const 1] }
  ]
    reads := [
  { site := 150
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t100) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t100) (SymTerm.var (Var.tmapDim 320 0)))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t103) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t103) (SymTerm.var (Var.tmapDim 320 1)))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 320)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t100)) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t103)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 320 1)) (SymTerm.const 4)) (SymTerm.const 4)))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 134, entry := SymTerm.const 1, outers := [(116, t105, t106)] }
    boxElems := some 128
    lift := .elems ({ view := 1, indices := [SymTerm.const 0, SymTerm.app3 (Fn3.selp) (t107) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t108)) (SymTerm.const 128)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t109) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t111) (t110)))) (SymTerm.const 255))) (SymTerm.const 128))) (t112)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t113)) (SymTerm.const 128)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t114) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t116) (t115)))) (SymTerm.const 255))) (SymTerm.const 128))) (t112)), t117] }) 1
    cells := [] },
  { site := 154
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t120) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t120) (SymTerm.var (Var.tmapDim 448 0)))) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t121) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t121) (SymTerm.var (Var.tmapDim 448 1)))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 448)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t120)) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t121)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapStride 448 1)) (SymTerm.const 4)) (SymTerm.const 4)))
    bytes := 4
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 134, entry := SymTerm.const 1, outers := [(116, t105, t106)] }
    boxElems := some 256
    lift := .elems ({ view := 3, indices := [SymTerm.const 0, SymTerm.app3 (Fn3.selp) (t107) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t122) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t111))) (SymTerm.const 256))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t122) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t116))) (SymTerm.const 256))), t117] }) 1
    cells := [] },
  { site := 161
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t125) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t124) (SymTerm.var (Var.tmapDim 64 0)))) (t128))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t129)) (t130)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 134, entry := SymTerm.const 1, outers := [(116, t105, t106)] }
    boxElems := some 16384
    lift := .elems ({ view := 0, indices := [t131, t133] }) 1
    cells := [] },
  { site := 165
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t125) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t124) (SymTerm.var (Var.tmapDim 192 0)))) (t136))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t129)) (t137)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 134, entry := SymTerm.const 1, outers := [(116, t105, t106)] }
    boxElems := some 32768
    lift := .elems ({ view := 2, indices := [t138, t133] }) 1
    cells := [] },
  { site := 197
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t140) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t139) (SymTerm.var (Var.tmapDim 64 0)))) (t128))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t141)) (t130)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 134, entry := SymTerm.const 1, outers := [(116, t105, t106)] }
    boxElems := some 16384
    lift := .elems ({ view := 0, indices := [t131, t142] }) 1
    cells := [] },
  { site := 201
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t140) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t139) (SymTerm.var (Var.tmapDim 192 0)))) (t136))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t141)) (t137)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 134, entry := SymTerm.const 1, outers := [(116, t105, t106)] }
    boxElems := some 32768
    lift := .elems ({ view := 2, indices := [t138, t142] }) 1
    cells := [] },
  { site := 232
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t144) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t143) (SymTerm.var (Var.tmapDim 64 0)))) (t128))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t145)) (t130)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 134, entry := SymTerm.const 1, outers := [(116, t105, t106)] }
    boxElems := some 16384
    lift := .elems ({ view := 0, indices := [t131, t146] }) 1
    cells := [] },
  { site := 236
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t144) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t143) (SymTerm.var (Var.tmapDim 192 0)))) (t136))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t145)) (t137)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 134, entry := SymTerm.const 1, outers := [(116, t105, t106)] }
    boxElems := some 32768
    lift := .elems ({ view := 2, indices := [t138, t146] }) 1
    cells := [] },
  { site := 268
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t148) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t147) (SymTerm.var (Var.tmapDim 64 0)))) (t128))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 64)) (t149)) (t130)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 134, entry := SymTerm.const 1, outers := [(116, t105, t106)] }
    boxElems := some 16384
    lift := .elems ({ view := 0, indices := [t131, t150] }) 1
    cells := [] },
  { site := 272
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t2) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t148) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (t147) (SymTerm.var (Var.tmapDim 192 0)))) (t136))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.tmapBase 192)) (t149)) (t137)
    bytes := 1
    loop := some { depth := 1, trips := SymTerm.const 8, tripsHold := SymTerm.const 1, site := 134, entry := SymTerm.const 1, outers := [(116, t105, t106)] }
    boxElems := some 32768
    lift := .elems ({ view := 2, indices := [t138, t150] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Structural
