import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.«62eda604ba».Structural

def ptx : String :=
  include_str "../../kernel.ptx"

set_option maxRecDepth 200000 in
def summary : StructuralSummary :=
  let t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 104 (Width.w64))) (SymTerm.const 0)
  let t1 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (SymTerm.const 0)
  let t2 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4)
  let t3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (t2)
  let t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t3) (SymTerm.const 4)
  let t5 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t3)
  let t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 104 (Width.w64))) (t2)
  let t7 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.var (Var.param 48 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t4)) (t5))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t6))
  let t8 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)
  let t9 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (SymTerm.const 0)
  let t10 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (t7) (t8)) (t9))
  let t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 28))
  let t12 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t11) (SymTerm.const 4294967280))) (SymTerm.const 3)
  let t13 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t12) (SymTerm.var (Var.param 52 (Width.w32)))
  let t14 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 4)
  let t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t7) (t8)) (SymTerm.const 128)
  let t16 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t14) (t15))))
  let t17 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)
  let t18 : SymTerm := SymTerm.app1 (Fn1.pnot) (t17)
  let t19 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (t18)
  let t20 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
  let t21 : SymTerm := SymTerm.app3 (Fn3.selp) (t9) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ))))
  let t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 72 (Width.w64))) (t20)) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t12))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (t21))
  let t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t5))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t14))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 128))
  let t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t25 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
  let t26 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))
  let t27 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))
  let t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t27) (SymTerm.const 128)
  let t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t26) (t28)
  let t30 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
  let t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))) (SymTerm.const 8)
  let t32 : SymTerm := SymTerm.app3 (Fn3.selp) (t1) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4))
  let t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 2)
  let t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 256)
  let t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 2)) (SymTerm.const 2)
  let t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 256)
  let t37 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 0)
  let t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 4)) (SymTerm.const (-2)))
  let t39 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 0)
  let t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t24) (SymTerm.const 8)
  let t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t31)
  let t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 8)
  let t43 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t42) (SymTerm.const 0)
  let t44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 16)) (t15))))
  let t45 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (t18)
  let t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 16)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t26)) (t28)
  let t48 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 32)
  let t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t46) (SymTerm.const 8)
  let t50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 32)) (t15))))
  let t51 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (t18)
  let t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 32)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t26)) (t28)
  let t54 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 64)
  let t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t52) (SymTerm.const 8)
  let t56 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 48)) (t15))))
  let t57 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t56) (t18)
  let t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 48)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t26)) (t28)
  let t60 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 96)
  let t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t58) (SymTerm.const 8)
  let t62 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 64)) (t15))))
  let t63 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t62) (t18)
  let t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 64)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t26)) (t28)
  let t66 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 128)
  let t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t64) (SymTerm.const 8)
  let t68 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 80)) (t15))))
  let t69 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t68) (t18)
  let t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 80)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 80) (t26)) (t28)
  let t72 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 160)
  let t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t70) (SymTerm.const 8)
  let t74 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 96)) (t15))))
  let t75 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t74) (t18)
  let t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 96)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 96) (t26)) (t28)
  let t78 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 192)
  let t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t76) (SymTerm.const 8)
  let t80 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t13) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t14) (SymTerm.const 112)) (t15))))
  let t81 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t80) (t18)
  let t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t23) (SymTerm.const 112)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 112) (t26)) (t28)
  let t84 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 224)
  let t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t82) (SymTerm.const 8)
  let t86 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (t17)
  let t87 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 1)) (SymTerm.const 15)) (SymTerm.const 4)
  let t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))) (t87)) (SymTerm.const 0)
  let t89 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t88) (SymTerm.const 256)
  let t90 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 2)) (SymTerm.const 0)
  let t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 32)) (SymTerm.const 8)
  let t92 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 0)
  let t93 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t88) (SymTerm.const 15))) (SymTerm.const 16))
  let t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t42) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))) (t87)) (SymTerm.const 0)
  let t95 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t94) (SymTerm.const 256)
  let t96 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t42) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t94) (SymTerm.const 15))) (SymTerm.const 16))
  let t97 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t44) (t17)
  let t98 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 1)
  let t99 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (t17)
  let t100 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 2)
  let t101 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t56) (t17)
  let t102 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 3)
  let t103 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t62) (t17)
  let t104 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 4)
  let t105 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t68) (t17)
  let t106 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 5)
  let t107 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t74) (t17)
  let t108 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 6)
  let t109 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t80) (t17)
  let t110 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 7)
  let t111 : SymTerm := SymTerm.app1 (Fn1.pnot) (t1)
  let t112 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t0) (t111)
  let t113 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t112) (t18)
  let t114 : SymTerm := SymTerm.app1 (Fn1.pnot) (t0)
  let t115 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t5) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 7))
  let t116 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t112) (t17)
  { ntid := 256
    params := [(96, Width.w64), (104, Width.w64), (48, Width.w32), (0, Width.w64), (24, Width.w64), (32, Width.w64), (52, Width.w32), (40, Width.w64), (72, Width.w64), (80, Width.w64), (64, Width.w64), (8, Width.w32), (12, Width.w32), (16, Width.w32), (56, Width.w32), (60, Width.w32)]
    writes := [
  { site := 390
    guard := t19
    addr := t24
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t29, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t37, t39] },
  { site := 390
    guard := t19
    addr := t40
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t29, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t37, t43] },
  { site := 401
    guard := t45
    addr := t46
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t47, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t48, t39] },
  { site := 401
    guard := t45
    addr := t49
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t47, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t48, t43] },
  { site := 412
    guard := t51
    addr := t52
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t53, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t54, t39] },
  { site := 412
    guard := t51
    addr := t55
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t53, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t54, t43] },
  { site := 423
    guard := t57
    addr := t58
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t59, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t60, t39] },
  { site := 423
    guard := t57
    addr := t61
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t59, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t60, t43] },
  { site := 434
    guard := t63
    addr := t64
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t65, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t66, t39] },
  { site := 434
    guard := t63
    addr := t67
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t65, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t66, t43] },
  { site := 445
    guard := t69
    addr := t70
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t71, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t72, t39] },
  { site := 445
    guard := t69
    addr := t73
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t71, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t72, t43] },
  { site := 456
    guard := t75
    addr := t76
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t77, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t78, t39] },
  { site := 456
    guard := t75
    addr := t79
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t77, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t78, t43] },
  { site := 467
    guard := t81
    addr := t82
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t83, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t84, t39] },
  { site := 467
    guard := t81
    addr := t85
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t83, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t84, t43] },
  { site := 390
    guard := t86
    addr := t24
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t29, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t92, t93] },
  { site := 390
    guard := t86
    addr := t40
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t29, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t92, t96] },
  { site := 401
    guard := t97
    addr := t46
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t47, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t98, t93] },
  { site := 401
    guard := t97
    addr := t49
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t47, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t98, t96] },
  { site := 412
    guard := t99
    addr := t52
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t53, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t100, t93] },
  { site := 412
    guard := t99
    addr := t55
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t53, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t100, t96] },
  { site := 423
    guard := t101
    addr := t58
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t59, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t102, t93] },
  { site := 423
    guard := t101
    addr := t61
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t59, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t102, t96] },
  { site := 434
    guard := t103
    addr := t64
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t65, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t104, t93] },
  { site := 434
    guard := t103
    addr := t67
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t65, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t104, t96] },
  { site := 445
    guard := t105
    addr := t70
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t71, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t106, t93] },
  { site := 445
    guard := t105
    addr := t73
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t71, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t106, t96] },
  { site := 456
    guard := t107
    addr := t76
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t77, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t108, t93] },
  { site := 456
    guard := t107
    addr := t79
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t77, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t108, t96] },
  { site := 467
    guard := t109
    addr := t82
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t83, t30, t31] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t88
    writerInst := []
    writerDomain := [t89, t90, t110, t93] },
  { site := 467
    guard := t109
    addr := t85
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t25, t83, t30, t41] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t32), (Var.sreg (SReg.ctaidX), t34), (Var.sreg (SReg.ctaidY), t35)]
    writerThread := t94
    writerInst := []
    writerDomain := [t95, t90, t110, t96] }
  ]
    reads := [
  { site := 15
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t111) (t18)
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 32
    guard := t113
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 33
    guard := t113
    addr := t4
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 29
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t114) (t18)
    addr := t6
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 64
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t10) (t18)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t115) (SymTerm.const 31)) (SymTerm.const 25))) (SymTerm.const 7)) (SymTerm.const 4294950912)))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 14)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t20))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t21))) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4))
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.const 16384, tripsHold := SymTerm.const 1, site := 64, entry := SymTerm.const 1 }
    lift := .elems ({ view := 0, indices := [t25, t30, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 128)) (SymTerm.const 4)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 8192)) (SymTerm.const 2)) (SymTerm.const 64))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t27) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 16384))) (SymTerm.const 128)), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)) (SymTerm.const 4)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 512)) (SymTerm.const 16)) (SymTerm.const 8))] }) 1
    cells := [] },
  { site := 15
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t111) (t17)
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 32
    guard := t116
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 33
    guard := t116
    addr := t4
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 29
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t114) (t17)
    addr := t6
    bytes := 4
    loop := none
    lift := .memory
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_3.FlashAttnBwdPostprocessConvertdQ.«62eda604ba».Structural
