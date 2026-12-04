import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Structural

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
  let t8 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (SymTerm.const 0)
  let t9 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 80)) (t7)) (t8))
  let t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 28))
  let t11 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t10) (SymTerm.const 4294967280))) (SymTerm.const 3)
  let t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.var (Var.param 52 (Width.w32)))
  let t13 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 4)
  let t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4294967216) (t7)) (SymTerm.const 80)
  let t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t9) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t13) (t14))))
  let t16 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)
  let t17 : SymTerm := SymTerm.app1 (Fn1.pnot) (t16)
  let t18 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t17)
  let t19 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
  let t20 : SymTerm := SymTerm.app3 (Fn3.selp) (t8) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ))))
  let t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 72 (Width.w64))) (t19)) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t11))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (t20))
  let t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t5))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t13))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 80))
  let t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t21) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t24 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
  let t25 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))
  let t26 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))
  let t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t26) (SymTerm.const 80)
  let t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t25) (t27)
  let t29 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
  let t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))) (SymTerm.const 8)
  let t31 : SymTerm := SymTerm.app3 (Fn3.selp) (t1) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4))
  let t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 2)
  let t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t32) (SymTerm.const 160)
  let t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 2)) (SymTerm.const 2)
  let t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t32) (SymTerm.const 160)
  let t36 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 0)
  let t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 4)) (SymTerm.const (-2)))
  let t38 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t37) (SymTerm.const 0)
  let t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t23) (SymTerm.const 8)
  let t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t30)
  let t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t37) (SymTerm.const 8)
  let t42 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.const 0)
  let t43 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t9) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 16)) (t14))))
  let t44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (t17)
  let t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t21) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.const 16)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t25)) (t27)
  let t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 32)
  let t48 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.const 0)
  let t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t45) (SymTerm.const 8)
  let t50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t9) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 32)) (t14))))
  let t51 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (t17)
  let t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t21) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.const 32)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t25)) (t27)
  let t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 64)
  let t55 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.const 0)
  let t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t52) (SymTerm.const 8)
  let t57 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t9) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 48)) (t14))))
  let t58 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t57) (t17)
  let t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t21) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.const 48)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t25)) (t27)
  let t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 96)
  let t62 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.const 0)
  let t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t59) (SymTerm.const 8)
  let t64 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t9) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t13) (SymTerm.const 64)) (t14))))
  let t65 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t64) (t17)
  let t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t21) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t22) (SymTerm.const 64)) (SymTerm.var (Var.param 64 (Width.w64))))) (SymTerm.const 1))
  let t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t25)) (t27)
  let t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 128)
  let t69 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 0)
  let t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t66) (SymTerm.const 8)
  let t71 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t16)
  let t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t37) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))
  let t73 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 1)) (SymTerm.const 15)) (SymTerm.const 4)
  let t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t72) (t73)) (SymTerm.const 0)
  let t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.const 4)) (SymTerm.const 15)) (SymTerm.const 0))
  let t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t75) (t73)) (SymTerm.const 0)
  let t77 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t43) (t16)
  let t78 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.const 1)) (SymTerm.const 15)) (SymTerm.const 4)
  let t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t72) (t78)) (SymTerm.const 0)
  let t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t75) (t78)) (SymTerm.const 0)
  let t81 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t50) (t16)
  let t82 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.const 1)) (SymTerm.const 15)) (SymTerm.const 4)
  let t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t72) (t82)) (SymTerm.const 0)
  let t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t75) (t82)) (SymTerm.const 0)
  let t85 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t57) (t16)
  let t86 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.const 1)) (SymTerm.const 15)) (SymTerm.const 4)
  let t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t72) (t86)) (SymTerm.const 0)
  let t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t75) (t86)) (SymTerm.const 0)
  let t89 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t64) (t16)
  let t90 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 1)) (SymTerm.const 15)) (SymTerm.const 4)
  let t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t72) (t90)) (SymTerm.const 0)
  let t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (t75) (t90)) (SymTerm.const 0)
  let t93 : SymTerm := SymTerm.app1 (Fn1.pnot) (t1)
  let t94 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t0) (t93)
  let t95 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (t17)
  let t96 : SymTerm := SymTerm.app1 (Fn1.pnot) (t0)
  let t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 80) (t5)) (SymTerm.const 1717986919)
  let t98 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t97) (SymTerm.const 5)
  let t99 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t97) (SymTerm.const 31)
  let t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)) (SymTerm.const 4)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 512)) (SymTerm.const 10)) (SymTerm.const 8))
  let t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 10240)
  let t102 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t94) (t16)
  { ntid := 256
    params := [(96, Width.w64), (104, Width.w64), (48, Width.w32), (0, Width.w64), (24, Width.w64), (32, Width.w64), (52, Width.w32), (40, Width.w64), (72, Width.w64), (80, Width.w64), (64, Width.w64), (8, Width.w32), (12, Width.w32), (16, Width.w32), (56, Width.w32), (60, Width.w32)]
    writes := [
  { site := 311
    guard := t18
    addr := t23
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t28, t29, t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t36, t38] },
  { site := 311
    guard := t18
    addr := t39
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t28, t29, t40] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t36, t42] },
  { site := 322
    guard := t44
    addr := t45
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t46, t29, t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t48, t38] },
  { site := 322
    guard := t44
    addr := t49
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t46, t29, t40] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t48, t42] },
  { site := 333
    guard := t51
    addr := t52
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t53, t29, t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t55, t38] },
  { site := 333
    guard := t51
    addr := t56
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t53, t29, t40] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t55, t42] },
  { site := 344
    guard := t58
    addr := t59
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t60, t29, t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t62, t38] },
  { site := 344
    guard := t58
    addr := t63
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t60, t29, t40] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t62, t42] },
  { site := 355
    guard := t65
    addr := t66
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t67, t29, t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t69, t38] },
  { site := 355
    guard := t65
    addr := t70
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t67, t29, t40] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1, t69, t42] },
  { site := 311
    guard := t71
    addr := t23
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t28, t29, t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := t74
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t74) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t74) (SymTerm.const 4))) (SymTerm.const 2)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t37) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t74) (SymTerm.const 15))) (SymTerm.const 16))] },
  { site := 311
    guard := t71
    addr := t39
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t28, t29, t40] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := t76
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t76) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t76) (SymTerm.const 4))) (SymTerm.const 2)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t76) (SymTerm.const 15))) (SymTerm.const 16))] },
  { site := 322
    guard := t77
    addr := t45
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t46, t29, t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := t79
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t79) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t79) (SymTerm.const 4))) (SymTerm.const 2)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t37) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t79) (SymTerm.const 15))) (SymTerm.const 16))] },
  { site := 322
    guard := t77
    addr := t49
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t46, t29, t40] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := t80
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t80) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t80) (SymTerm.const 4))) (SymTerm.const 2)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t80) (SymTerm.const 15))) (SymTerm.const 16))] },
  { site := 333
    guard := t81
    addr := t52
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t53, t29, t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := t83
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t83) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t83) (SymTerm.const 4))) (SymTerm.const 2)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t37) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t83) (SymTerm.const 15))) (SymTerm.const 16))] },
  { site := 333
    guard := t81
    addr := t56
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t53, t29, t40] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := t84
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t84) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t84) (SymTerm.const 4))) (SymTerm.const 2)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t84) (SymTerm.const 15))) (SymTerm.const 16))] },
  { site := 344
    guard := t85
    addr := t59
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t60, t29, t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := t87
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t87) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t87) (SymTerm.const 4))) (SymTerm.const 2)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t37) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t87) (SymTerm.const 15))) (SymTerm.const 16))] },
  { site := 344
    guard := t85
    addr := t63
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t60, t29, t40] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := t88
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t88) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t88) (SymTerm.const 4))) (SymTerm.const 2)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t88) (SymTerm.const 15))) (SymTerm.const 16))] },
  { site := 355
    guard := t89
    addr := t66
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t67, t29, t30] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := t91
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t91) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t91) (SymTerm.const 4))) (SymTerm.const 2)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t37) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t91) (SymTerm.const 15))) (SymTerm.const 16))] },
  { site := 355
    guard := t89
    addr := t70
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t24, t67, t29, t40] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t31), (Var.sreg (SReg.ctaidX), t33), (Var.sreg (SReg.ctaidY), t34)]
    writerThread := t92
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t92) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t92) (SymTerm.const 4))) (SymTerm.const 2)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (t92) (SymTerm.const 15))) (SymTerm.const 16))] }
  ]
    reads := [
  { site := 15
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t93) (t17)
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 31
    guard := t95
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 32
    guard := t95
    addr := t4
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 28
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t96) (t17)
    addr := t6
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 63
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t9) (t17)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t1) (SymTerm.const 0) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t98) (t99)) (SymTerm.const 10240)))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 10240)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t19))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t20))) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4))
    bytes := 4
    loop := some { depth := 0, trips := SymTerm.const 10240, tripsHold := SymTerm.const 1, site := 63, entry := SymTerm.const 1 }
    lift := .elems ({ view := 0, indices := [t24, t29, SymTerm.app3 (Fn3.selp) (t1) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t26) (t101)) (SymTerm.const 80))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t98)) (t26)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t99))) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t24) (SymTerm.const 80)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t5))) (SymTerm.const 80))) (t101)) (SymTerm.const 80))), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 16)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 128)) (SymTerm.const 4)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 5120)) (SymTerm.const 2)) (SymTerm.const 64))] }) 1
    cells := [] },
  { site := 15
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t93) (t16)
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 31
    guard := t102
    addr := t3
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 32
    guard := t102
    addr := t4
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 28
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t96) (t16)
    addr := t6
    bytes := 4
    loop := none
    lift := .memory
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Structural
