import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_hdim128_bf16_sm80.sm100.flash_bwd_hdim128_bf16_sm80
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace FA_2.flash_bwd_dot_do_o_kernel.sm100_f64cc1f00b.Structural

def ptx : String :=
  include_str "../../kernel.ptx"

set_option maxRecDepth 200000 in
def summary : StructuralSummary :=
  let t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0)
  let t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4))
  let t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t1) (SymTerm.const 4)
  let t3 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0)
  let t4 : SymTerm := SymTerm.app3 (Fn3.selp) (t3) (SymTerm.const 4294967295) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t1))
  let t5 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t2)) (t4)) (SymTerm.var (Var.param 180 (Width.w32)))
  let t6 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6)
  let t7 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (t5) (t6))
  let t8 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7)) (SymTerm.const 0)))
  let t9 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)
  let t10 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t9)
  let t11 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.const 4294967295)
  let t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 624 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t10) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.var (Var.sreg (SReg.ctaidZ)))) (SymTerm.var (Var.param 196 (Width.w32)))) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.const 7)) (SymTerm.var (Var.param 212 (Width.w32)))) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t11) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 196 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY)))) (t4)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 7))))) (t6)))) (SymTerm.const 2))
  let t13 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 464 (Width.w8))) (SymTerm.const 0)
  let t14 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
  let t15 : SymTerm := SymTerm.app1 (Fn1.pnot) (t13)
  let t16 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t11)) (t3)
  let t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 64)
  let t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t17) (t10)
  let t19 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
  let t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const (-128))
  let t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t14) (SymTerm.const 128)
  let t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)) (SymTerm.const 4)
  let t23 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (t3)
  let t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 4)
  let t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.const 256)
  let t26 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t3)
  let t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4)
  let t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 512)) (t24)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.const 512))
  let t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.const 256)
  let t30 : SymTerm := SymTerm.app1 (Fn1.pnot) (t3)
  let t31 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (t30)
  let t32 : SymTerm := SymTerm.app3 (Fn3.selp) (t23) (t25) (SymTerm.app3 (Fn3.selp) (t26) (t29) (SymTerm.app3 (Fn3.selp) (t31) (t25) (t29)))
  let t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.const 256)
  let t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 2)) (SymTerm.const 31)) (SymTerm.const 3))) (SymTerm.const 0)
  let t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t28) (SymTerm.const 256)
  let t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 2)) (SymTerm.const 31)) (SymTerm.const 3))) (SymTerm.const 0)
  let t37 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t23) (t31)
  let t38 : SymTerm := SymTerm.app3 (Fn3.selp) (t37) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 256)) (SymTerm.const 1)
  let t39 : SymTerm := SymTerm.app3 (Fn3.selp) (t37) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 4)) (SymTerm.const 0)) (SymTerm.const 1)
  let t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 128)) (SymTerm.const 2)
  let t41 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t26) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (t30))
  let t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t17)) (t10)
  let t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 128)
  let t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t43) (SymTerm.const 2)) (SymTerm.const 31)) (SymTerm.const 3))) (SymTerm.const 0)
  let t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t5) (t6)
  let t46 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t9) (t45)))
  let t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)) (SymTerm.const 56)
  let t48 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t47) (SymTerm.var (Var.param 192 (Width.w32))))
  let t49 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t46) (t48)
  let t50 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t6)
  let t51 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t47)
  let t52 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t4) (SymTerm.const 4294967295)
  let t53 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t4)
  let t54 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
  let t55 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
  let t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (t50)) (t51)) (SymTerm.app3 (Fn3.selp) (t52) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (t53)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 528 (Width.w64))) (t54)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 544 (Width.w64))) (t55))
  let t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t56) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (t10))
  let t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 472 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t57) (t57))
  let t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 64)
  let t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t59) (t10)
  let t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t51)
  let t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t51)
  let t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 6) (t51)
  let t64 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t47) (SymTerm.const 64)) (SymTerm.var (Var.param 192 (Width.w32))))
  let t65 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t46) (t64)
  let t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t58) (SymTerm.const 128)
  let t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t51)
  let t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 66) (t51)
  let t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 68) (t51)
  let t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 70) (t51)
  let t71 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t10)
  let t72 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t71) (SymTerm.const 32)) (t45)))
  let t73 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t72) (t48)
  let t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t10) (SymTerm.const 32)
  let t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t56) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t74) (SymTerm.var (Var.param 536 (Width.w64))))
  let t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 472 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t75) (t75))
  let t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t59)) (t10)
  let t78 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t72) (t64)
  let t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t76) (SymTerm.const 128)
  let t80 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t71) (t45)))
  let t81 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t80) (t48)
  let t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t50)) (t51)) (SymTerm.app3 (Fn3.selp) (t52) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t53)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (t54)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (t55))
  let t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t82) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t10))
  let t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t83) (t83))
  let t85 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t80) (t64)
  let t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t84) (SymTerm.const 128)
  let t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t82) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t74) (SymTerm.var (Var.param 136 (Width.w64))))
  let t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t87) (t87))
  let t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t88) (SymTerm.const 128)
  { ntid := 256
    params := [(224, Width.w64), (180, Width.w32), (192, Width.w32), (472, Width.w64), (536, Width.w64), (528, Width.w64), (544, Width.w64), (112, Width.w64), (136, Width.w64), (128, Width.w64), (144, Width.w64), (624, Width.w64), (464, Width.w8), (96, Width.w32), (196, Width.w32), (176, Width.w32), (212, Width.w32), (504, Width.w64), (204, Width.w32)]
    writes := [
  { site := 311
    guard := t8
    addr := t12
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app3 (Fn3.selp) (t13) (t14) (SymTerm.app3 (Fn3.selp) (t16) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t18) (SymTerm.const 128))) (SymTerm.var (Var.sreg (SReg.ctaidY)))), t19, SymTerm.app3 (Fn3.selp) (t13) (t18) (SymTerm.app3 (Fn3.selp) (t16) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t18) (SymTerm.const 128)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t20) (t17)) (t21)) (t10)))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t22), (Var.sreg (SReg.ctaidX), t32), (Var.sreg (SReg.ctaidY), t27)]
    writerThread := SymTerm.app3 (Fn3.selp) (t23) (t34) (SymTerm.app3 (Fn3.selp) (t26) (t36) (SymTerm.app3 (Fn3.selp) (t31) (t34) (t36)))
    writerInst := []
    writerDomain := [t38, t39, SymTerm.app3 (Fn3.selp) (t37) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 0)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t41) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t36) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t41) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t36) (SymTerm.const 3))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 407
    guard := t8
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t12) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app3 (Fn3.selp) (t13) (t14) (SymTerm.app3 (Fn3.selp) (t16) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t14) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t42) (SymTerm.const 128))) (SymTerm.var (Var.sreg (SReg.ctaidY)))), t19, SymTerm.app3 (Fn3.selp) (t13) (t42) (SymTerm.app3 (Fn3.selp) (t16) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t42) (SymTerm.const 128)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t20)) (t17)) (t21)) (t10)))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t22), (Var.sreg (SReg.ctaidX), t32), (Var.sreg (SReg.ctaidY), t27)]
    writerThread := SymTerm.app3 (Fn3.selp) (t23) (t34) (SymTerm.app3 (Fn3.selp) (t26) (t44) (SymTerm.app3 (Fn3.selp) (t31) (t34) (t44)))
    writerInst := []
    writerDomain := [t38, t39, SymTerm.app3 (Fn3.selp) (t37) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 1)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t41) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t41) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t43) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t44) (SymTerm.const 3))) (SymTerm.const 4))) (SymTerm.const 1)] }
  ]
    reads := [
  { site := 10
    guard := t30
    addr := t1
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 18
    guard := t0
    addr := t2
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 105
    guard := t49
    addr := t58
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t51] }) 2
    cells := [] },
  { site := 105
    guard := t49
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t58) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }) 2
    cells := [] },
  { site := 105
    guard := t49
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t58) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t62] }) 2
    cells := [] },
  { site := 105
    guard := t49
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t58) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t63] }) 2
    cells := [] },
  { site := 112
    guard := t65
    addr := t66
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 2
    cells := [] },
  { site := 112
    guard := t65
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t66) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t68] }) 2
    cells := [] },
  { site := 112
    guard := t65
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t66) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t69] }) 2
    cells := [] },
  { site := 112
    guard := t65
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t66) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t70] }) 2
    cells := [] },
  { site := 136
    guard := t73
    addr := t76
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t51] }) 2
    cells := [] },
  { site := 136
    guard := t73
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t76) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }) 2
    cells := [] },
  { site := 136
    guard := t73
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t76) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t62] }) 2
    cells := [] },
  { site := 136
    guard := t73
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t76) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t63] }) 2
    cells := [] },
  { site := 143
    guard := t78
    addr := t79
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 2
    cells := [] },
  { site := 143
    guard := t78
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t79) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t68] }) 2
    cells := [] },
  { site := 143
    guard := t78
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t79) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t69] }) 2
    cells := [] },
  { site := 143
    guard := t78
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t79) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t70] }) 2
    cells := [] },
  { site := 168
    guard := t81
    addr := t84
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t51] }) 2
    cells := [] },
  { site := 168
    guard := t81
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t84) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }) 2
    cells := [] },
  { site := 168
    guard := t81
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t84) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t62] }) 2
    cells := [] },
  { site := 168
    guard := t81
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t84) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t63] }) 2
    cells := [] },
  { site := 175
    guard := t85
    addr := t86
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 2
    cells := [] },
  { site := 175
    guard := t85
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t86) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t68] }) 2
    cells := [] },
  { site := 175
    guard := t85
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t86) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t69] }) 2
    cells := [] },
  { site := 175
    guard := t85
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t86) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t60, SymTerm.var (Var.sreg (SReg.ctaidZ)), t70] }) 2
    cells := [] },
  { site := 197
    guard := t73
    addr := t88
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t51] }) 2
    cells := [] },
  { site := 197
    guard := t73
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t88) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t61] }) 2
    cells := [] },
  { site := 197
    guard := t73
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t88) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t62] }) 2
    cells := [] },
  { site := 197
    guard := t73
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t88) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t63] }) 2
    cells := [] },
  { site := 204
    guard := t78
    addr := t89
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t67] }) 2
    cells := [] },
  { site := 204
    guard := t78
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t89) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t68] }) 2
    cells := [] },
  { site := 204
    guard := t78
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t89) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t69] }) 2
    cells := [] },
  { site := 204
    guard := t78
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t89) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), t77, SymTerm.var (Var.sreg (SReg.ctaidZ)), t70] }) 2
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_2.flash_bwd_dot_do_o_kernel.sm100_f64cc1f00b.Structural
