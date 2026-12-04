import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_hdim128_bf16_sm80.sm90.flash_bwd_hdim128_bf16_sm80
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace FA_2.flash_bwd_dot_do_o_kernel.«0fe11858d3».Structural

def ptx : String :=
  include_str "../../kernel.ptx"

set_option maxRecDepth 200000 in
def summary : StructuralSummary :=
  let t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0)
  let t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 1)) (SymTerm.const 4))
  let t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4))
  let t3 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t2)
  let t4 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t1)) (t3))
  let t5 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6)
  let t6 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (t4) (t5))
  let t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7)
  let t8 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t7) (SymTerm.const 0)))
  let t9 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)
  let t10 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t9)
  let t11 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.const 4294967295) (t3)
  let t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.const 4294967295)
  let t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 624 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t10) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.var (Var.sreg (SReg.ctaidZ)))) (SymTerm.var (Var.param 196 (Width.w32)))) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.const 7)) (SymTerm.var (Var.param 212 (Width.w32)))) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t12) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 196 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidY)))) (t11)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 7))))) (t5)))) (SymTerm.const 2))
  let t14 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 464 (Width.w8))) (SymTerm.const 0)
  let t15 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
  let t16 : SymTerm := SymTerm.app1 (Fn1.pnot) (t14)
  let t17 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (t12)) (t0)
  let t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 64)
  let t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t18) (t10)
  let t20 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
  let t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)) (SymTerm.const 4)
  let t22 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t14) (t0)
  let t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 4)
  let t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.const 256)
  let t25 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (t0)
  let t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4)
  let t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 512)) (t23)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 512))
  let t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.const 256)
  let t29 : SymTerm := SymTerm.app1 (Fn1.pnot) (t0)
  let t30 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t14) (t29)
  let t31 : SymTerm := SymTerm.app3 (Fn3.selp) (t22) (t24) (SymTerm.app3 (Fn3.selp) (t25) (t28) (SymTerm.app3 (Fn3.selp) (t30) (t24) (t28)))
  let t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.const 256)
  let t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t32) (SymTerm.const 2)) (SymTerm.const 31)) (SymTerm.const 3))) (SymTerm.const 0)
  let t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.const 256)
  let t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 2)) (SymTerm.const 31)) (SymTerm.const 3))) (SymTerm.const 0)
  let t36 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t22) (t30)
  let t37 : SymTerm := SymTerm.app3 (Fn3.selp) (t36) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 256)) (SymTerm.const 1)
  let t38 : SymTerm := SymTerm.app3 (Fn3.selp) (t36) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t32) (SymTerm.const 4)) (SymTerm.const 0)) (SymTerm.const 1)
  let t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t32) (SymTerm.const 128)) (SymTerm.const 2)
  let t40 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t25) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (t29))
  let t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t18)
  let t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t41) (t10)
  let t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.const 128)
  let t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t43) (SymTerm.const 2)) (SymTerm.const 31)) (SymTerm.const 3))) (SymTerm.const 0)
  let t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 29))
  let t46 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t45) (SymTerm.const 3)
  let t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t4) (t5)
  let t48 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t46) (t47)))
  let t49 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t45) (SymTerm.const 536870904))) (SymTerm.const 3)
  let t50 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t49)
  let t51 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t50)) (SymTerm.var (Var.param 192 (Width.w32))))
  let t52 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t48) (t51)
  let t53 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t5)
  let t54 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
  let t55 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t11)
  let t56 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
  let t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (t53)) (t50)) (SymTerm.app3 (Fn3.selp) (t12) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 528 (Width.w64))) (t54)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (t55)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 544 (Width.w64))) (t56))
  let t58 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t46)
  let t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 472 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t57) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 536 (Width.w64))) (t58))) (SymTerm.const 1))
  let t60 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t9)
  let t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t18) (t60)
  let t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t7)) (SymTerm.const 8)
  let t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t62)
  let t64 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t49) (SymTerm.const 64)) (SymTerm.var (Var.param 192 (Width.w32))))
  let t65 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t48) (t64)
  let t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t59) (SymTerm.const 128)
  let t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t62)
  let t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 68) (t62)
  let t69 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t58)
  let t70 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t69) (SymTerm.const 32)) (t47)))
  let t71 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t70) (t51)
  let t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t58) (SymTerm.const 32)
  let t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 472 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t57) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t72) (SymTerm.var (Var.param 536 (Width.w64))))) (SymTerm.const 1))
  let t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t41) (t60)
  let t75 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t70) (t64)
  let t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t73) (SymTerm.const 128)
  let t77 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t69) (t47)))
  let t78 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t77) (t51)
  let t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t53)) (t50)) (SymTerm.app3 (Fn3.selp) (t12) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (t54)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t55)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (t56))
  let t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t79) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t58))) (SymTerm.const 1))
  let t81 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t77) (t64)
  let t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t80) (SymTerm.const 128)
  let t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t79) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t72) (SymTerm.var (Var.param 136 (Width.w64))))) (SymTerm.const 1))
  let t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t83) (SymTerm.const 128)
  { ntid := 256
    params := [(224, Width.w64), (180, Width.w32), (192, Width.w32), (472, Width.w64), (536, Width.w64), (528, Width.w64), (544, Width.w64), (112, Width.w64), (136, Width.w64), (128, Width.w64), (144, Width.w64), (624, Width.w64), (464, Width.w8), (96, Width.w32), (196, Width.w32), (176, Width.w32), (212, Width.w32), (504, Width.w64), (204, Width.w32)]
    writes := [
  { site := 315
    guard := t8
    addr := t13
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app3 (Fn3.selp) (t14) (t15) (SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.const 128))) (t15)), t20, SymTerm.app3 (Fn3.selp) (t14) (t19) (SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.const 128)) (t19))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t21), (Var.sreg (SReg.ctaidX), t31), (Var.sreg (SReg.ctaidY), t26)]
    writerThread := SymTerm.app3 (Fn3.selp) (t22) (t33) (SymTerm.app3 (Fn3.selp) (t25) (t35) (SymTerm.app3 (Fn3.selp) (t30) (t33) (t35)))
    writerInst := []
    writerDomain := [t37, t38, SymTerm.app3 (Fn3.selp) (t36) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t39) (SymTerm.const 0)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t40) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t35) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t40) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t34) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t35) (SymTerm.const 3))) (SymTerm.const 4))) (SymTerm.const 1)] },
  { site := 414
    guard := t8
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t13) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app3 (Fn3.selp) (t14) (t15) (SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t42) (SymTerm.const 128))) (t15)), t20, SymTerm.app3 (Fn3.selp) (t14) (t42) (SymTerm.app3 (Fn3.selp) (t17) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t42) (SymTerm.const 128)) (t42))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t21), (Var.sreg (SReg.ctaidX), t31), (Var.sreg (SReg.ctaidY), t26)]
    writerThread := SymTerm.app3 (Fn3.selp) (t22) (t33) (SymTerm.app3 (Fn3.selp) (t25) (t44) (SymTerm.app3 (Fn3.selp) (t30) (t33) (t44)))
    writerInst := []
    writerDomain := [t37, t38, SymTerm.app3 (Fn3.selp) (t36) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t39) (SymTerm.const 1)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t40) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 256)) (SymTerm.const 1), SymTerm.app3 (Fn3.selp) (t40) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t43) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t44) (SymTerm.const 3))) (SymTerm.const 4))) (SymTerm.const 1)] }
  ]
    reads := [
  { site := 12
    guard := t29
    addr := t2
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 18
    guard := t29
    addr := t1
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 111
    guard := t52
    addr := t59
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t15, t61, t20, t62] }) 4
    cells := [] },
  { site := 111
    guard := t52
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t59) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t15, t61, t20, t63] }) 4
    cells := [] },
  { site := 118
    guard := t65
    addr := t66
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t15, t61, t20, t67] }) 4
    cells := [] },
  { site := 118
    guard := t65
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t66) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t15, t61, t20, t68] }) 4
    cells := [] },
  { site := 139
    guard := t71
    addr := t73
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t15, t74, t20, t62] }) 4
    cells := [] },
  { site := 139
    guard := t71
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t73) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t15, t74, t20, t63] }) 4
    cells := [] },
  { site := 145
    guard := t75
    addr := t76
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t15, t74, t20, t67] }) 4
    cells := [] },
  { site := 145
    guard := t75
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t76) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t15, t74, t20, t68] }) 4
    cells := [] },
  { site := 170
    guard := t78
    addr := t80
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t15, t61, t20, t62] }) 4
    cells := [] },
  { site := 170
    guard := t78
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t80) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t15, t61, t20, t63] }) 4
    cells := [] },
  { site := 177
    guard := t81
    addr := t82
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t15, t61, t20, t67] }) 4
    cells := [] },
  { site := 177
    guard := t81
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t82) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t15, t61, t20, t68] }) 4
    cells := [] },
  { site := 195
    guard := t71
    addr := t83
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t15, t74, t20, t62] }) 4
    cells := [] },
  { site := 195
    guard := t71
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t83) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t15, t74, t20, t63] }) 4
    cells := [] },
  { site := 201
    guard := t75
    addr := t84
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t15, t74, t20, t67] }) 4
    cells := [] },
  { site := 201
    guard := t75
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t84) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t15, t74, t20, t68] }) 4
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_2.flash_bwd_dot_do_o_kernel.«0fe11858d3».Structural
