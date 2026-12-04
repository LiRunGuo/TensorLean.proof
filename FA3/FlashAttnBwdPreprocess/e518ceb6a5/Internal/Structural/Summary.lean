import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace FA_3.FlashAttnBwdPreprocess.e518ceb6a5.Structural

def ptx : String :=
  include_str "../../kernel.ptx"

set_option maxRecDepth 200000 in
def summary : StructuralSummary :=
  let t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 28))
  let t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.const 4294967280))
  let t2 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 0))
  let t3 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
  let t4 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6)
  let t5 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t4)
  let t6 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
  let t7 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 4)
  let t8 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t7)
  let t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 104 (Width.w64))) (t3)) (t5)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (t6))) (t8)) (SymTerm.const 2))
  let t10 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
  let t11 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
  let t12 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))
  let t13 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))
  let t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t13) (SymTerm.const 64)
  let t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t12) (t14)
  let t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)) (SymTerm.const 4)
  let t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4)
  let t18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 4)
  let t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t18) (SymTerm.const 256)
  let t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t18) (SymTerm.const 256)
  let t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t20) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 4))) (SymTerm.const 0)
  let t22 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.const 256)
  let t23 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t20) (SymTerm.const 4)) (SymTerm.const 0)
  let t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t20) (SymTerm.const 64)) (SymTerm.const 4)
  let t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 16) (t12)) (t14)
  let t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t12)) (t14)
  let t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 48) (t12)) (t14)
  let t28 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 63)
  let t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.const 63)
  let t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t5) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.tid)))
  let t31 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.tid))
  let t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t14) (t31)
  let t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t20) (SymTerm.const 4)
  let t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 13)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 192 (Width.w64))) (t3))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 200 (Width.w64))) (t6))) (SymTerm.const 2))
  let t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t13) (SymTerm.const 8192)
  let t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t31) (SymTerm.const 4)
  let t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t35) (t36)
  let t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 2)) (SymTerm.const (-4))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 512))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 3)) (SymTerm.const 4))
  let t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 32768)
  let t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t38) (SymTerm.const 32768)
  let t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 16)
  let t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t35)) (t36)
  let t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 8)
  let t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t43) (SymTerm.const 16)
  let t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t34) (SymTerm.const 4096)
  let t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1024) (t35)) (t36)
  let t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 4096)
  let t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.const 16)
  let t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1026) (t35)) (t36)
  let t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 4104)
  let t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t50) (SymTerm.const 16)
  let t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t34) (SymTerm.const 8192)
  let t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2048) (t35)) (t36)
  let t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 8192)
  let t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.const 16)
  let t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2050) (t35)) (t36)
  let t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 8200)
  let t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t57) (SymTerm.const 16)
  let t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t34) (SymTerm.const 12288)
  let t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3072) (t35)) (t36)
  let t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 12288)
  let t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.const 16)
  let t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3074) (t35)) (t36)
  let t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 12296)
  let t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t64) (SymTerm.const 16)
  let t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t34) (SymTerm.const 16384)
  let t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4096) (t35)) (t36)
  let t68 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 16384)
  let t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.const 16)
  let t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4098) (t35)) (t36)
  let t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 16392)
  let t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t71) (SymTerm.const 16)
  let t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t34) (SymTerm.const 20480)
  let t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 5120) (t35)) (t36)
  let t75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 20480)
  let t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t75) (SymTerm.const 16)
  let t77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 5122) (t35)) (t36)
  let t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 20488)
  let t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t78) (SymTerm.const 16)
  let t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t34) (SymTerm.const 24576)
  let t81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 6144) (t35)) (t36)
  let t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 24576)
  let t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t82) (SymTerm.const 16)
  let t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 6146) (t35)) (t36)
  let t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 24584)
  let t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t85) (SymTerm.const 16)
  let t87 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t34) (SymTerm.const 28672)
  let t88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 7168) (t35)) (t36)
  let t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 28672)
  let t90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t89) (SymTerm.const 16)
  let t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 7170) (t35)) (t36)
  let t92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.const 28680)
  let t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t92) (SymTerm.const 16)
  let t94 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 208 (Width.w32)))
  let t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (t4)
  let t96 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t1) (SymTerm.const 3)
  let t97 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t7) (t95)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t96) (SymTerm.var (Var.param 12 (Width.w32))))
  let t98 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t96)
  let t99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t3)) (t98)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t6))
  let t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 64)) (t8)
  let t101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t100) (SymTerm.var (Var.param 24 (Width.w64))))) (SymTerm.const 1))
  let t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))) (SymTerm.const 8)
  let t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t102)
  let t104 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t8)
  let t105 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t98)) (SymTerm.var (Var.param 12 (Width.w32)))
  let t106 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t104) (SymTerm.const 16)) (t95)) (t105)
  let t107 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (SymTerm.const 16)
  let t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t107) (SymTerm.var (Var.param 24 (Width.w64))))) (SymTerm.const 1))
  let t109 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t104) (SymTerm.const 32)) (t95)) (t105)
  let t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (SymTerm.const 32)
  let t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t110) (SymTerm.var (Var.param 24 (Width.w64))))) (SymTerm.const 1))
  let t112 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t7) (SymTerm.const 48)) (t95)) (t105)
  let t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t100) (SymTerm.const 48)
  let t114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t99) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t113) (SymTerm.var (Var.param 24 (Width.w64))))) (SymTerm.const 1))
  let t115 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t3)) (t98)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 72 (Width.w64))) (t6))
  let t116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t115) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t100) (SymTerm.var (Var.param 56 (Width.w64))))) (SymTerm.const 1))
  let t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t115) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t107) (SymTerm.var (Var.param 56 (Width.w64))))) (SymTerm.const 1))
  let t118 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t115) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t110) (SymTerm.var (Var.param 56 (Width.w64))))) (SymTerm.const 1))
  let t119 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t115) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t113) (SymTerm.var (Var.param 56 (Width.w64))))) (SymTerm.const 1))
  { ntid := 256
    params := [(8, Width.w32), (120, Width.w64), (128, Width.w64), (136, Width.w64), (12, Width.w32), (0, Width.w64), (32, Width.w64), (40, Width.w64), (24, Width.w64), (48, Width.w64), (64, Width.w64), (72, Width.w64), (56, Width.w64), (80, Width.w64), (104, Width.w64), (112, Width.w64), (144, Width.w64), (152, Width.w64), (160, Width.w64), (168, Width.w64), (192, Width.w64), (200, Width.w64), (216, Width.w64), (208, Width.w32), (16, Width.w32), (224, Width.w64), (20, Width.w32), (176, Width.w32), (180, Width.w32), (184, Width.w32), (232, Width.w64)]
    writes := [
  { site := 436
    guard := t2
    addr := t9
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t10, t11, t15] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidY), t16), (Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t19)]
    writerThread := t21
    writerInst := []
    writerDomain := [t22, t23, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.const 0)] },
  { site := 438
    guard := t2
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t9) (SymTerm.const 64)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t10, t11, t25] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidY), t16), (Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t19)]
    writerThread := t21
    writerInst := []
    writerDomain := [t22, t23, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.const 1)] },
  { site := 440
    guard := t2
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t9) (SymTerm.const 128)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t10, t11, t26] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidY), t16), (Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t19)]
    writerThread := t21
    writerInst := []
    writerDomain := [t22, t23, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.const 2)] },
  { site := 442
    guard := t2
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t9) (SymTerm.const 192)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t10, t11, t27] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidY), t16), (Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t19)]
    writerThread := t21
    writerInst := []
    writerDomain := [t22, t23, SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t24) (SymTerm.const 3)] },
  { site := 470
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t28) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t29) (t4)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t29) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t29) (SymTerm.const 31)) (SymTerm.const 26))) (SymTerm.const 4294967232)) (t29)))))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t30) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 152 (Width.w64))) (t3))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (t6))) (SymTerm.const 2))
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t10, t11, t32] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t19), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t33
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t20) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t33) (SymTerm.const 4))] },
  { site := 487
    guard := SymTerm.const 1
    addr := t34
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t37) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t37) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t41
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t40) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t41) (SymTerm.const 16))] },
  { site := 487
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t34) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t42) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t42) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t44
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t43) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t44) (SymTerm.const 16))] },
  { site := 488
    guard := SymTerm.const 1
    addr := t45
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t46) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t46) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t48
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t47) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t48) (SymTerm.const 16))] },
  { site := 488
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t45) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t49) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t49) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t51
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t51) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t50) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t51) (SymTerm.const 16))] },
  { site := 489
    guard := SymTerm.const 1
    addr := t52
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t53) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t53) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t55
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t55) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t54) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t55) (SymTerm.const 16))] },
  { site := 489
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t52) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t56) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t56) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t58
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t57) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t58) (SymTerm.const 16))] },
  { site := 490
    guard := SymTerm.const 1
    addr := t59
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t60) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t60) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t62
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t62) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t61) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t62) (SymTerm.const 16))] },
  { site := 490
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t59) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t63) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t63) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t65
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t65) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t64) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t65) (SymTerm.const 16))] },
  { site := 491
    guard := SymTerm.const 1
    addr := t66
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t67) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t67) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t69
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t69) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t68) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t69) (SymTerm.const 16))] },
  { site := 491
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t66) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t70) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t70) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t72
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t72) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t71) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t72) (SymTerm.const 16))] },
  { site := 492
    guard := SymTerm.const 1
    addr := t73
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t74) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t74) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t76
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t76) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t75) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t76) (SymTerm.const 16))] },
  { site := 492
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t73) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t77) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t77) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t79
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t79) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t78) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t79) (SymTerm.const 16))] },
  { site := 493
    guard := SymTerm.const 1
    addr := t80
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t81) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t81) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t83
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t83) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t82) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t83) (SymTerm.const 16))] },
  { site := 493
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t80) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t84) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t84) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t86
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t86) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t85) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t86) (SymTerm.const 16))] },
  { site := 494
    guard := SymTerm.const 1
    addr := t87
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t88) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t88) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t90
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t89) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t90) (SymTerm.const 16))] },
  { site := 494
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t87) (SymTerm.const 8)
    bytes := 8
    span := 2
    elem := { view := 2, indices := [t10, t11, SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t91) (SymTerm.const 128), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t91) (SymTerm.const 128)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t17), (Var.sreg (SReg.ctaidX), t39), (Var.sreg (SReg.ctaidY), t16)]
    writerThread := t93
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t93) (SymTerm.const 256), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t92) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t93) (SymTerm.const 16))] },
  { site := 510
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.const 0)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 216 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 208 (Width.w32))) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t6))) (SymTerm.var (Var.param 16 (Width.w32))) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t3))) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 3, indices := [SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t13) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t10) (t94)), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t10) (t94), t11] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), t16), (Var.sreg (SReg.ctaidX), t17), (Var.sreg (SReg.ctaidY), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t18) (SymTerm.const 4))]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1] }
  ]
    reads := [
  { site := 37
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t28) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (t95)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t30) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (t3))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (t6))) (SymTerm.const 2))
    bytes := 4
    loop := none
    lift := .elems ({ view := 2, indices := [t10, t11, t32] }) 1
    cells := [] },
  { site := 69
    guard := t97
    addr := t101
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t10, t15, t11, t102] }) 4
    cells := [] },
  { site := 69
    guard := t97
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t101) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t10, t15, t11, t103] }) 4
    cells := [] },
  { site := 89
    guard := t106
    addr := t108
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t10, t25, t11, t102] }) 4
    cells := [] },
  { site := 89
    guard := t106
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t108) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t10, t25, t11, t103] }) 4
    cells := [] },
  { site := 108
    guard := t109
    addr := t111
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t10, t26, t11, t102] }) 4
    cells := [] },
  { site := 108
    guard := t109
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t111) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t10, t26, t11, t103] }) 4
    cells := [] },
  { site := 125
    guard := t112
    addr := t114
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t10, t27, t11, t102] }) 4
    cells := [] },
  { site := 125
    guard := t112
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t114) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 0, indices := [t10, t27, t11, t103] }) 4
    cells := [] },
  { site := 143
    guard := t97
    addr := t116
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t10, t15, t11, t102] }) 4
    cells := [] },
  { site := 143
    guard := t97
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t116) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t10, t15, t11, t103] }) 4
    cells := [] },
  { site := 156
    guard := t106
    addr := t117
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t10, t25, t11, t102] }) 4
    cells := [] },
  { site := 156
    guard := t106
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t117) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t10, t25, t11, t103] }) 4
    cells := [] },
  { site := 171
    guard := t109
    addr := t118
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t10, t26, t11, t102] }) 4
    cells := [] },
  { site := 171
    guard := t109
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t118) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t10, t26, t11, t103] }) 4
    cells := [] },
  { site := 184
    guard := t112
    addr := t119
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t10, t27, t11, t102] }) 4
    cells := [] },
  { site := 184
    guard := t112
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t119) (SymTerm.const 8)
    bytes := 8
    loop := none
    lift := .elems ({ view := 1, indices := [t10, t27, t11, t103] }) 4
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_3.FlashAttnBwdPreprocess.e518ceb6a5.Structural
