import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.transpose_fp32.sm100.transpose_fp32
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace DeepGEMM.transpose_fp32.sm100_ef090e4942.Structural

def ptx : String :=
  include_str "../../kernel.ptx"

set_option maxRecDepth 200000 in
def summary : StructuralSummary :=
  let t0 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6)
  let t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 16 (Width.w32))) (t0)) (SymTerm.const 64)
  let t2 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t1) (SymTerm.const 5)
  let t3 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (t2))
  let t4 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 7)
  let t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 16 (Width.w32))) (SymTerm.const 3)) (SymTerm.const 4294967292)
  let t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t4) (t5))
  let t7 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.var (Var.tid))
  let t8 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t1)
  let t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t7) (t8)
  let t10 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t9)
  let t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 32)
  let t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t10)) (t11)
  let t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 64)
  let t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 512)
  let t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t14) (t2)))
  let t16 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t14)
  let t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t16) (t8)
  let t18 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t17)
  let t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t18))
  let t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1024)
  let t21 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t15) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t20) (t2)))
  let t22 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t20)
  let t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t22) (t8)
  let t24 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t23)
  let t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t24))
  let t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1536)
  let t27 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t26)
  let t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t27) (t8)
  let t29 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t28)
  let t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t29))
  let t31 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t1) (SymTerm.const 3)))
  let t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t4) (SymTerm.var (Var.param 16 (Width.w32)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 8192)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))
  let t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 2048)
  let t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)
  let t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t33) (t34)
  let t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t33)) (t34)
  let t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t33)) (t34)
  let t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t33)) (t34)
  { ntid := 512
    params := [(16, Width.w32), (0, Width.w64), (8, Width.w64)]
    writes := [
  { site := 58
    guard := t3
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t5) (t10) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t7) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t9) (t8)))))) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w16 }) (t7) (t8)))) (t13), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t12) (SymTerm.const 32)] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 77
    guard := t15
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t5) (t18) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t16) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t17) (t8)))))) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t19) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t13) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w16 }) (t16) (t8)))), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t19) (SymTerm.const 32)] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 96
    guard := t21
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t5) (t24) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t23) (t8)))))) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t25) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t13) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w16 }) (t22) (t8)))), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t25) (SymTerm.const 32)] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 115
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t21) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t26) (t2)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t5) (t29) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t27) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t28) (t8)))))) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t30) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t13) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w16 }) (t27) (t8)))), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t30) (SymTerm.const 32)] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] }
  ]
    reads := [
  { site := 26
    guard := t31
    addr := t32
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t35) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t35) (SymTerm.const 32)] }) 1
    cells := [] },
  { site := 26
    guard := t31
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t32) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.const 32)] }) 1
    cells := [] },
  { site := 26
    guard := t31
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t32) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t37) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t37) (SymTerm.const 32)] }) 1
    cells := [] },
  { site := 26
    guard := t31
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t32) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t38) (SymTerm.const 32), SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t38) (SymTerm.const 32)] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end DeepGEMM.transpose_fp32.sm100_ef090e4942.Structural
