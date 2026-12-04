import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.pack_fp32_into_ue8m0.sm90.pack_fp32_into_ue8m0
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Structural

def ptx : String :=
  include_str "../../kernel.ptx"

def t0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 32)
def t2 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)
def t3 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 24 (Width.w32))) (t2)) (SymTerm.const 128)) (SymTerm.const 2)
def t4 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t0) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 32 (Width.w32))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4))) (SymTerm.const 16)))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t1) (t3)))
def t5 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t0)
def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 16)) (t5)
def t7 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t2)
def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t1) (SymTerm.const 16)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 512))
def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 24 (Width.w32))))) (t7)) (SymTerm.const 2))) (t8)
def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 16)) (t5)
def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 128)
def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t1)) (SymTerm.const 4)
def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 128)
def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t11) (t12)) (t13)
def t15 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 32))
def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t3)) (t15)) (SymTerm.const 31)) (SymTerm.const 32))
def t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t16) (SymTerm.const 1)
def t18 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t15) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t16))) (SymTerm.const 4294967295)
def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t11)) (t12)) (t13)
def t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t11)) (t12)) (t13)
def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t11)) (t12)) (t13)
def t22 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t6)
def t23 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 2)
def t24 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t23) (SymTerm.var (Var.param 28 (Width.w32)))))
def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t23) (SymTerm.var (Var.param 24 (Width.w32)))
def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t25)) (t7)) (SymTerm.const 2))) (t8)
def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t22)) (SymTerm.const 4)
def t28 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t23) (SymTerm.const 1)) (SymTerm.var (Var.param 28 (Width.w32)))))
def t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t25) (SymTerm.var (Var.param 24 (Width.w32)))
def t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t29)) (t7)) (SymTerm.const 2))) (t8)
def t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t27)
def t32 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t23) (SymTerm.const 2)) (SymTerm.var (Var.param 28 (Width.w32)))))
def t33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t29) (SymTerm.var (Var.param 24 (Width.w32)))
def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t33)) (t7)) (SymTerm.const 2))) (t8)
def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t27)
def t36 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t23) (SymTerm.const 3)) (SymTerm.var (Var.param 28 (Width.w32)))))
def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t33) (SymTerm.var (Var.param 24 (Width.w32))))) (t7)) (SymTerm.const 2))) (t8)
def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t27)

def summary : StructuralSummary :=
  { ntid := 512
    params := [(32, Width.w32), (24, Width.w32), (28, Width.w32), (0, Width.w64), (8, Width.w64)]
    writes := [
  { site := 184
    guard := t4
    addr := t9
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t10, t14] }
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 184
    guard := t4
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t9) (SymTerm.const 4)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t10, t19] }
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 184
    guard := t4
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t9) (SymTerm.const 8)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t10, t20] }
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 184
    guard := t4
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t9) (SymTerm.const 12)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t10, t21] }
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] }
  ]
    reads := [
  { site := 66
    guard := t24
    addr := t26
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t27, t14] }) 1
    cells := [] },
  { site := 66
    guard := t24
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t26) (SymTerm.const 4)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t27, t19] }) 1
    cells := [] },
  { site := 66
    guard := t24
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t26) (SymTerm.const 8)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t27, t20] }) 1
    cells := [] },
  { site := 66
    guard := t24
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t26) (SymTerm.const 12)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t27, t21] }) 1
    cells := [] },
  { site := 90
    guard := t28
    addr := t30
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t31, t14] }) 1
    cells := [] },
  { site := 90
    guard := t28
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t30) (SymTerm.const 4)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t31, t19] }) 1
    cells := [] },
  { site := 90
    guard := t28
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t30) (SymTerm.const 8)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t31, t20] }) 1
    cells := [] },
  { site := 90
    guard := t28
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t30) (SymTerm.const 12)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t31, t21] }) 1
    cells := [] },
  { site := 114
    guard := t32
    addr := t34
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t35, t14] }) 1
    cells := [] },
  { site := 114
    guard := t32
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t34) (SymTerm.const 4)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t35, t19] }) 1
    cells := [] },
  { site := 114
    guard := t32
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t34) (SymTerm.const 8)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t35, t20] }) 1
    cells := [] },
  { site := 114
    guard := t32
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t34) (SymTerm.const 12)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t35, t21] }) 1
    cells := [] },
  { site := 138
    guard := t36
    addr := t37
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t38, t14] }) 1
    cells := [] },
  { site := 138
    guard := t36
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t37) (SymTerm.const 4)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t38, t19] }) 1
    cells := [] },
  { site := 138
    guard := t36
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t37) (SymTerm.const 8)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t38, t20] }) 1
    cells := [] },
  { site := 138
    guard := t36
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t37) (SymTerm.const 12)
    bytes := 4
    loop := some { depth := 0, trips := t17, tripsHold := t18, site := 59, entry := t4 }
    lift := .elems ({ view := 0, indices := [t38, t21] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Structural
