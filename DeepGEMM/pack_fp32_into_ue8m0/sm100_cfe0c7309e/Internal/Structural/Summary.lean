import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.pack_fp32_into_ue8m0.sm100.pack_fp32_into_ue8m0
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace DeepGEMM.pack_fp32_into_ue8m0.sm100_cfe0c7309e.Structural

def ptx : String :=
  include_str "../../kernel.ptx"

set_option maxRecDepth 200000 in
def summary : StructuralSummary :=
  let t0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
  let t1 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4)
  let t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 32)
  let t3 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)
  let t4 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t0) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 32 (Width.w32))) (t1)) (SymTerm.const 16)))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t2) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 24 (Width.w32))) (t3)) (SymTerm.const 128)) (SymTerm.const 2))))
  let t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (t0)
  let t6 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t3)
  let t7 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t2)
  let t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 8 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.param 24 (Width.w32))) (t5)) (t6)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t7) (SymTerm.const 4))
  let t9 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t5)
  let t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 128)
  let t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t7) (SymTerm.const 4)
  let t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t10) (t11)
  let t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)
  let t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)
  let t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t14) (SymTerm.const 64)
  let t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t13) (SymTerm.const 512)
  let t17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t14) (SymTerm.const 64)
  let t18 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.const 2)) (SymTerm.const 15)) (SymTerm.const 5)
  let t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t16) (SymTerm.const 4)) (SymTerm.const 31)) (SymTerm.const 0))) (t18)) (SymTerm.const 0)
  let t20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t10)) (t11)
  let t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-4)) (t13)
  let t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.const 512)
  let t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t22) (SymTerm.const 4)) (SymTerm.const 31)) (SymTerm.const 0))) (t18)) (SymTerm.const 0)
  let t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t10)) (t11)
  let t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-8)) (t13)
  let t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.const 512)
  let t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.const 4)) (SymTerm.const 31)) (SymTerm.const 0))) (t18)) (SymTerm.const 0)
  let t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t10)) (t11)
  let t29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-12)) (t13)
  let t30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t29) (SymTerm.const 512)
  let t31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.const 4)) (SymTerm.const 31)) (SymTerm.const 0))) (t18)) (SymTerm.const 0)
  let t32 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t5) (SymTerm.const 2)
  let t33 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t32) (SymTerm.var (Var.param 28 (Width.w32)))))
  let t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (t2) (SymTerm.const 16))
  let t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.var (Var.param 24 (Width.w32)))
  let t36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t35)) (t6)) (SymTerm.const 2))
  let t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 64)
  let t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t0)) (SymTerm.const 4)
  let t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t37) (t38)
  let t40 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 1)) (SymTerm.var (Var.param 28 (Width.w32)))))
  let t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t35) (SymTerm.var (Var.param 24 (Width.w32)))
  let t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t41)) (t6)) (SymTerm.const 2))
  let t43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t37)) (t38)
  let t44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 2)) (SymTerm.var (Var.param 28 (Width.w32)))))
  let t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t41) (SymTerm.var (Var.param 24 (Width.w32)))
  let t46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t45)) (t6)) (SymTerm.const 2))
  let t47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t37)) (t38)
  let t48 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t32) (SymTerm.const 3)) (SymTerm.var (Var.param 28 (Width.w32)))))
  let t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t45) (SymTerm.var (Var.param 24 (Width.w32))))) (t6)) (SymTerm.const 2))
  let t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 3) (t37)) (t38)
  { ntid := 512
    params := [(32, Width.w32), (24, Width.w32), (28, Width.w32), (0, Width.w64), (8, Width.w64)]
    writes := [
  { site := 179
    guard := t4
    addr := t8
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t12] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t13) (SymTerm.const 512)), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t19
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t19) (SymTerm.const 512), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t16) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t19) (SymTerm.const 32))) (SymTerm.const 16)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t19) (SymTerm.const 5))) (SymTerm.const 4))] },
  { site := 179
    guard := t4
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t8) (SymTerm.const 4)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t20] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t21) (SymTerm.const 512)), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t23
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t23) (SymTerm.const 512), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t22) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t23) (SymTerm.const 32))) (SymTerm.const 16)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t23) (SymTerm.const 5))) (SymTerm.const 4))] },
  { site := 179
    guard := t4
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t8) (SymTerm.const 8)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t24] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t25) (SymTerm.const 512)), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t27
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t27) (SymTerm.const 512), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t26) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t27) (SymTerm.const 32))) (SymTerm.const 16)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t27) (SymTerm.const 5))) (SymTerm.const 4))] },
  { site := 179
    guard := t4
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t8) (SymTerm.const 12)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t9, t28] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t29) (SymTerm.const 512)), (Var.sreg (SReg.ctaidY), t15)]
    writerThread := t31
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t31) (SymTerm.const 512), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t30) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t31) (SymTerm.const 32))) (SymTerm.const 16)), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t17) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t31) (SymTerm.const 5))) (SymTerm.const 4))] }
  ]
    reads := [
  { site := 47
    guard := t33
    addr := t36
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t39, t12] }) 1
    cells := [] },
  { site := 47
    guard := t33
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t36) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t39, t20] }) 1
    cells := [] },
  { site := 47
    guard := t33
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t36) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t39, t24] }) 1
    cells := [] },
  { site := 47
    guard := t33
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t36) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t39, t28] }) 1
    cells := [] },
  { site := 75
    guard := t40
    addr := t42
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t43, t12] }) 1
    cells := [] },
  { site := 75
    guard := t40
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t42) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t43, t20] }) 1
    cells := [] },
  { site := 75
    guard := t40
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t42) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t43, t24] }) 1
    cells := [] },
  { site := 75
    guard := t40
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t42) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t43, t28] }) 1
    cells := [] },
  { site := 103
    guard := t44
    addr := t46
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t47, t12] }) 1
    cells := [] },
  { site := 103
    guard := t44
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t46) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t47, t20] }) 1
    cells := [] },
  { site := 103
    guard := t44
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t46) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t47, t24] }) 1
    cells := [] },
  { site := 103
    guard := t44
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t46) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t47, t28] }) 1
    cells := [] },
  { site := 132
    guard := t48
    addr := t49
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t50, t12] }) 1
    cells := [] },
  { site := 132
    guard := t48
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t49) (SymTerm.const 4)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t50, t20] }) 1
    cells := [] },
  { site := 132
    guard := t48
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t49) (SymTerm.const 8)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t50, t24] }) 1
    cells := [] },
  { site := 132
    guard := t48
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t49) (SymTerm.const 12)
    bytes := 4
    loop := none
    lift := .elems ({ view := 0, indices := [t50, t28] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end DeepGEMM.pack_fp32_into_ue8m0.sm100_cfe0c7309e.Structural
