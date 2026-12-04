import Lowered.CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler.sm90.flash_prepare_scheduler
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace FA_3.prepare_varlen_num_blocks_kernel.«8c72912589».Structural

def ptx : String :=
  include_str "../../kernel.ptx"

set_option maxRecDepth 200000 in
def summary : StructuralSummary :=
  let t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
  let t1 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
  let t2 : SymTerm := SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 31) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 992)))
  let t3 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.var (Var.param 64 (Width.w32)))
  let t4 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 31)) (t3))
  let t5 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 4)
  let t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 992)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t1)) (SymTerm.const 31))) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t0))
  let t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)
  let t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t7) (SymTerm.const 3968)
  let t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t7) (SymTerm.const 3968)
  let t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t9) (SymTerm.const 4)) (SymTerm.const 31)) (SymTerm.const 1)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t9) (SymTerm.const 124)) (SymTerm.const 16)) (SymTerm.const 32))
  let t11 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t10) (SymTerm.const 512)
  let t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t9) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t10) (SymTerm.const 5))) (SymTerm.const 124)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t10) (SymTerm.const 31))) (SymTerm.const 4)))
  let t13 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.const 0)
  let t14 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.var (Var.param 64 (Width.w32))))
  let t15 : SymTerm := SymTerm.app1 (Fn1.pnot) (t3)
  let t16 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.const 0)
  { ntid := 512
    params := [(40, Width.w64), (16, Width.w64), (64, Width.w32), (56, Width.w64), (48, Width.w64), (24, Width.w64), (32, Width.w64), (112, Width.w64), (144, Width.w64), (128, Width.w64), (120, Width.w64), (136, Width.w64)]
    writes := [
  { site := 41
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.const 0)))
    addr := SymTerm.var (Var.param 112 (Width.w64))
    bytes := 4
    span := 1
    elem := { view := 4, indices := [] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1] },
  { site := 212
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (SymTerm.const 0)))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (t5)
    bytes := 4
    span := 1
    elem := { view := 3, indices := [t6] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t8)]
    writerThread := t10
    writerInst := []
    writerDomain := [t11, t12] },
  { site := 216
    guard := t4
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (t5)
    bytes := 4
    span := 1
    elem := { view := 0, indices := [t6] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t8)]
    writerThread := t10
    writerInst := []
    writerDomain := [t11, t12] },
  { site := 219
    guard := t4
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (t5)
    bytes := 4
    span := 1
    elem := { view := 1, indices := [t6] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), t8)]
    writerThread := t10
    writerInst := []
    writerDomain := [t11, t12] }
  ]
    reads := [
  { site := 66
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t13) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.const 0)))) (t14)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 56
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (t13)) (t15)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 92
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (SymTerm.const 0)) (t3))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 56 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 111
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t16) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (SymTerm.const 0)))) (t14)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 101
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (t16)) (t15)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] },
  { site := 125
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (SymTerm.const 0))) (t14)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t5)
    bytes := 4
    loop := none
    lift := .memory
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_3.prepare_varlen_num_blocks_kernel.«8c72912589».Structural
