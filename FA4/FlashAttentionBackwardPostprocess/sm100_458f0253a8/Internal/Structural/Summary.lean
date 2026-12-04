import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess.DSinkReduceKernel.sm100.DSinkReduceKernel
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.Structural

def ptx : String :=
  include_str "../../kernel.ptx"

def t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)) (SymTerm.const 0)
def t1 : SymTerm := SymTerm.app1 (Fn1.pnot) (t0)
def t2 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))
def t3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 48 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 2))
def t4 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.var (Var.tid)))
def t5 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (t1)
def t6 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 256)))
def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (t6) (t2)) (SymTerm.const 2))
def t8 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 256))
def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 8 (Width.w32)))) (t8)) (SymTerm.const 255)) (SymTerm.const 256))
def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t9) (SymTerm.const 1)
def t11 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t8) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 256) (t9))) (SymTerm.const 2147483647)
def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.iter 0))) (SymTerm.const 256)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.tid)))
def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (t6) (t2)) (SymTerm.const 2))
def t14 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t4) (t0)

def summary : StructuralSummary :=
  { ntid := 256
    params := [(48, Width.w64), (8, Width.w32), (24, Width.w64), (40, Width.w64), (0, Width.w64), (16, Width.w64), (64, Width.w64)]
    writes := [
  { site := 83
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0))) (t1)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t2) (SymTerm.const 1))
    bytes := 2
    span := 1
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidX))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 2)) (SymTerm.const 2))]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1] }
  ]
    reads := [
  { site := 14
    guard := t1
    addr := t3
    bytes := 2
    loop := none
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidX))] }) 1
    cells := [] },
  { site := 25
    guard := t5
    addr := t7
    bytes := 4
    loop := some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidX)), t12] }) 1
    cells := [] },
  { site := 29
    guard := t5
    addr := t13
    bytes := 4
    loop := some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidX)), t12] }) 1
    cells := [] },
  { site := 14
    guard := t0
    addr := t3
    bytes := 2
    loop := none
    lift := .elems ({ view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidX))] }) 1
    cells := [] },
  { site := 25
    guard := t14
    addr := t7
    bytes := 4
    loop := some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }
    lift := .elems ({ view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidX)), t12] }) 1
    cells := [] },
  { site := 29
    guard := t14
    addr := t13
    bytes := 4
    loop := some { depth := 0, trips := t10, tripsHold := t11, site := 21, entry := t4 }
    lift := .elems ({ view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidX)), t12] }) 1
    cells := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.Structural
