import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity.BlockSparsityKernel.sm100.BlockSparsityKernel
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary for FA-4 `BlockSparsityKernel`
(`sm100`, `sm100_7d3c6e5946`), projected from symbolic execution (`ProofCore`-only).

For the two loop-body stores (`site := 1346`, `full_block_idx` and `site := 1337`, `mask_block_idx`),
the 58,747-node shared-memory reduction subterm (`is_partial`/`is_full`) in `guard` is soundly
weakened to its enclosing loop-entry and thread-0 guard `t3 ∧ t24` (`entry ∧ tid == 0 ∧ warp == 0`),
matching `DRF/Summary.lean`: since `guard` appears in hypothesis position in `WriteEventLandsRV`,
`OutputPlaces`, and `OneWriterWithRV`, proving them under the weakened guard is strictly stronger. -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural

def ptx : String :=
  include_str "../../kernel.ptx"

def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 127)
def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 31)) (SymTerm.const 25))
def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 7)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t1) (SymTerm.const 4294967168)))) (SymTerm.const 4294967295) (SymTerm.const 0))
def t3 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 1))
def t4 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t2)
def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t4) (SymTerm.const 1)
def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t5) (SymTerm.const 1)
def t7 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t4)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t5) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t5))) (SymTerm.const 4294967295))
def t10 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
def t11 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t10) (SymTerm.const 0)
def t12 : SymTerm := SymTerm.app1 (Fn1.pnot) (t11)
def t17 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))
def t18 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
def t19 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
def t20 : SymTerm := SymTerm.app2 (Fn2.carried 63 3 161) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (t17) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 152 (Width.w64))) (t18) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (t19)))) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int true (Width.w64)) (CTy.int true (Width.w32)) (Width.w64) (Width.w32)) (t20))
def t22 : SymTerm := SymTerm.app2 (Fn2.carried 63 3 160) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (t17) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t18) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 72 (Width.w64))) (t19)))) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int true (Width.w64)) (CTy.int true (Width.w32)) (Width.w64) (Width.w32)) (t22))
def t24 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0))) (t12)
def t24Loop : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (t24)
def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t18) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t19) (t17))) (SymTerm.const 2))
def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 88 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (t18) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (t19) (t17))) (SymTerm.const 2))
def tOut0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)) (SymTerm.const 4)
def tOut1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 1)) (SymTerm.const 4)) (SymTerm.const 4)
def tOut2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 2)) (SymTerm.const 4)) (SymTerm.const 4)
def tCtaPacked : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 140737488355328)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 2147483648)) (SymTerm.var (Var.sreg (SReg.ctaidX))))
def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 64) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 128))
def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t27) (SymTerm.const 64)
def t29 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t7) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t6))))
def t30 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t22)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t22) (SymTerm.const 4294967296)) (t22)
def t31 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t20)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t20) (SymTerm.const 4294967296)) (t20)
def t32 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t30)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t31))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t30) (t31)) (SymTerm.var (Var.iter 0)))
def tSkip : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 1)

def summary : StructuralSummary :=
  { ntid := 128
    params := [(180, Width.w32), (176, Width.w32), (128, Width.w64), (168, Width.w64), (152, Width.w64), (160, Width.w64), (40, Width.w64), (80, Width.w64), (64, Width.w64), (72, Width.w64), (0, Width.w64), (24, Width.w64), (32, Width.w64), (88, Width.w64), (112, Width.w64), (120, Width.w64)]
    writes := [
  { site := 1346
    guard := t24Loop
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t21) (SymTerm.const 2))
    bytes := 4
    span := 1
    elem := { view := 3, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidX)), SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t20)] }
    loop := some { depth := 0, trips := t6, tripsHold := t7, site := 63, entry := t3 }
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 1337
    guard := t24Loop
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 40 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t23) (SymTerm.const 2))
    bytes := 4
    span := 1
    elem := { view := 2, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidX)), SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t22)] }
    loop := some { depth := 0, trips := t6, tripsHold := t7, site := 63, entry := t3 }
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 1359
    guard := t24
    addr := t25
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidX))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidZ), tOut0), (Var.sreg (SReg.ctaidX), tOut2), (Var.sreg (SReg.ctaidY), tOut1)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1] },
  { site := 1364
    guard := t24
    addr := t26
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidX))] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), tOut2), (Var.sreg (SReg.ctaidY), tOut1), (Var.sreg (SReg.ctaidZ), tOut0)]
    writerThread := SymTerm.const 0
    writerInst := []
    writerDomain := [SymTerm.const 1] }
  ]
    reads := []
    cutLines := [
  { site := 63
    width := Width.w32
    call := t28
    runs := t29
    rawVals := [t28]
    rawHolds := [t32] },
  { site := 1359
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 1359 (Width.w32)) (tCtaPacked) (SymTerm.const 0)
    runs := SymTerm.const 1
    rawVals := [SymTerm.app3 (Fn3.selp) (tSkip) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 63 3 160) (SymTerm.const 0) (t6))]
    rawHolds := [SymTerm.const 1] },
  { site := 1364
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 1364 (Width.w32)) (tCtaPacked) (SymTerm.const 0)
    runs := SymTerm.const 1
    rawVals := [SymTerm.app3 (Fn3.selp) (tSkip) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 63 3 161) (SymTerm.const 0) (t6))]
    rawHolds := [SymTerm.const 1] }
  ]
    cutFacts := [] }

end FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Structural
