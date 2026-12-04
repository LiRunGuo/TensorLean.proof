import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel.CuBlocksToBatchKernel.sm100.CuBlocksToBatchKernel
import Reconstruct.StructuralCert

/-! Static, zero-`Check`, zero-SMT structural kernel summary emitted offline from symbolic execution.
Proof checking imports only `ProofCore` (PTX operational semantics, `Spec`, `SymTerm`/
`ValueEval` denotation, and decoupled `Reconstruct.StructuralCert`). -/

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

namespace FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_c7f79fcb39.Structural

def ptx : String :=
  include_str "../../kernel.ptx"

set_option maxRecDepth 200000 in
def summary : StructuralSummary :=
  let t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)) (SymTerm.var (Var.tid))
  let t1 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 24 (Width.w32))) (t0))
  let t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.outIndex 0)) (SymTerm.const 4)
  let t3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w64 }) (t2) (SymTerm.const 512)
  let t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t3) (SymTerm.const 4)
  let t5 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 8 (Width.w32))) (SymTerm.const 2)
  let t6 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (SymTerm.app1 (Fn1.pnot) (t5))
  let t7 : SymTerm := SymTerm.app2 (Fn2.carried 15 3 16) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
  let t8 : SymTerm := SymTerm.app2 (Fn2.carried 15 3 17) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
  let t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t7) (t8)
  let t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t9) (SymTerm.const 31))
  let t11 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 1)
  let t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 0)
  let t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t10) (SymTerm.const 4294967294)
  let t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 140737488355328)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 2147483648)) (SymTerm.var (Var.sreg (SReg.ctaidX))))
  let t15 : SymTerm := SymTerm.app2 (Fn2.tripsOf 15) (t14) (SymTerm.var (Var.tid))
  let t16 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t11)
  let t17 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t8)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t8) (SymTerm.const 4294967296)) (t8)
  let t18 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 2147483648) (t7)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (t7) (SymTerm.const 4294967296)) (t7)
  let t19 : SymTerm := SymTerm.app1 (Fn1.specElem "sz.B" (SpecElemTy.nat)) (SymTerm.const 0)
  let t20 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 128)) (SymTerm.var (Var.tid))
  let t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (t15) (SymTerm.const 1)
  let t22 : SymTerm := SymTerm.app2 (Fn2.carried 15 3 17) (SymTerm.var (Var.tid)) (t21)
  let t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.carried 15 3 16) (SymTerm.var (Var.tid)) (t21)) (t22)
  let t24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t23) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t23) (SymTerm.const 31))
  let t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t24) (SymTerm.const 1)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t23) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t23) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t24) (SymTerm.const 4294967294)))) (SymTerm.const 4294967295) (SymTerm.const 0))
  { ntid := 128
    params := [(24, Width.w32), (8, Width.w32), (0, Width.w64), (16, Width.w64)]
    writes := [
  { site := 36
    guard := t1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 16 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 4))
    bytes := 4
    span := 1
    elem := { view := 0, indices := [SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t0)] }
    loop := none
    atomic := false
    writerCta := [(Var.sreg (SReg.ctaidX), SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (t2) (SymTerm.const 512))]
    writerThread := t4
    writerInst := []
    writerDomain := [SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t4) (SymTerm.const 128), SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.u, width := Width.w64 }) (t3) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t4) (SymTerm.const 4))] }
  ]
    reads := [
  { site := 28
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t12) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t9) (t13))) (SymTerm.const 4294967295) (SymTerm.const 0))) (SymTerm.const 4))) (SymTerm.const 4)
    bytes := 4
    loop := some { depth := 0, trips := t15, tripsHold := SymTerm.const 1, site := 15, entry := t6 }
    lift := .elems ({ view := 0, indices := [SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w32 }) (t9) (t13)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t16)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t16) (SymTerm.app3 (Fn3.selp) (t12) (SymTerm.const 0) (SymTerm.const 1)))] }) 1
    cells := [] }
  ]
    cutLines := [
  { site := 15
    width := Width.w32
    call := t9
    runs := t6
    rawVals := [t9]
    rawHolds := [SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 0) (t17)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t17) (t18))) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (t18) (t19))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t17) (SymTerm.const 0)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (t17) (SymTerm.const 4))))) (t20)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (t18) (t19)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (t20) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t18) (SymTerm.const 1)) (SymTerm.const 4)))))))] },
  { site := 36
    width := Width.w32
    call := SymTerm.app2 (Fn2.cutValue 36 (Width.w32)) (t14) (SymTerm.var (Var.tid))
    runs := t1
    rawVals := [SymTerm.app3 (Fn3.selp) (t5) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (t25) (SymTerm.const 4))) (SymTerm.const 4))) (t0)) (t22) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t25) (SymTerm.const 1)))]
    rawHolds := [SymTerm.const 1] }
  ]
    cutFacts := [] }

end FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_c7f79fcb39.Structural
