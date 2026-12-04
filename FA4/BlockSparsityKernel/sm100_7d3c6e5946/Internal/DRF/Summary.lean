import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity.BlockSparsityKernel.sm100.BlockSparsityKernel
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-`DRF`, zero-SMT Data-Race-Freedom summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.DRF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 127)
private def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 31)) (SymTerm.const 25))
private def t2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 7)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t1) (SymTerm.const 4294967168)))) (SymTerm.const 4294967295) (SymTerm.const 0))
private def t3 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 1))
private def t4 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t2)
private def t5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t4) (SymTerm.const 1)
private def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t5) (SymTerm.const 1)
private def t7 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t4)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t5) (SymTerm.const 1)) (SymTerm.const 0))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 1) (t5))) (SymTerm.const 4294967295))
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 32)
private def t9 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t8) (SymTerm.const 0)))
private def t10 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t11 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t10) (SymTerm.const 0)
private def t12 : SymTerm := SymTerm.app1 (Fn1.pnot) (t11)
private def t13 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t9) (t12)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t10) (SymTerm.const 4)
private def t15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t8) (SymTerm.const 3)))) (t12)
private def t16 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t9) (t11)
private def t17 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))
private def t18 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t19 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t20 : SymTerm := SymTerm.app2 (Fn2.carried 63 3 161) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t21 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (t17) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 152 (Width.w64))) (t18) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (t19)))) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int true (Width.w64)) (CTy.int true (Width.w32)) (Width.w64) (Width.w32)) (t20))
private def t22 : SymTerm := SymTerm.app2 (Fn2.carried 63 3 160) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
private def t23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 80 (Width.w64))) (t17) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (t18) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 72 (Width.w64))) (t19)))) (SymTerm.app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int true (Width.w64)) (CTy.int true (Width.w32)) (Width.w64) (Width.w32)) (t22))
private def t24 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0))) (t12)
private def t25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 24 (Width.w64))) (t18) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 32 (Width.w64))) (t19) (t17))) (SymTerm.const 2))
private def t26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 88 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (t18) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (t19) (t17))) (SymTerm.const 2))

def summary : DrfSummary :=
  { ntid := 128
    params := [(180, Width.w32), (176, Width.w32), (128, Width.w64), (168, Width.w64), (152, Width.w64), (160, Width.w64), (40, Width.w64), (80, Width.w64), (64, Width.w64), (72, Width.w64), (0, Width.w64), (24, Width.w64), (32, Width.w64), (88, Width.w64), (112, Width.w64), (120, Width.w64)]
    sync := {
      ntid := 128
      params := [(180, Width.w32), (176, Width.w32), (128, Width.w64), (168, Width.w64), (152, Width.w64), (160, Width.w64), (40, Width.w64), (80, Width.w64), (64, Width.w64), (72, Width.w64), (0, Width.w64), (24, Width.w64), (32, Width.w64), (88, Width.w64), (112, Width.w64), (120, Width.w64)]
      groups := [
      { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
        items := [
          .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 20 1 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .loop 0 63 2 (t3) (t6) (t7) [
            .op 1304 0 (SymTerm.const 1) (SyncOpSym.warpCollective 5 4294967295) (SymTerm.const 0),
            .op 1305 1 (SymTerm.const 1) (SyncOpSym.warpCollective 5 4294967295) (SymTerm.const 0),
            .op 1312 2 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
            .op 1324 3 (SymTerm.const 1) (SyncOpSym.warpCollective 5 4294967295) (SymTerm.const 0),
            .op 1325 4 (SymTerm.const 1) (SyncOpSym.warpCollective 5 4294967295) (SymTerm.const 0)
          ]
        ] },
      { threads := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
        items := [
          .op 17 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 20 1 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .loop 0 63 2 (t3) (t6) (t7) [
            .op 1304 0 (SymTerm.const 1) (SyncOpSym.warpCollective 5 4294967295) (SymTerm.const 0),
            .op 1305 1 (SymTerm.const 1) (SyncOpSym.warpCollective 5 4294967295) (SymTerm.const 0),
            .op 1312 2 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0)
          ]
        ] }
      ]
      objects := []
      cutLines := []
      cutFacts := [] }
    sharedAccesses := [
  { id := 0
    site := 1308
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t13
    addr := t10
    bytes := 1
    parts := 1
    values := []
    iters := [(0, t6)]
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 1303, loopChain := [{ loopId := 63, depth := 0, trips := t6, startSubEpoch := 0, doneSubEpoch := 0, doneIterDelta := 0, doneCond := SymTerm.const 1, totalLoopBars := 1, orderInBody := 1303, beforeInnerLoops := [], afterInnerLoops := [], leadingBarGuard? := none }], beforeLoops := [], afterLoops := [] } },
  { id := 1
    site := 1310
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t13
    addr := t14
    bytes := 1
    parts := 1
    values := []
    iters := [(0, t6)]
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 1305, loopChain := [{ loopId := 63, depth := 0, trips := t6, startSubEpoch := 0, doneSubEpoch := 0, doneIterDelta := 0, doneCond := SymTerm.const 1, totalLoopBars := 1, orderInBody := 1305, beforeInnerLoops := [], afterInnerLoops := [], leadingBarGuard? := none }], beforeLoops := [], afterLoops := [] } },
  { id := 2
    site := 1320
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t15
    addr := t8
    bytes := 1
    parts := 1
    values := []
    iters := [(0, t6)]
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 1313, loopChain := [{ loopId := 63, depth := 0, trips := t6, startSubEpoch := 1, doneSubEpoch := 1, doneIterDelta := 0, doneCond := SymTerm.const 1, totalLoopBars := 1, orderInBody := 1313, beforeInnerLoops := [], afterInnerLoops := [], leadingBarGuard? := none }], beforeLoops := [], afterLoops := [] } },
  { id := 3
    site := 1322
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t15
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t8) (SymTerm.const 4)
    bytes := 1
    parts := 1
    values := []
    iters := [(0, t6)]
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 1315, loopChain := [{ loopId := 63, depth := 0, trips := t6, startSubEpoch := 1, doneSubEpoch := 1, doneIterDelta := 0, doneCond := SymTerm.const 1, totalLoopBars := 1, orderInBody := 1315, beforeInnerLoops := [], afterInnerLoops := [], leadingBarGuard? := none }], beforeLoops := [], afterLoops := [] } },
  { id := 4
    site := 1308
    group := 1
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t16
    addr := t10
    bytes := 1
    parts := 1
    values := []
    iters := [(0, t6)]
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 1303, loopChain := [{ loopId := 63, depth := 0, trips := t6, startSubEpoch := 0, doneSubEpoch := 0, doneIterDelta := 0, doneCond := SymTerm.const 1, totalLoopBars := 1, orderInBody := 1303, beforeInnerLoops := [], afterInnerLoops := [], leadingBarGuard? := none }], beforeLoops := [], afterLoops := [] } },
  { id := 5
    site := 1310
    group := 1
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t16
    addr := t14
    bytes := 1
    parts := 1
    values := []
    iters := [(0, t6)]
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 1305, loopChain := [{ loopId := 63, depth := 0, trips := t6, startSubEpoch := 0, doneSubEpoch := 0, doneIterDelta := 0, doneCond := SymTerm.const 1, totalLoopBars := 1, orderInBody := 1305, beforeInnerLoops := [], afterInnerLoops := [], leadingBarGuard? := none }], beforeLoops := [], afterLoops := [] } }
  ]
    globalWrites := [
  { site := 1346
    guard := SymTerm.const 1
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
    guard := SymTerm.const 1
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
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 1364
    guard := t24
    addr := t26
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.var (Var.sreg (SReg.ctaidZ)), SymTerm.var (Var.sreg (SReg.ctaidY)), SymTerm.var (Var.sreg (SReg.ctaidX))] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.DRF
