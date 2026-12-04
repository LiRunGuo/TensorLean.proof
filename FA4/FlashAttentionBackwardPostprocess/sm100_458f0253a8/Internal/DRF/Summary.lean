import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess.DSinkReduceKernel.sm100.DSinkReduceKernel
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-`DRF`, zero-SMT Data-Race-Freedom summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.DRF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 32)
private def t1 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.const 0))
private def t2 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def t3 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (t2) (SymTerm.const 0)
private def t4 : SymTerm := SymTerm.app1 (Fn1.pnot) (t3)
private def t5 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t2) (SymTerm.const 2)

def summary : DrfSummary :=
  { ntid := 256
    params := [(48, Width.w64), (8, Width.w32), (24, Width.w64), (40, Width.w64), (0, Width.w64), (16, Width.w64), (64, Width.w64)]
    sync := {
      ntid := 256
      params := [(48, Width.w64), (8, Width.w32), (24, Width.w64), (40, Width.w64), (0, Width.w64), (16, Width.w64), (64, Width.w64)]
      groups := [
      { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
        items := [
          .op 8 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 42 1 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 44 2 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 46 3 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 48 4 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 50 5 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 57 6 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
          .op 67 7 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 69 8 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 71 9 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 73 10 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 75 11 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 78 12 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0)
        ] },
      { threads := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
        items := [
          .op 8 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
          .op 42 1 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 44 2 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 46 3 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 48 4 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 50 5 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 57 6 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
          .op 78 7 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0)
        ] }
      ]
      objects := []
      cutLines := []
      cutFacts := [] }
    sharedAccesses := [
  { id := 0
    site := 56
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (t4)
    addr := t5
    bytes := 4
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 53, loopChain := [], beforeLoops := [], afterLoops := [] } },
  { id := 1
    site := 66
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t0) (SymTerm.const 7))) (t4)
    addr := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t0) (SymTerm.const 2)
    bytes := 4
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 1, doneTopEpoch := 1, topOrder := 61, loopChain := [], beforeLoops := [], afterLoops := [] } },
  { id := 2
    site := 56
    group := 1
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t1) (t3)
    addr := t5
    bytes := 4
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 53, loopChain := [], beforeLoops := [], afterLoops := [] } }
  ]
    globalWrites := [
  { site := 83
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0))) (t4)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 64 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 1))
    bytes := 2
    span := 1
    elem := { view := 0, indices := [SymTerm.var (Var.sreg (SReg.ctaidX))] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.DRF
