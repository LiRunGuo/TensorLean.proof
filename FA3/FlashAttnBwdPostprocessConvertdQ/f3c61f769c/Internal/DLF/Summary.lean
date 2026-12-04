import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.DLF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 4)
private def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (t0)
private def t2 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (SymTerm.const 0)) (SymTerm.var (Var.param 48 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t1) (SymTerm.const 4))) (SymTerm.app1 (Fn1.initCell (Width.w32)) (t1)))
private def t3 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 80)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 104 (Width.w64))) (SymTerm.const 0)) (t2) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 104 (Width.w64))) (t0))))
private def t4 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t3) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 96 (Width.w64))) (SymTerm.const 0)))
private def t5 : SymTerm := SymTerm.app3 (Fn3.selp) (t4) (SymTerm.const 1) (SymTerm.const 0)

def summary : DlfSummary :=
  { ntid := 256
    params := [(96, Width.w64), (104, Width.w64), (48, Width.w32), (0, Width.w64), (24, Width.w64), (32, Width.w64), (52, Width.w32), (40, Width.w64), (72, Width.w64), (80, Width.w64), (64, Width.w64)]
    groups := [
    { threads := [0]
      items := [
        .op 62 1 (t4) (SyncOpSym.mbarArrive 61440 (SymTerm.const 1) (SymTerm.const 40960)) (SymTerm.const 0),
        .op 63 2 (t4) (SyncOpSym.tmaLoad 61440 (SymTerm.const 40960)) (SymTerm.const 0),
        .op 64 3 (t4) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 69 4 (t4) (SyncOpSym.mbarWaitParity 61440 (SymTerm.const 0)) (SymTerm.const 0),
        .op 255 5 (t4) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0)
      ] },
    { threads := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
      items := [
        .op 64 0 (t4) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 69 1 (t4) (SyncOpSym.mbarWaitParity 61440 (SymTerm.const 0)) (SymTerm.const 0),
        .op 255 2 (t4) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0)
      ] }
  ]
    objects := [
    { objId := 307200, need := SymTerm.const 40961, phases := t5, symmetric := false },
    { objId := 317, need := SymTerm.const 1, phases := t5, symmetric := false }
  ]
    cutLines := []
    cutFacts := [] }

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.DLF
