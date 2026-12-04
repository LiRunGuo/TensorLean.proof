import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess.FlashAttentionBackwardPostprocess.sm100.FlashAttentionBackwardPostprocess
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_13e7177d96.DLF

def ptx : String :=
  include_str "../../kernel.ptx"


def summary : DlfSummary :=
  { ntid := 128
    params := [(0, Width.w64), (24, Width.w64), (32, Width.w64), (52, Width.w32), (60, Width.w32), (40, Width.w64), (72, Width.w64), (64, Width.w64), (80, Width.w64)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
      items := [
        .op 11 0 (SymTerm.const 1) (SyncOpSym.warpCollective 0 4294967295) (SymTerm.const 0),
        .op 338 1 (SymTerm.const 1) (SyncOpSym.barSync 8 (some 128)) (SymTerm.const 0),
        .op 339 2 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0)
      ] }
  ]
    objects := []
    cutLines := []
    cutFacts := [] }

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_13e7177d96.DLF
