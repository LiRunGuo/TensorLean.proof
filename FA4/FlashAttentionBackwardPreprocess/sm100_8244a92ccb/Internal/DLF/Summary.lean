import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_preprocess.FlashAttentionBackwardPreprocess.sm100.FlashAttentionBackwardPreprocess
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.DLF

def ptx : String :=
  include_str "../../kernel.ptx"


def summary : DlfSummary :=
  { ntid := 256
    params := [(8, Width.w32), (136, Width.w64), (168, Width.w64), (160, Width.w64), (0, Width.w64), (24, Width.w64), (32, Width.w64), (40, Width.w64), (48, Width.w64), (72, Width.w64), (80, Width.w64), (88, Width.w64), (96, Width.w64), (128, Width.w64), (120, Width.w64), (216, Width.w64), (248, Width.w64), (240, Width.w64), (176, Width.w64), (200, Width.w64), (208, Width.w64)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
      items := [
        .op 290 0 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 292 1 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 294 2 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 296 3 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 298 4 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 300 5 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 302 6 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 304 7 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 306 8 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 308 9 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 310 10 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 312 11 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 314 12 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 316 13 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 318 14 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 320 15 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 322 16 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 324 17 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 326 18 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 328 19 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 330 20 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 332 21 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 334 22 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 336 23 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 338 24 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 340 25 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 342 26 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 344 27 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 346 28 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 348 29 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 350 30 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 352 31 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0)
      ] }
  ]
    objects := []
    cutLines := []
    cutFacts := [] }

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.DLF
