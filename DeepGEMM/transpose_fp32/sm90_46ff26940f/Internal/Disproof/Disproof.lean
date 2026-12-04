import DeepGEMM.transpose_fp32.sm90_46ff26940f.Internal.Structural.Structural

/-! Formal counterexample disproofs for DeepGEMM `transpose_fp32` (`sm90` / `46ff26940f`):
- **DeepGEMM Issue #490**: 32-bit `madLo_s32` overflow in `smxx_layout.cuh:67` at
  `G = 1, MN = 134217732, SFK = 32` (`not_writes_land_issue490`, proving `¬ summary.WritesLand memSpec`).
- **DeepGEMM Issue #518**: Unaligned 128-bit `ld.global.nc.v4.u32` load on a valid 4-byte-aligned
  FP32 slice `sf = 4100` (`not_vector_aligned_issue518`, proving `¬ VectorAligned16`).

Re-exported from `Structural.Structural` (pure `ProofCore`, zero `Check`, zero SMT, zero `sorryAx`). -/

namespace DeepGEMM.transpose_fp32.«46ff26940f».Disproof

abbrev not_writes_land_issue490 := @Structural.not_writes_land_issue490
abbrev not_vector_aligned_issue518 := @Structural.not_vector_aligned_issue518

#print axioms not_writes_land_issue490
#print axioms not_vector_aligned_issue518

end DeepGEMM.transpose_fp32.«46ff26940f».Disproof
