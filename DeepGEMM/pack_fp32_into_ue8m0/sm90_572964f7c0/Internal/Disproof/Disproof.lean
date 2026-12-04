import DeepGEMM.pack_fp32_into_ue8m0.sm90_572964f7c0.Internal.Structural.Structural

/-! Formal counterexample disproofs for DeepGEMM `pack_fp32_into_ue8m0` (`sm90` / `572964f7c0`):
- **DeepGEMM Issue #490**: 32-bit `mulLo_s32` overflow in `smxx_layout.cuh:257` at
  `SFK = 453, MN = 9523212` (`not_read_events_land_issue490`, proving `¬ summary.ReadEventsLand memSpec`).
- **DeepGEMM Issue #518**: Unaligned 128-bit `ld.global.nc.v4.u32` load on a valid 4-byte-aligned
  FP32 slice `sf = 4100` (`not_vector_aligned_issue518`, proving `¬ VectorAligned16UnalignedHost`).

Re-exported from `Structural.Structural` (pure `ProofCore`, zero `Check`, zero SMT, zero `sorryAx`). -/

namespace DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Disproof

abbrev not_read_events_land_issue490 := @Structural.not_read_events_land_issue490
abbrev not_vector_aligned_issue518 := @Structural.not_vector_aligned_issue518

#print axioms not_read_events_land_issue490
#print axioms not_vector_aligned_issue518

end DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Disproof
