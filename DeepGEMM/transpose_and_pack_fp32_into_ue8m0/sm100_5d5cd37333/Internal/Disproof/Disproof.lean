import DeepGEMM.transpose_and_pack_fp32_into_ue8m0.sm100_5d5cd37333.Internal.Structural.Structural

/-! Formal counterexample disproof for DeepGEMM `transpose_and_pack_fp32_into_ue8m0` (`sm100_5d5cd37333`):
- **DeepGEMM Issue #518**: Unaligned 128-bit `ld.global.nc.v4.u32` load on a valid 4-byte-aligned
  FP32 slice `sf = 4100` (`not_vector_aligned_issue518`, proving `¬ VectorAligned16UnalignedHost`).
  (Note: Issue #490 does not affect `transpose_and_pack_fp32_into_ue8m0` because its index arithmetic
  uses 64-bit `math::align<uint64_t>`, as unconditionally verified in `Structural.Structural`.)

Re-exported from `Structural.Structural` (pure `ProofCore`, zero `Check`, zero SMT, zero `sorryAx`). -/

namespace DeepGEMM.transpose_and_pack_fp32_into_ue8m0.sm100_5d5cd37333.Disproof

abbrev not_vector_aligned_issue518 := @Structural.not_vector_aligned_issue518

#print axioms not_vector_aligned_issue518

end DeepGEMM.transpose_and_pack_fp32_into_ue8m0.sm100_5d5cd37333.Disproof
