import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 1 (site 165): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 10, lifted cells: 0
- Kernel steps: 14, Spec steps: 16, Join steps: 1
- Replay plan: 5 obligations, 5 condRules, 5 kernel stages, 0 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_b63bafea99.Functional.Write1_Site165
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (iter_0 tid p_16 given_input_mVirtualBatchIdx ctaidZ ctaidX ctaidY p_8 given_input_mNumSplits nctaidX nctaidY nctaidZ ntidX p_0 : ℤ)
    (e_sz_B : ℤ)
    (e_sz_m : ℤ)
    (e_input_seqlen : List ℤ → ℤ)
    (e_input_mVirtualBatchIdx : List ℤ → ℤ)
    (e_sz_tile : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_165 : ℤ → ℤ → ℤ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_m_nonneg : (0 : ℤ) ≤ e_sz_m
  h_e_input_seqlen_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen xs
  h_e_sz_tile_nonneg : (0 : ℤ) ≤ e_sz_tile
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (1024 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (18446744073709551616 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (18446744073709551616 : ℤ)
  h_guard_0 : (¬ ((toSigned .w32 (p_8)) < (2 : ℤ)))
  h_guard_1 : (¬ ((toSigned .w32 (((p_8 - (1 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (((((BitVec.ofNat 32 ((((iter_0 * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))))))
  h_guard_2 : ((1 : ℤ) ≤ (toSigned .w64 (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)))))
  h_guard_3 : ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))
  h_guard_4 : ((toSigned .w64 ((((1 : ℤ) + ((1 : ℤ) * (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))
  h_guard_5 : ((0 : ℤ) ≤ iter_0)
  h_guard_6 : (iter_0 < (((((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ (((toSigned .w32 ((((BitVec.ofNat 32 ((((iter_0 * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_1 : ((((toSigned .w32 ((((BitVec.ofNat 32 ((((iter_0 * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ)) < (e_sz_B + (1 : ℤ)))
  h_assert_0 : ((0 : ℤ) ≤ (cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + tid))))
  h_assert_1 : ((cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + tid))) < (4294967296 : ℤ))
  h_assert_2 : ((¬ ((¬ ((toSigned .w32 (p_8)) < (2 : ℤ))) ∧ ((((((1 : ℤ) ≤ (toSigned .w64 (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) + ((1 : ℤ) * (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < (((((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∧ (¬ ((toSigned .w32 (((p_8 + (-1 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (((((BitVec.ofNat 32 (((((iter_0 * (1 : ℤ)) * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))))))))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + tid)))) then ((cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + tid))) - (4294967296 : ℤ)) else (cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + tid)))) = (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < ((((1024 : ℤ) * iter_0) + tid) + (1 : ℤ))) then ((max (0 : ℤ) (((e_sz_m * (e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)])) + e_sz_tile) - (1 : ℤ))) / e_sz_tile) else (0 : ℤ)))))
  h_assert_3 : ((¬ ((¬ ((toSigned .w32 (p_8)) < (2 : ℤ))) ∧ ((((((1 : ℤ) ≤ (toSigned .w64 (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) + ((1 : ℤ) * (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < (((((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∧ (¬ ((toSigned .w32 (((p_8 + (-1 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (((((BitVec.ofNat 32 (((((iter_0 * (1 : ℤ)) * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))))))))) ∨ ((0 : ℤ) ≤ (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < ((((1024 : ℤ) * iter_0) + tid) + (1 : ℤ))) then ((max (0 : ℤ) (((e_sz_m * (e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)])) + e_sz_tile) - (1 : ℤ))) / e_sz_tile) else (0 : ℤ)))))
  h_assert_4 : ((¬ ((¬ ((toSigned .w32 (p_8)) < (2 : ℤ))) ∧ ((((((1 : ℤ) ≤ (toSigned .w64 (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) + ((1 : ℤ) * (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < (((((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∧ (¬ ((toSigned .w32 (((p_8 + (-1 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (((((BitVec.ofNat 32 (((((iter_0 * (1 : ℤ)) * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))))))))) ∨ ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < ((((1024 : ℤ) * iter_0) + tid) + (1 : ℤ))) then ((max (0 : ℤ) (((e_sz_m * (e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)])) + e_sz_tile) - (1 : ℤ))) / e_sz_tile) else (0 : ℤ))) ≤ (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((max (0 : ℤ) (((e_sz_m * (e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)])) + e_sz_tile) - (1 : ℤ))) / e_sz_tile))))
  h_assert_5 : ((¬ ((¬ ((toSigned .w32 (p_8)) < (2 : ℤ))) ∧ ((((((1 : ℤ) ≤ (toSigned .w64 (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) + ((1 : ℤ) * (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < (((((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ)) - (1 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∧ (¬ ((toSigned .w32 (((p_8 + (-1 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (((((BitVec.ofNat 32 (((((iter_0 * (1 : ℤ)) * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))))))))) ∨ (((0 : ℤ) < ((1024 : ℤ) * iter_0)) ∨ ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < ((1024 : ℤ) * iter_0)) then ((max (0 : ℤ) (((e_sz_m * (e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)])) + e_sz_tile) - (1 : ℤ))) / e_sz_tile) else (0 : ℤ))) = (0 : ℤ))))
  h_assert_6 : ((¬ ((¬ ((toSigned .w32 (p_8)) < (2 : ℤ))) ∧ ((((1 : ℤ) ≤ (toSigned .w64 (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ (¬ ((toSigned .w32 (((p_8 - (1 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) % (4294967296 : ℤ))))))))) ∨ ((((cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + ((tid) % (1024 : ℤ))))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + ((tid) % (1024 : ℤ)))))) then (0 : ℤ) else (4294967296 : ℤ))) = (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < ((((1024 : ℤ) * iter_0) + ((tid) % (1024 : ℤ))) + (1 : ℤ))) then ((max (0 : ℤ) (((e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) else (0 : ℤ)))))
  h_assert_7 : ((¬ ((¬ ((toSigned .w32 (p_8)) < (2 : ℤ))) ∧ ((((1 : ℤ) ≤ (toSigned .w64 (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ (¬ ((toSigned .w32 (((p_8 - (1 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) % (4294967296 : ℤ))))))))) ∨ ((0 : ℤ) ≤ (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < ((((1024 : ℤ) * iter_0) + ((tid) % (1024 : ℤ))) + (1 : ℤ))) then ((max (0 : ℤ) (((e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) else (0 : ℤ)))))
  h_assert_8 : ((¬ ((¬ ((toSigned .w32 (p_8)) < (2 : ℤ))) ∧ ((((1 : ℤ) ≤ (toSigned .w64 (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ (¬ ((toSigned .w32 (((p_8 - (1 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) % (4294967296 : ℤ))))))))) ∨ ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < ((((1024 : ℤ) * iter_0) + ((tid) % (1024 : ℤ))) + (1 : ℤ))) then ((max (0 : ℤ) (((e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) else (0 : ℤ))) ≤ (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((max (0 : ℤ) (((e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)))))
  h_assert_9 : ((¬ ((¬ ((toSigned .w32 (p_8)) < (2 : ℤ))) ∧ ((((1 : ℤ) ≤ (toSigned .w64 (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧ (¬ ((toSigned .w32 (((p_8 - (1 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) % (4294967296 : ℤ))))))))) ∨ (((0 : ℤ) < ((1024 : ℤ) * iter_0)) ∨ ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < ((1024 : ℤ) * iter_0)) then ((max (0 : ℤ) (((e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) else (0 : ℤ))) = (0 : ℤ))))
  h_pre_0 : ((0 : ℤ) < e_sz_tile)
  h_pre_1 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((e_sz_m * (e_input_seqlen [j_0])) + e_sz_tile) ≤ (2147483648 : ℤ)))
  h_pre_2 : ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((max (0 : ℤ) (((e_sz_m * (e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)])) + e_sz_tile) - (1 : ℤ))) / e_sz_tile)) < (2147483648 : ℤ))
  h_pre_3 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ ((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))))))) = (e_input_seqlen [j_0])))))
  h_pre_4 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (¬ (given_input_mNumSplits = 1)))
  h_pre_5 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (¬ (given_input_mVirtualBatchIdx = 1)))
  h_pre_6 : (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ)) = e_sz_B)
  h_pre_7 : ((1 : ℤ) = e_sz_m)
  h_pre_8 : ((128 : ℤ) = e_sz_tile)
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (1 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_10 : (ntidX = (1024 : ℤ))
  h_pre_11 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_B + (1 : ℤ))), (((0 : ℤ) ≤ (p_0 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_0 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((0 : ℤ) ≤ (p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))

private lemma nat_mul_two_pow_or (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have h0 : a * 2 ^ k = 2 ^ k * a + 0 := by rw [Nat.mul_comm, Nat.add_zero]
  have h1 : a * 2 ^ k + b = 2 ^ k * a + b := by rw [Nat.mul_comm]
  have hlt0 : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
  rw [h1, Nat.testBit_two_pow_mul_add _ hb, h0, Nat.testBit_two_pow_mul_add _ hlt0]
  by_cases hi : i < k
  · simp [hi]
  · simp [hi, Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))]

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {iter_0 tid p_16 given_input_mVirtualBatchIdx ctaidZ ctaidX ctaidY p_8 given_input_mNumSplits nctaidX nctaidY nctaidZ ntidX p_0 : ℤ}
  {e_sz_B : ℤ}
  {e_sz_m : ℤ}
  {e_input_seqlen : List ℤ → ℤ}
  {e_input_mVirtualBatchIdx : List ℤ → ℤ}
  {e_sz_tile : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_165 : ℤ → ℤ → ℤ}
  (H : CertHyps iter_0 tid p_16 given_input_mVirtualBatchIdx ctaidZ ctaidX ctaidY p_8 given_input_mNumSplits nctaidX nctaidY nctaidZ ntidX p_0 e_sz_B e_sz_m e_input_seqlen e_input_mVirtualBatchIdx e_sz_tile mem_32 memReal_32 cut_165)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_1 :
    (((ctaidZ * (140737488355328 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidZ * (140737488355328 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) % (18446744073709551616 : ℤ)) = ((ctaidZ * (140737488355328 : ℤ)) + ctaidX)) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((ctaidY * (2147483648 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidY * (2147483648 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_5 :
    (((0 : ℤ) ≤ tid) ∧ (tid < (1024 : ℤ))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((ctaidZ * (140737488355328 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidZ * (140737488355328 : ℤ))) := by
  recon_rule_step [obl_rule_1 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) % (18446744073709551616 : ℤ)) = ((ctaidZ * (140737488355328 : ℤ)) + ctaidX)) := by
  recon_rule_step [obl_rule_2 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    (((ctaidY * (2147483648 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidY * (2147483648 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_3 :
    (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_4 :
    (((tid) % (1024 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_5 H]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + tid))) =
    (cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + ((tid) % (1024 : ℤ))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + ((tid) % (1024 : ℤ))))) =
    (cut_165 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((iter_0 * (18446744073709551616 : ℤ)) + ((tid) % (1024 : ℤ))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

/-- Kernel stage 2: `norm.r0.a.rules0` -/
private lemma stage_k_2 :
    (cut_165 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((iter_0 * (18446744073709551616 : ℤ)) + ((tid) % (1024 : ℤ))))) =
    (cut_165 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((iter_0 * (18446744073709551616 : ℤ)) + tid))) := by
  recon_apply_rules [rule_step_4 H]

/-- Kernel stage 3: `norm.r0.a.normal0` -/
private lemma stage_k_3 :
    (cut_165 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((iter_0 * (18446744073709551616 : ℤ)) + tid))) =
    (cut_165 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((iter_0 * (18446744073709551616 : ℤ)) + ((tid) % (1024 : ℤ))))) := by
  recon_stage_normal

private lemma iter_tid_facts :
    let idx := iter_0 * (1024 : ℤ) + tid % (1024 : ℤ)
    2 ≤ p_8 ∧ p_8 < 2147483648 ∧ p_8 - 1 = e_sz_B ∧
      0 ≤ iter_0 ∧ iter_0 < ((p_8 + 1022) % 4294967296) / 1024 ∧
      0 ≤ idx ∧ idx < e_sz_B ∧
      (((BitVec.ofNat 32 ((((iter_0 * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) |||
        (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ) = idx := by
  have hp8_lo := H.h_p_8_lo; have hp8_hi := H.h_p_8_hi
  have hg0 := H.h_guard_0
  have hp8_bounds : 2 ≤ p_8 ∧ p_8 < 2147483648 := by
    simp only [toSigned_w32] at hg0; split_ifs at hg0 <;> omega
  have hB_eq : p_8 - 1 = e_sz_B := by
    have h6 := H.h_pre_6
    rw [toSigned_w32_emod_of_bounds (by omega) hp8_bounds.2] at h6
    exact h6
  have hi_lo := H.h_guard_5
  have hi_hi_raw := H.h_guard_6
  have hp1022_mod : (p_8 + 1022) % 4294967296 = p_8 + 1022 := Int.emod_eq_of_lt (by omega) (by omega)
  have hq_mod : (((p_8 + 1022) % 4294967296) / 1024 - 1 + 1) % 18446744073709551616 =
      ((p_8 + 1022) % 4294967296) / 1024 := by
    rw [hp1022_mod, sub_add_cancel]; apply Int.emod_eq_of_lt <;> omega
  have hi_hi : iter_0 < ((p_8 + 1022) % 4294967296) / 1024 := by
    rw [hq_mod] at hi_hi_raw; exact hi_hi_raw
  have htid_lo := H.htid_lo; have htid_hi := H.htid_hi
  have htid1024 : tid % 1024 = tid := Int.emod_eq_of_lt htid_lo htid_hi
  have hidx_hi_31 : iter_0 * 1024 + tid % 1024 < 2147483648 := by
    rw [hp1022_mod] at hi_hi; omega
  have hbv :
      (((BitVec.ofNat 32 ((((iter_0 * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) |||
        (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ) =
      iter_0 * 1024 + tid % 1024 := by
    have hm1 : (iter_0 * 1024) % 4294967296 = iter_0 * 1024 := Int.emod_eq_of_lt (by omega) (by omega)
    have hm2 : tid % 4294967296 = tid := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm1, hm1, hm2, htid1024]
    simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
    have hltA : (iter_0 * 1024).toNat < 2 ^ 32 := by omega
    have hltB : tid.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB]
    have hmul : (iter_0 * 1024).toNat = iter_0.toNat * 2 ^ 10 := by omega
    rw [hmul, nat_mul_two_pow_or iter_0.toNat tid.toNat 10 (by omega)]
    omega
  have hg1 := H.h_guard_1
  rw [hbv, toSigned_w32_emod_of_bounds (by omega) (by omega : p_8 - 1 < 2147483648),
      toSigned_w32_of_bounds (by omega) hidx_hi_31] at hg1
  exact ⟨hp8_bounds.1, hp8_bounds.2, hB_eq, hi_lo, hi_hi, by omega, by omega, hbv⟩

/-- Kernel stage 4: `substituteDefinitions` -/
private lemma stage_k_4 :
    (cut_165 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((iter_0 * (18446744073709551616 : ℤ)) + ((tid) % (1024 : ℤ))))) =
    (if ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))), ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))) < (0 : ℤ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))), ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))) + (4294967296 : ℤ)) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))), ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)))) := by
  obtain ⟨hp8_ge, hp8_lt, hB_eq, hi_lo, hi_hi, hidx_lo, hidx_lt, _⟩ := iter_tid_facts H
  have hcond :
      (¬ ((toSigned .w32 (p_8)) < (2 : ℤ))) ∧
      ((((1 : ℤ) ≤ (toSigned .w64 (((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧
        (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((p_8 + (1022 : ℤ)) % (4294967296 : ℤ))) / (1024 : ℤ))))) ∧
       (¬ ((toSigned .w32 (((p_8 - (1 : ℤ)) % (4294967296 : ℤ)))) ≤
           (toSigned .w32 ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) % (4294967296 : ℤ))))))) := by
    refine ⟨H.h_guard_0, ⟨H.h_guard_2, hi_lo, hi_hi⟩, ?_⟩
    rw [toSigned_w32_emod_of_bounds (by omega) (by omega : p_8 - 1 < 2147483648),
        toSigned_w32_emod_of_bounds (by omega) (by omega : iter_0 * 1024 + tid % 1024 < 2147483648)]
    omega
  have ha6 := H.h_assert_6
  rw [rule_step_3 H] at ha6
  have hcut_eq := ha6.resolve_left (fun h => h hcond)
  have ha0 := H.h_assert_0
  have ha1 := H.h_assert_1
  rw [rule_step_3 H, ← rule_step_4 H] at ha0 ha1
  have hsum_nn :
      (0 : ℤ) ≤ ∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B),
        (if (j_0 < ((((1024 : ℤ) * iter_0) + ((tid) % (1024 : ℤ))) + (1 : ℤ))) then
          ((max (0 : ℤ) (((e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))
        else (0 : ℤ)) :=
    H.h_assert_7.resolve_left (fun h => h hcond)
  have hcut_val :
      cut_165 (((ctaidZ * 140737488355328) + ctaidX) + ctaidY * 2147483648) (iter_0 * 18446744073709551616 + tid % 1024) =
      ∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B),
        (if (j_0 < ((((1024 : ℤ) * iter_0) + ((tid) % (1024 : ℤ))) + (1 : ℤ))) then
          ((max (0 : ℤ) (((e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))
        else (0 : ℤ)) := by
    split_ifs at hcut_eq <;> omega
  have hsub : Finset.Ico (0 : ℤ) ((iter_0 * 1024 + tid % 1024) + 1) ⊆ Finset.Ico (0 : ℤ) e_sz_B :=
    Finset.Ico_subset_Ico le_rfl (by omega)
  have hsum_eq :
      (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B),
        (if (j_0 < ((((1024 : ℤ) * iter_0) + ((tid) % (1024 : ℤ))) + (1 : ℤ))) then
          ((max (0 : ℤ) (((e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))
        else (0 : ℤ))) =
      (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))),
        ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))) := by
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro j_0 hj
      have hjB : j_0 ∈ Finset.Ico (0 : ℤ) e_sz_B := hsub hj
      simp only [Finset.mem_Ico] at hj
      have hv := H.h_pre_5 j_0 hjB
      have hp3 := (H.h_pre_3 j_0 hjB).2.2
      have ha_hi : ((4 : ℤ) + p_16) + j_0 * 4 = p_16 + (j_0 + 1) * 1 * 4 := by ring
      have ha_lo : p_16 + j_0 * 4 = p_16 + j_0 * 1 * 4 := by ring
      rw [ha_hi, ha_lo, hp3]
      split_ifs <;> first | rfl | omega | exact absurd ‹_› hv
    · intro j_0 hj hnot
      simp only [Finset.mem_Ico] at hj hnot
      split_ifs <;> first | rfl | omega
  have hsum_nn' : (0 : ℤ) ≤ ∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))),
      ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) :=
    hsum_eq ▸ hsum_nn
  rw [hcut_val, hsum_eq]
  split_ifs <;> first | rfl | omega

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + tid))) =
    (if ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))), ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))) < (0 : ℤ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))), ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))) + (4294967296 : ℤ)) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))), ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))), ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))) < (0 : ℤ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))), ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))) + (4294967296 : ℤ)) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))), ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))), ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))) := by
  have hnn : (0 : ℤ) ≤ ∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))),
      ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) :=
    Finset.sum_nonneg (fun _ _ => Int.ediv_nonneg (le_max_left _ _) (by decide))
  split_ifs <;> first | rfl | omega

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((((iter_0 * (1024 : ℤ)) + ((tid) % (1024 : ℤ))) + (1 : ℤ))), ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < (((toSigned .w32 ((((BitVec.ofNat 32 ((((iter_0 * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))) then ((max (0 : ℤ) (((e_sz_m * (e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)])) + e_sz_tile) - (1 : ℤ))) / e_sz_tile) else (0 : ℤ))) := by
  obtain ⟨_, hp8_lt, hB_eq, _, _, hidx_lo, hidx_lt, hbv⟩ := iter_tid_facts H
  have hup : (((toSigned .w32 ((((BitVec.ofNat 32 ((((iter_0 * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ)) =
      (iter_0 * 1024 + tid % 1024) + 1 := by
    rw [hbv, toSigned_w32_of_bounds hidx_lo (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hup, ← H.h_pre_7, ← H.h_pre_8]
  have hsub : Finset.Ico (0 : ℤ) ((iter_0 * 1024 + tid % 1024) + 1) ⊆ Finset.Ico (0 : ℤ) e_sz_B :=
    Finset.Ico_subset_Ico le_rfl (by omega)
  symm
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro j_0 hj
    have hjB : j_0 ∈ Finset.Ico (0 : ℤ) e_sz_B := hsub hj
    simp only [Finset.mem_Ico] at hj
    have hv := H.h_pre_5 j_0 hjB
    have hp3 := (H.h_pre_3 j_0 hjB).2.2
    have ha_hi : ((4 : ℤ) + p_16) + j_0 * 4 = p_16 + (j_0 + 1) * 1 * 4 := by ring
    have ha_lo : p_16 + j_0 * 4 = p_16 + j_0 * 1 * 4 := by ring
    rw [one_mul, ha_hi, ha_lo, hp3]
    split_ifs <;> first | rfl | omega | exact absurd ‹_› hv
  · intro j_0 hj hnot
    simp only [Finset.mem_Ico] at hj hnot
    split_ifs <;> first | rfl | omega

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (cut_165 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((iter_0 * (18446744073709551616 : ℤ)) + tid))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < (((toSigned .w32 ((((BitVec.ofNat 32 ((((iter_0 * (1024 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))) then ((max (0 : ℤ) (((e_sz_m * (e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)])) + e_sz_tile) - (1 : ℤ))) / e_sz_tile) else (0 : ℤ))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n2 : SymTerm := SymTerm.const (1024)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n1 n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n5 : SymTerm := SymTerm.const (1023)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n4 n5
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n3 n6
  let n8 : SymTerm := SymTerm.const (1)
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n8
  let n10 : SymTerm := SymTerm.const (4)
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n10 n11
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n13 n10
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n12 n14
  let n16 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n15
  let n17 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n11 n14
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n18
  let n20 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n17 n20
  let n22 : SymTerm := SymTerm.const (128)
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n21 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n23 n8
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n24 n22
  let n26 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n0 n9 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n26 n0
  let n28 : SymTerm := SymTerm.const (4294967296)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n26 n28
  let n30 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n27 n29 n26
  n30

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n2 : SymTerm := SymTerm.const (1024)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n1 n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n5 : SymTerm := SymTerm.const (1023)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n4 n5
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n3 n6
  let n8 : SymTerm := SymTerm.const (1)
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n8
  let n10 : SymTerm := SymTerm.const (4)
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n10 n11
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n13 n10
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n12 n14
  let n16 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n15
  let n17 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n11 n14
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n18
  let n20 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n17 n20
  let n22 : SymTerm := SymTerm.const (128)
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n21 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n23 n8
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n24 n22
  let n26 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n0 n9 n25
  n26

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_b63bafea99.Functional.Write1_Site165
