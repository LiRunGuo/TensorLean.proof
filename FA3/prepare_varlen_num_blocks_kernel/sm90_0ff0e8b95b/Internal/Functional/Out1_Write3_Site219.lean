import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 1 write 3 (site 219): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 5, lifted cells: 0
- Kernel steps: 14, Spec steps: 8, Join steps: 1
- Replay plan: 10 obligations, 9 condRules, 5 kernel stages, 4 spec stages -/

namespace FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.Out1_Write3_Site219
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_154 p_40 p_16 p_0 ctaidX tid p_72 p_84 ctaidZ ctaidY p_64 p_48 p_56 p_32 p_8 p_24 p_4 p_136 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_128 p_120 p_144 : ℤ)
    (e_input_packgqa : ℤ)
    (e_input_seqlen_q : List ℤ → ℤ)
    (e_input_qhead_per_khead : ℤ)
    (e_input_kBlockM : ℤ)
    (e_sz_B : ℤ)
    (e_input_kBlockN : ℤ)
    (e_input_num_head : ℤ)
    (e_input_num_sm : ℤ)
    (e_input_num_splits_static : ℤ)
    (e_input_seqlen_k : List ℤ → ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_85 : ℤ → ℤ → ℤ) : Prop where
  h_e_input_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen_q xs
  h_e_input_qhead_per_khead_nonneg : (0 : ℤ) ≤ e_input_qhead_per_khead
  h_e_input_kBlockM_nonneg : (0 : ℤ) ≤ e_input_kBlockM
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_input_kBlockN_nonneg : (0 : ℤ) ≤ e_input_kBlockN
  h_e_input_num_head_nonneg : (0 : ℤ) ≤ e_input_num_head
  h_e_input_num_sm_nonneg : (0 : ℤ) ≤ e_input_num_sm
  h_e_input_num_splits_static_nonneg : (0 : ℤ) ≤ e_input_num_splits_static
  h_e_input_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen_k xs
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (32 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_p_154_lo : (0 : ℤ) ≤ p_154
  h_p_154_hi : p_154 < (256 : ℤ)
  h_p_40_lo : (0 : ℤ) ≤ p_40
  h_p_40_hi : p_40 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (18446744073709551616 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (4294967296 : ℤ)
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (4294967296 : ℤ)
  h_p_84_lo : (0 : ℤ) ≤ p_84
  h_p_84_hi : p_84 < (4294967296 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_p_64_lo : (0 : ℤ) ≤ p_64
  h_p_64_hi : p_64 < (4294967296 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (18446744073709551616 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (18446744073709551616 : ℤ)
  h_p_32_lo : (0 : ℤ) ≤ p_32
  h_p_32_hi : p_32 < (18446744073709551616 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_24_lo : (0 : ℤ) ≤ p_24
  h_p_24_hi : p_24 < (18446744073709551616 : ℤ)
  h_p_4_lo : (0 : ℤ) ≤ p_4
  h_p_4_hi : p_4 < (4294967296 : ℤ)
  h_p_136_lo : (0 : ℤ) ≤ p_136
  h_p_136_hi : p_136 < (18446744073709551616 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_ntidY_lo : (1 : ℤ) ≤ ntidY
  h_ntidY_hi : ntidY < (2147483648 : ℤ)
  h_ntidZ_lo : (1 : ℤ) ≤ ntidZ
  h_ntidZ_hi : ntidZ < (2147483648 : ℤ)
  h_p_128_lo : (0 : ℤ) ≤ p_128
  h_p_128_hi : p_128 < (18446744073709551616 : ℤ)
  h_p_120_lo : (0 : ℤ) ≤ p_120
  h_p_120_hi : p_120 < (18446744073709551616 : ℤ)
  h_p_144_lo : (0 : ℤ) ≤ p_144
  h_p_144_hi : p_144 < (18446744073709551616 : ℤ)
  h_guard_0 : (¬ (((toSigned .w32 (tid)) = (31 : ℤ)) ∨ ((toSigned .w32 (((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((((ctaidX * (992 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) ≥ (toSigned .w32 (p_64)))))
  h_inView_0 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_assert_0 : ((0 : ℤ) ≤ (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))
  h_assert_1 : ((cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) < (4294967296 : ℤ))
  h_assert_2 : ((¬ ((¬ (((toSigned .w32 (((tid) % (32 : ℤ)))) = (31 : ℤ)) ∨ ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (31 : ℤ)) + ((((BitVec.ofNat 32 ((((tid) % (32 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((((ctaidX * (992 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)))) ≥ (toSigned .w32 (p_64))))) ∧ ((((0 : ℤ) ≤ (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))) ∧ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ))) < e_sz_B)) ∧ ((tid % (32 : ℤ)) < (31 : ℤ))))) ∨ ((cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) = (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))]) * e_input_qhead_per_khead) else (e_input_seqlen_q [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) % (4294967296 : ℤ))))
  h_assert_3 : ((¬ (((0 : ℤ) ≤ (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))) ∧ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ))) < e_sz_B))) ∨ ((¬ ((tid % (32 : ℤ)) < (31 : ℤ))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) then ((cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) - (4294967296 : ℤ)) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) = ((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))]) * e_input_qhead_per_khead) else (e_input_seqlen_q [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM))))
  h_assert_4 : ((¬ ((¬ (((toSigned .w32 (((tid) % (32 : ℤ)))) = (31 : ℤ)) ∨ ((toSigned .w32 ((((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ))) % (4294967296 : ℤ)))) ≥ (toSigned .w32 (p_64))))) ∧ ((((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ))) < e_sz_B) ∧ (((tid) % (32 : ℤ)) < (31 : ℤ))))) ∨ ((cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) = (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ)))]) * e_input_qhead_per_khead) else (e_input_seqlen_q [((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ)))])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) % (4294967296 : ℤ))))
  h_assert_5 : ((¬ (((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ))) < e_sz_B)) ∨ ((¬ (((tid) % (32 : ℤ)) < (31 : ℤ))) ∨ ((((cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) = ((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ)))]) * e_input_qhead_per_khead) else (e_input_seqlen_q [((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ)))])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM))))
  h_pre_0 : ((0 : ℤ) < e_input_kBlockM)
  h_pre_1 : ((0 : ℤ) < e_input_kBlockN)
  h_pre_2 : ((0 : ℤ) < e_input_num_head)
  h_pre_3 : ((0 : ℤ) < e_input_qhead_per_khead)
  h_pre_4 : ((0 : ℤ) < e_input_num_sm)
  h_pre_5 : ((0 : ℤ) < e_input_num_splits_static)
  h_pre_6 : (((16 : ℤ) * e_input_qhead_per_khead) < (2147483648 : ℤ))
  h_pre_7 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) ≤ (2147483648 : ℤ)) ∧ ((((e_input_seqlen_k [j_0]) + e_input_kBlockN) ≤ (2147483648 : ℤ)) ∧ (((16 : ℤ) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)) < (2147483648 : ℤ)))))
  h_pre_8 : ((((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) ∨ (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN))) < (2147483648 : ℤ)) ∧ (((Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ)))) < (2147483648 : ℤ)) ∧ (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN) + (Int.ceil ((((((((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_1]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_1])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_1]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ))))) ≤ (2147483648 : ℤ))))))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_40 = (0 : ℤ))) then ((¬ ((p_40 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_40 + (j_0 * (4 : ℤ)))))) = (e_input_seqlen_q [j_0]))) else (if (¬ (p_16 = (0 : ℤ))) then ((¬ ((p_16 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_16 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_16 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ))))))) = (e_input_seqlen_q [j_0])))) else ((toSigned .w32 ((p_0) % (4294967296 : ℤ))) = (e_input_seqlen_q [j_0])))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_48 = (0 : ℤ))) then ((¬ ((p_48 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_56 = (0 : ℤ))) then ((¬ ((p_56 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_32 = (0 : ℤ))) then ((¬ ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_32 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((((toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ))))))) + ((toSigned .w32 (mem_32 ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_32 + (j_0 * (4 : ℤ)))))))) = (e_input_seqlen_k [j_0])))) else ((((toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ))))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) = (e_input_seqlen_k [j_0])))) else (if (¬ (p_32 = (0 : ℤ))) then ((¬ ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_32 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((((toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ)))))) - (0 : ℤ)) + ((toSigned .w32 (mem_32 ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_32 + (j_0 * (4 : ℤ)))))))) = (e_input_seqlen_k [j_0])))) else ((((toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ)))))) - (0 : ℤ)) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) = (e_input_seqlen_k [j_0]))))) else (if (¬ (p_24 = (0 : ℤ))) then ((¬ ((p_24 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_24 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_56 = (0 : ℤ))) then ((¬ ((p_56 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_32 = (0 : ℤ))) then ((¬ ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_32 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((((toSigned .w32 (mem_32 ((p_24 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ))))))) + ((toSigned .w32 (mem_32 ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_32 + (j_0 * (4 : ℤ)))))))) = (e_input_seqlen_k [j_0])))) else (((((toSigned .w32 (mem_32 ((p_24 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ))))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) = (e_input_seqlen_k [j_0])))) else (if (¬ (p_32 = (0 : ℤ))) then ((¬ ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_32 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((((toSigned .w32 (mem_32 ((p_24 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ))))))) - (0 : ℤ)) + ((toSigned .w32 (mem_32 ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_32 + (j_0 * (4 : ℤ)))))))) = (e_input_seqlen_k [j_0])))) else (((((toSigned .w32 (mem_32 ((p_24 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ))))))) - (0 : ℤ)) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) = (e_input_seqlen_k [j_0])))))) else (if (¬ (p_56 = (0 : ℤ))) then ((¬ ((p_56 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_32 = (0 : ℤ))) then ((¬ ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_32 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ))))))) + ((toSigned .w32 (mem_32 ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_32 + (j_0 * (4 : ℤ)))))))) = (e_input_seqlen_k [j_0])))) else ((((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ))))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) = (e_input_seqlen_k [j_0])))) else (if (¬ (p_32 = (0 : ℤ))) then ((¬ ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_32 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (0 : ℤ)) + ((toSigned .w32 (mem_32 ((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_32 + (j_0 * (4 : ℤ)))))))) = (e_input_seqlen_k [j_0])))) else ((((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (0 : ℤ)) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) = (e_input_seqlen_k [j_0])))))))
  h_pre_11 : ((toSigned .w32 ((p_84) % (4294967296 : ℤ))) = e_input_kBlockM)
  h_pre_12 : ((toSigned .w32 ((p_72) % (4294967296 : ℤ))) = e_input_qhead_per_khead)
  h_pre_13 : (p_154 = (if e_input_packgqa = (1 : ℤ) then (1 : ℤ) else 0))
  h_pre_14 : ((toSigned .w32 ((p_64) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_15 : (p_136 = (0 : ℤ))
  h_pre_16 : ((toSigned .w32 ((p_64) % (4294967296 : ℤ))) ≤ (31 : ℤ))
  h_pre_17 : (((((((toSigned .w32 ((p_64) % (4294967296 : ℤ))) + (991 : ℤ)) / (992 : ℤ)) - (1 : ℤ)) * (992 : ℤ)) + (32 : ℤ)) ≤ (2147483648 : ℤ))
  h_pre_18 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) + (991 : ℤ)) / (992 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_19 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (32 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_20 : (ntidX = (32 : ℤ))
  h_pre_21 : (ntidY = (1 : ℤ))
  h_pre_22 : (ntidZ = (1 : ℤ))
  h_pre_23 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_128 + (j_0 * (4 : ℤ)))) ∧ (((p_128 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_24 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_120 + (j_0 * (4 : ℤ)))) ∧ (((p_120 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_136 + (j_0 * (4 : ℤ)))) ∧ (((p_136 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_144 + (j_0 * (4 : ℤ)))) ∧ (((p_144 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_40 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_40 + (j_0 * (4 : ℤ)))) ∧ (((p_40 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_16 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_16 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_16 + (j_0 * (4 : ℤ)))) ∧ (((p_16 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_48 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_48 + (j_0 * (4 : ℤ)))) ∧ (((p_48 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (if (¬ (p_56 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_56 + (j_0 * (4 : ℤ)))) ∧ (((p_56 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))) else (if (¬ (p_24 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_24 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_24 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_24 + (j_0 * (4 : ℤ)))) ∧ (((p_24 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (if (¬ (p_56 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_56 + (j_0 * (4 : ℤ)))) ∧ (((p_56 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))) else (if (¬ (p_56 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_56 + (j_0 * (4 : ℤ)))) ∧ (((p_56 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {p_154 p_40 p_16 p_0 ctaidX tid p_72 p_84 ctaidZ ctaidY p_64 p_48 p_56 p_32 p_8 p_24 p_4 p_136 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_128 p_120 p_144 : ℤ}
  {e_input_packgqa : ℤ}
  {e_input_seqlen_q : List ℤ → ℤ}
  {e_input_qhead_per_khead : ℤ}
  {e_input_kBlockM : ℤ}
  {e_sz_B : ℤ}
  {e_input_kBlockN : ℤ}
  {e_input_num_head : ℤ}
  {e_input_num_sm : ℤ}
  {e_input_num_splits_static : ℤ}
  {e_input_seqlen_k : List ℤ → ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_85 : ℤ → ℤ → ℤ}
  (H : CertHyps p_154 p_40 p_16 p_0 ctaidX tid p_72 p_84 ctaidZ ctaidY p_64 p_48 p_56 p_32 p_8 p_24 p_4 p_136 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_128 p_120 p_144 e_input_packgqa e_input_seqlen_q e_input_qhead_per_khead e_input_kBlockM e_sz_B e_input_kBlockN e_input_num_head e_input_num_sm e_input_num_splits_static e_input_seqlen_k mem_32 memReal_32 cut_85)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_1 :
    (((ctaidZ * (140737488355328 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidZ * (140737488355328 : ℤ))) := by
  exact Int.emod_eq_of_lt (by have := H.h_ctaidZ_lo; omega) (by have := H.h_ctaidZ_hi; omega)

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) % (18446744073709551616 : ℤ)) = ((ctaidZ * (140737488355328 : ℤ)) + ctaidX)) := by
  exact Int.emod_eq_of_lt
    (by have := H.h_ctaidZ_lo; have := H.h_ctaidX_lo; omega)
    (by have := H.h_ctaidZ_hi; have := H.h_ctaidX_hi; omega)

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((ctaidY * (2147483648 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidY * (2147483648 : ℤ))) := by
  exact Int.emod_eq_of_lt (by have := H.h_ctaidY_lo; omega) (by have := H.h_ctaidY_hi; omega)

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) := by
  exact Int.emod_eq_of_lt
    (by have := H.h_ctaidZ_lo; have := H.h_ctaidX_lo; have := H.h_ctaidY_lo; omega)
    (by have := H.h_ctaidZ_hi; have := H.h_ctaidX_hi; have := H.h_ctaidY_hi; omega)

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_5 :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_6 (hg_0 : ¬ (p_16 = (0 : ℤ))) (hg_1 : (p_40 = (0 : ℤ))) (hg_2 : ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_7 (hg_0 : ¬ (p_40 = (0 : ℤ))) (hg_1 : ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_8 (hg_0 : ¬ (p_16 = (0 : ℤ))) (hg_1 : (p_40 = (0 : ℤ))) (hg_2 : ¬ ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_9 (hg_0 : ¬ (p_40 = (0 : ℤ))) (hg_1 : ¬ ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

private lemma aux_ctaidX_eq :
    toSigned .w32 (ctaidX % (4294967296 : ℤ)) = ctaidX ∧
    toSigned .w32 (ctaidX % (4294967296 : ℤ)) % (18446744073709551616 : ℤ) = ctaidX := by
  have hlo := H.h_ctaidX_lo
  have hhi := H.h_ctaidX_hi
  have hmod : ctaidX % (4294967296 : ℤ) = ctaidX := Int.emod_eq_of_lt hlo (by omega)
  have hts : toSigned .w32 ctaidX = ctaidX := by
    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  rw [hmod, hts]
  exact ⟨rfl, Int.emod_eq_of_lt hlo (by omega)⟩

private lemma aux_tid_eq : tid % (32 : ℤ) = tid ∧ tid < (31 : ℤ) := by
  have hlo := H.htid_lo
  have hhi := H.htid_hi
  have hmod : tid % (32 : ℤ) = tid := Int.emod_eq_of_lt hlo hhi
  have hgd := H.h_guard_0
  have hne : toSigned .w32 tid ≠ (31 : ℤ) := fun heq => hgd (Or.inl heq)
  have hts : toSigned .w32 tid = tid := by
    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  exact ⟨hmod, by omega⟩

private lemma aux_idx_eq :
    ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) =
    ctaidX * (992 : ℤ) + tid := by
  rw [(aux_ctaidX_eq H).1]
  have := H.h_ctaidX_lo; have := H.h_ctaidX_hi; have := H.htid_lo; have := H.htid_hi
  exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma aux_p154_iff :
    ((if toSigned .w64 p_154 ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) ↔ (e_input_packgqa = (1 : ℤ)) := by
  have h154 : toSigned .w64 p_154 = p_154 := by
    have := H.h_p_154_lo; have := H.h_p_154_hi; unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  rw [h154, H.h_pre_13]; split_ifs <;> simp_all

private lemma aux_seqlen_q_at_idx :
    (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40))))) =
    e_input_seqlen_q [ctaidX * (992 : ℤ) + tid] := by
  have htid := aux_tid_eq H
  have hlt : ctaidX * (992 : ℤ) + tid < e_sz_B := by
    have h1 := H.h_inView_1; rw [aux_idx_eq H] at h1; exact h1
  have hlo : (0 : ℤ) ≤ ctaidX * (992 : ℤ) + tid := by
    have := H.h_ctaidX_lo; have := H.htid_lo; omega
  have hj : ctaidX * (992 : ℤ) + tid ∈ Finset.Ico (0 : ℤ) e_sz_B := Finset.mem_Ico.mpr ⟨hlo, hlt⟩
  have h := H.h_pre_9 (ctaidX * (992 : ℤ) + tid) hj
  rw [htid.1]
  by_cases h40 : p_40 = 0
  · by_cases h16 : p_16 = 0
    · simp only [h40, h16, ↓reduceIte, not_true_eq_false] at h ⊢; exact h
    · simp only [h40, h16, ↓reduceIte, not_true_eq_false, not_false_eq_true] at h ⊢
      have ha1 : (4 : ℤ) + ctaidX * 3968 + p_16 + tid * 4 = p_16 + (ctaidX * 992 + tid + 1) * 4 := by ring
      have ha2 : ctaidX * 3968 + p_16 + tid * 4 = p_16 + (ctaidX * 992 + tid) * 4 := by ring
      rw [ha1, ha2]; exact h.2.2
  · simp only [h40, ↓reduceIte, not_false_eq_true] at h ⊢
    have ha : ctaidX * 3968 + tid * 4 + p_40 = p_40 + (ctaidX * 992 + tid) * 4 := by ring
    rw [ha]; exact h.2

/-- equalBy intEq () -/
private lemma obl_join_10 :
    (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) = ((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ))))) := by
  rw [(aux_ctaidX_eq H).2]

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((ctaidZ * (140737488355328 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidZ * (140737488355328 : ℤ))) :=
  obl_rule_1 H

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) % (18446744073709551616 : ℤ)) = ((ctaidZ * (140737488355328 : ℤ)) + ctaidX)) :=
  obl_rule_2 H

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    (((ctaidY * (2147483648 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidY * (2147483648 : ℤ))) :=
  obl_rule_3 H

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_3 :
    (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) :=
  obl_rule_4 H

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_4 :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_5 (hg_0 : ¬ (p_16 = (0 : ℤ))) (hg_1 : (p_40 = (0 : ℤ))) (hg_2 : ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_6 (hg_0 : ¬ (p_40 = (0 : ℤ))) (hg_1 : ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_7 (hg_0 : ¬ (p_16 = (0 : ℤ))) (hg_1 : (p_40 = (0 : ℤ))) (hg_2 : ¬ ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_8 (hg_0 : ¬ (p_40 = (0 : ℤ))) (hg_1 : ¬ ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) =
    (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) := by
  rw [(aux_tid_eq H).1]

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) =
    (cut_85 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) := by
  rw [obl_rule_4 H]

/-- Kernel stage 2: `norm.r0.a.rules0` -/
private lemma stage_k_2 :
    (cut_85 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) =
    (cut_85 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) := by
  rw [(aux_tid_eq H).1]

/-- Kernel stage 3: `norm.r0.a.normal0` -/
private lemma stage_k_3 :
    (cut_85 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) =
    (cut_85 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) := by
  rw [(aux_tid_eq H).1]

/-- Kernel stage 4: `substituteDefinitions` -/
private lemma stage_k_4 :
    (cut_85 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) =
    ((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) := by
  have htid := aux_tid_eq H
  have hlt : ctaidX * (992 : ℤ) + tid < e_sz_B := by
    have h1 := H.h_inView_1; rw [aux_idx_eq H] at h1; exact h1
  have ha0 := H.h_assert_0
  have ha1 := H.h_assert_1
  have ha5 := H.h_assert_5
  rw [obl_rule_4 H] at ha0 ha1 ha5
  rw [htid.1] at ha5
  have hcut_eq :
      (cut_85 ((ctaidZ * 140737488355328 + ctaidX) + ctaidY * 2147483648) tid - 4294967296) +
        (if (2147483648 : ℤ) ≤ cut_85 ((ctaidZ * 140737488355328 + ctaidX) + ctaidY * 2147483648) tid then 0 else 4294967296) =
      (max 0 (((if e_input_packgqa = 1 then e_input_seqlen_q [ctaidX * 992 + tid] * e_input_qhead_per_khead else e_input_seqlen_q [ctaidX * 992 + tid]) + e_input_kBlockM) - 1)) / e_input_kBlockM := by
    rcases ha5 with h | h | h
    · exact absurd hlt h
    · exact absurd htid.2 h
    · exact h
  have hdiv_nonneg : (0 : ℤ) ≤ (max 0 (((if e_input_packgqa = 1 then e_input_seqlen_q [ctaidX * 992 + tid] * e_input_qhead_per_khead else e_input_seqlen_q [ctaidX * 992 + tid]) + e_input_kBlockM) - 1)) / e_input_kBlockM :=
    Int.ediv_nonneg (le_max_left _ _) (le_of_lt H.h_pre_0)
  have hcut_eq' :
      cut_85 ((ctaidZ * 140737488355328 + ctaidX) + ctaidY * 2147483648) tid =
      (max 0 (((if e_input_packgqa = 1 then e_input_seqlen_q [ctaidX * 992 + tid] * e_input_qhead_per_khead else e_input_seqlen_q [ctaidX * 992 + tid]) + e_input_kBlockM) - 1)) / e_input_kBlockM := by
    split_ifs at hcut_eq <;> omega
  rw [aux_seqlen_q_at_idx H, H.h_pre_11, H.h_pre_12, htid.1]
  simp only [aux_p154_iff H]
  exact hcut_eq'

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) =
    ((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    ((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) =
    ((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) :=
  obl_join_10 H

/-- Spec stage 0: `spec.pre` -/
private lemma stage_s_0 :
    ((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) * e_input_qhead_per_khead) else (e_input_seqlen_q [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ))])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) =
    ((max (0 : ℤ) (((if ((if ((toSigned .w64 (p_154)) ≠ (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) = (1 : ℤ)) then ((if (¬ (p_40 = (0 : ℤ))) then (toSigned .w32 (mem_32 ((p_40 + (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) * (4 : ℤ)))))) else (if (¬ (p_16 = (0 : ℤ))) then ((toSigned .w32 (mem_32 ((p_16 + ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) * (4 : ℤ))))))) else (toSigned .w32 ((p_0) % (4294967296 : ℤ))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (¬ (p_40 = (0 : ℤ))) then (toSigned .w32 (mem_32 ((p_40 + (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) * (4 : ℤ)))))) else (if (¬ (p_16 = (0 : ℤ))) then ((toSigned .w32 (mem_32 ((p_16 + ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) * (4 : ℤ))))))) else (toSigned .w32 ((p_0) % (4294967296 : ℤ)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) := by
  have hsq :
      (if (¬ (p_40 = (0 : ℤ))) then (toSigned .w32 (mem_32 ((p_40 + (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) * (4 : ℤ)))))) else (if (¬ (p_16 = (0 : ℤ))) then ((toSigned .w32 (mem_32 ((p_16 + ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) * (4 : ℤ))))))) else (toSigned .w32 ((p_0) % (4294967296 : ℤ))))) =
      e_input_seqlen_q [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ))] := by
    have h := H.h_pre_9 _ (Finset.mem_Ico.mpr ⟨H.h_inView_0, H.h_inView_1⟩)
    by_cases h40 : p_40 = 0
    · by_cases h16 : p_16 = 0
      · simp only [h40, h16, not_true_eq_false, ↓reduceIte] at h ⊢; exact h
      · simp only [h40, h16, not_true_eq_false, not_false_eq_true, ↓reduceIte] at h ⊢; exact h.2.2
    · simp only [h40, not_false_eq_true, ↓reduceIte] at h ⊢; exact h.2
  rw [hsq, H.h_pre_11, H.h_pre_12]
  simp only [aux_p154_iff H]

/-- Spec stage 1: `spec.initNorm` -/
private lemma stage_s_1 :
    ((max (0 : ℤ) (((if ((if ((toSigned .w64 (p_154)) ≠ (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) = (1 : ℤ)) then ((if (¬ (p_40 = (0 : ℤ))) then (toSigned .w32 (mem_32 ((p_40 + (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) * (4 : ℤ)))))) else (if (¬ (p_16 = (0 : ℤ))) then ((toSigned .w32 (mem_32 ((p_16 + ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) * (4 : ℤ))))))) else (toSigned .w32 ((p_0) % (4294967296 : ℤ))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (¬ (p_40 = (0 : ℤ))) then (toSigned .w32 (mem_32 ((p_40 + (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) * (4 : ℤ)))))) else (if (¬ (p_16 = (0 : ℤ))) then ((toSigned .w32 (mem_32 ((p_16 + ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) * (4 : ℤ))))))) else (toSigned .w32 ((p_0) % (4294967296 : ℤ)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) =
    ((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) := by
  rw [aux_idx_eq H, (aux_ctaidX_eq H).2, (aux_tid_eq H).1]
  have h1 : p_40 + (ctaidX * 992 + tid) * 4 = ctaidX * 3968 + tid * 4 + p_40 := by ring
  have h2 : p_16 + (ctaidX * 992 + tid + 1) * 4 = 4 + ctaidX * 3968 + p_16 + tid * 4 := by ring
  have h3 : p_16 + (ctaidX * 992 + tid) * 4 = ctaidX * 3968 + p_16 + tid * 4 := by ring
  rw [h1, h2, h3]
  by_cases h40 : p_40 = 0 <;> by_cases h16 : p_16 = 0 <;>
    simp only [h40, h16, not_true_eq_false, not_false_eq_true, ↓reduceIte]

/-- Spec stage 2: `norm.r0.a.rules0` -/
private lemma stage_s_2 :
    ((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) =
    ((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (tid * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (tid * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (tid * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (tid * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (tid * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (tid * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) := by
  rw [(aux_tid_eq H).1]

/-- Spec stage 3: `norm.r0.a.normal0` -/
private lemma stage_s_3 :
    ((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (tid * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (tid * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (tid * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (tid * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (tid * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (tid * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) =
    ((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) := by
  rw [(aux_tid_eq H).1]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) =
    ((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) * e_input_qhead_per_khead) else (e_input_seqlen_q [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ))])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans (stage_s_3 H)))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) =
    ((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) * e_input_qhead_per_khead) else (e_input_seqlen_q [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ))])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 154 (PtxSem.Semantics.Width.w8))
  let n1 : SymTerm := SymTerm.const (0)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.ne)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n0 n1
  let n3 : SymTerm := SymTerm.const (1)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n2 n3
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 40 (PtxSem.Semantics.Width.w64))
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n5 n1
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n7 n1
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w32))
  let n10 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n9
  let n11 : SymTerm := SymTerm.const (4)
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (3968)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n11 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n7
  let n17 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n18 : SymTerm := SymTerm.const (31)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n19 n11
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n16 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n7
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n24 n20
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n25
  let n27 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n23 n27
  let n29 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n8 n10 n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n20
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n30 n5
  let n32 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n31
  let n33 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n32
  let n34 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n29 n33
  let n35 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 72 (PtxSem.Semantics.Width.w32))
  let n36 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n34 n36
  let n38 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n4 n37 n34
  let n39 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 84 (PtxSem.Semantics.Width.w32))
  let n40 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n38 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n41 n3
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n42 n40
  n43

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 154 (PtxSem.Semantics.Width.w8))
  let n1 : SymTerm := SymTerm.const (0)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.ne)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n0 n1
  let n3 : SymTerm := SymTerm.const (1)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n2 n3
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 40 (PtxSem.Semantics.Width.w64))
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n5 n1
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n7 n1
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w32))
  let n10 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n9
  let n11 : SymTerm := SymTerm.const (4)
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n12
  let n14 : SymTerm := SymTerm.const (3968)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n11 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n16 n7
  let n18 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n19 : SymTerm := SymTerm.const (31)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n18 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n20 n11
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n7
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n25 n21
  let n27 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n26
  let n28 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n27
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n24 n28
  let n30 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n8 n10 n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n21
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n5
  let n33 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n32
  let n34 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n33
  let n35 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n30 n34
  let n36 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 72 (PtxSem.Semantics.Width.w32))
  let n37 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n35 n37
  let n39 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n4 n38 n35
  let n40 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 84 (PtxSem.Semantics.Width.w32))
  let n41 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n39 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n42 n3
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n43 n41
  n44

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.Out1_Write3_Site219
