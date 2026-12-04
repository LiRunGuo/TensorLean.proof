import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 2 (site 216): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 5, lifted cells: 0
- Kernel steps: 15, Spec steps: 28, Join steps: 1
- Replay plan: 6 obligations, 5 condRules, 5 kernel stages, 0 spec stages -/

namespace FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.Write2_Site216
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_80 p_48 p_24 p_56 p_4 ctaidX tid p_32 p_8 p_96 p_64 p_154 p_40 p_16 p_0 p_72 p_84 p_68 p_76 ctaidZ ctaidY nctaidX p_136 nctaidY nctaidZ ntidX ntidY ntidZ p_128 p_120 p_144 : ℤ)
    (e_sz_B : ℤ)
    (e_input_num_splits_static : ℤ)
    (e_input_seqlen_k : List ℤ → ℤ)
    (e_input_kBlockN : ℤ)
    (e_input_packgqa : ℤ)
    (e_input_seqlen_q : List ℤ → ℤ)
    (e_input_qhead_per_khead : ℤ)
    (e_input_kBlockM : ℤ)
    (e_input_num_head : ℤ)
    (e_input_num_sm : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_183 : ℤ → ℤ → ℤ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_input_num_splits_static_nonneg : (0 : ℤ) ≤ e_input_num_splits_static
  h_e_input_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen_k xs
  h_e_input_kBlockN_nonneg : (0 : ℤ) ≤ e_input_kBlockN
  h_e_input_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen_q xs
  h_e_input_qhead_per_khead_nonneg : (0 : ℤ) ≤ e_input_qhead_per_khead
  h_e_input_kBlockM_nonneg : (0 : ℤ) ≤ e_input_kBlockM
  h_e_input_num_head_nonneg : (0 : ℤ) ≤ e_input_num_head
  h_e_input_num_sm_nonneg : (0 : ℤ) ≤ e_input_num_sm
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (32 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_p_80_lo : (0 : ℤ) ≤ p_80
  h_p_80_hi : p_80 < (4294967296 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (18446744073709551616 : ℤ)
  h_p_24_lo : (0 : ℤ) ≤ p_24
  h_p_24_hi : p_24 < (18446744073709551616 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (18446744073709551616 : ℤ)
  h_p_4_lo : (0 : ℤ) ≤ p_4
  h_p_4_hi : p_4 < (4294967296 : ℤ)
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_32_lo : (0 : ℤ) ≤ p_32
  h_p_32_hi : p_32 < (18446744073709551616 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (4294967296 : ℤ)
  h_p_64_lo : (0 : ℤ) ≤ p_64
  h_p_64_hi : p_64 < (4294967296 : ℤ)
  h_p_154_lo : (0 : ℤ) ≤ p_154
  h_p_154_hi : p_154 < (256 : ℤ)
  h_p_40_lo : (0 : ℤ) ≤ p_40
  h_p_40_hi : p_40 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (18446744073709551616 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (4294967296 : ℤ)
  h_p_84_lo : (0 : ℤ) ≤ p_84
  h_p_84_hi : p_84 < (4294967296 : ℤ)
  h_p_68_lo : (0 : ℤ) ≤ p_68
  h_p_68_hi : p_68 < (4294967296 : ℤ)
  h_p_76_lo : (0 : ℤ) ≤ p_76
  h_p_76_hi : p_76 < (4294967296 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_p_136_lo : (0 : ℤ) ≤ p_136
  h_p_136_hi : p_136 < (18446744073709551616 : ℤ)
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
  h_assert_0 : ((0 : ℤ) ≤ (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))
  h_assert_1 : ((cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) < (4294967296 : ℤ))
  h_assert_2 : ((¬ ((0 : ℤ) < e_input_num_splits_static)) ∨ ((1 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) then ((cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) - (4294967296 : ℤ)) else (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))
  h_assert_3 : ((¬ ((0 : ℤ) < e_input_num_splits_static)) ∨ ((if ((2147483648 : ℤ) ≤ (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) then ((cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) - (4294967296 : ℤ)) else (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) ≤ e_input_num_splits_static))
  h_assert_4 : (let _s0 : ℤ := (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)));
    let _s1 : ℤ := (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid));
    let _s2 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ))));
    ((¬ (((0 : ℤ) ≤ _s0) ∧ (_s0 < e_sz_B))) ∨ ((¬ ((tid % (32 : ℤ)) < (31 : ℤ))) ∨ ((if ((2147483648 : ℤ) ≤ _s1) then (_s1 - (4294967296 : ℤ)) else _s1) = (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN) + _s2) - (1 : ℤ)) / _s2)) (e_input_num_splits_static))) ((1 : ℤ))))))))
  h_assert_5 : ((1 : ℤ) ≤ (((cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))))
  h_assert_6 : ((((cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) ≤ e_input_num_splits_static)
  h_assert_7 : (let _s0 : ℤ := ((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ)));
    let _s1 : ℤ := (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ))));
    let _s2 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((e_input_num_head) : ℤ) : ℝ)) * ((((11 : ℤ)) : ℤ) : ℝ)) / ((((e_input_num_sm) : ℤ) : ℝ) * ((((10 : ℤ)) : ℤ) : ℝ)))));
    ((¬ (_s0 < e_sz_B)) ∨ ((¬ (((tid) % (32 : ℤ)) < (31 : ℤ))) ∨ (((_s1 - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ _s1) then (0 : ℤ) else (4294967296 : ℤ))) = (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN) + _s2) - (1 : ℤ)) / _s2)) (e_input_num_splits_static))) ((1 : ℤ))))))))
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
  h_pre_12 : ((toSigned .w32 ((p_96) % (4294967296 : ℤ))) = e_input_kBlockN)
  h_pre_13 : ((toSigned .w32 ((p_72) % (4294967296 : ℤ))) = e_input_qhead_per_khead)
  h_pre_14 : ((toSigned .w32 ((p_68) % (4294967296 : ℤ))) = e_input_num_head)
  h_pre_15 : ((toSigned .w32 ((p_76) % (4294967296 : ℤ))) = e_input_num_sm)
  h_pre_16 : ((toSigned .w32 ((p_80) % (4294967296 : ℤ))) = e_input_num_splits_static)
  h_pre_17 : (p_154 = (if e_input_packgqa = (1 : ℤ) then (1 : ℤ) else 0))
  h_pre_18 : ((toSigned .w32 ((p_64) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_19 : (p_136 = (0 : ℤ))
  h_pre_20 : ((toSigned .w32 ((p_64) % (4294967296 : ℤ))) ≤ (31 : ℤ))
  h_pre_21 : (((((((toSigned .w32 ((p_64) % (4294967296 : ℤ))) + (991 : ℤ)) / (992 : ℤ)) - (1 : ℤ)) * (992 : ℤ)) + (32 : ℤ)) ≤ (2147483648 : ℤ))
  h_pre_22 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) + (991 : ℤ)) / (992 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_23 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (32 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_24 : (ntidX = (32 : ℤ))
  h_pre_25 : (ntidY = (1 : ℤ))
  h_pre_26 : (ntidZ = (1 : ℤ))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_128 + (j_0 * (4 : ℤ)))) ∧ (((p_128 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_120 + (j_0 * (4 : ℤ)))) ∧ (((p_120 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_29 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_136 + (j_0 * (4 : ℤ)))) ∧ (((p_136 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_30 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_144 + (j_0 * (4 : ℤ)))) ∧ (((p_144 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_31 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_40 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_40 + (j_0 * (4 : ℤ)))) ∧ (((p_40 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_16 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_16 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_16 + (j_0 * (4 : ℤ)))) ∧ (((p_16 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_32 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_48 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_48 + (j_0 * (4 : ℤ)))) ∧ (((p_48 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (if (¬ (p_56 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_56 + (j_0 * (4 : ℤ)))) ∧ (((p_56 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))) else (if (¬ (p_24 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_24 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_24 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_24 + (j_0 * (4 : ℤ)))) ∧ (((p_24 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (if (¬ (p_56 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_56 + (j_0 * (4 : ℤ)))) ∧ (((p_56 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))) else (if (¬ (p_56 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_56 + (j_0 * (4 : ℤ)))) ∧ (((p_56 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {p_80 p_48 p_24 p_56 p_4 ctaidX tid p_32 p_8 p_96 p_64 p_154 p_40 p_16 p_0 p_72 p_84 p_68 p_76 ctaidZ ctaidY nctaidX p_136 nctaidY nctaidZ ntidX ntidY ntidZ p_128 p_120 p_144 : ℤ}
  {e_sz_B : ℤ}
  {e_input_num_splits_static : ℤ}
  {e_input_seqlen_k : List ℤ → ℤ}
  {e_input_kBlockN : ℤ}
  {e_input_packgqa : ℤ}
  {e_input_seqlen_q : List ℤ → ℤ}
  {e_input_qhead_per_khead : ℤ}
  {e_input_kBlockM : ℤ}
  {e_input_num_head : ℤ}
  {e_input_num_sm : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_183 : ℤ → ℤ → ℤ}
  (H : CertHyps p_80 p_48 p_24 p_56 p_4 ctaidX tid p_32 p_8 p_96 p_64 p_154 p_40 p_16 p_0 p_72 p_84 p_68 p_76 ctaidZ ctaidY nctaidX p_136 nctaidY nctaidZ ntidX ntidY ntidZ p_128 p_120 p_144 e_sz_B e_input_num_splits_static e_input_seqlen_k e_input_kBlockN e_input_packgqa e_input_seqlen_q e_input_qhead_per_khead e_input_kBlockM e_input_num_head e_input_num_sm mem_32 memReal_32 cut_183)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 :
    (((ctaidZ * (140737488355328 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidZ * (140737488355328 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) % (18446744073709551616 : ℤ)) = ((ctaidZ * (140737488355328 : ℤ)) + ctaidX)) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    (((ctaidY * (2147483648 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidY * (2147483648 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_6 (hg_0 : ¬ ((toSigned .w32 (p_80)) = (1 : ℤ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) := by
  recon_cert_int

private lemma aux_p80_eq : toSigned .w32 (p_80 % (4294967296 : ℤ)) = p_80 ∧ toSigned .w32 p_80 = p_80 ∧ p_80 = e_input_num_splits_static := by
  have hmod : p_80 % (4294967296 : ℤ) = p_80 := Int.emod_eq_of_lt H.h_p_80_lo H.h_p_80_hi
  have h1 := H.h_pre_16
  rw [hmod] at h1
  have hpos := H.h_pre_5
  have hlo := H.h_p_80_lo
  have hhi := H.h_p_80_hi
  have hts : toSigned .w32 p_80 = p_80 := by
    unfold toSigned at h1 ⊢; simp only [Width.bits] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
  rw [hmod]
  exact ⟨hts, hts, hts ▸ h1⟩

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

private lemma aux_seqlen_q (j_0 : ℤ) (hj : j_0 ∈ Finset.Ico (0 : ℤ) e_sz_B) :
    (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) =
    e_input_seqlen_q [j_0] := by
  have h := H.h_pre_9 j_0 hj
  by_cases h40 : p_40 = 0
  · by_cases h16 : p_16 = 0
    · simp only [h40, h16, ↓reduceIte, not_true_eq_false] at h ⊢; exact h
    · simp only [h40, h16, ↓reduceIte, not_true_eq_false, not_false_eq_true] at h ⊢
      have ha : (4 : ℤ) + p_16 + j_0 * 4 = p_16 + (j_0 + 1) * 4 := by ring
      rw [ha]; exact h.2.2
  · simp only [h40, ↓reduceIte, not_false_eq_true] at h ⊢
    have ha : j_0 * 4 + p_40 = p_40 + j_0 * 4 := by ring
    rw [ha]; exact h.2

private lemma aux_seqlen_k (j_0 : ℤ) (hj : j_0 ∈ Finset.Ico (0 : ℤ) e_sz_B) :
    ((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) =
    e_input_seqlen_k [j_0] := by
  have h := H.h_pre_10 j_0 hj
  have ha24 : (4 : ℤ) + p_24 + j_0 * 4 = p_24 + (j_0 + 1) * 4 := by ring
  have ha32a : (4 : ℤ) + j_0 * 4 + p_32 = p_32 + (j_0 + 1) * 4 := by ring
  have ha32b : j_0 * 4 + p_32 = p_32 + j_0 * 4 := by ring
  by_cases h48 : p_48 = 0 <;> by_cases h24 : p_24 = 0 <;> by_cases h56 : p_56 = 0 <;> by_cases h32 : p_32 = 0 <;>
    simp only [h48, h24, h56, h32, ↓reduceIte, not_true_eq_false, not_false_eq_true, sub_zero, ha24, ha32a, ha32b] at h ⊢
  all_goals first | exact h | exact h.2 | exact h.2.2 | exact h.2.2.2 | exact h.2.2.2.2 | exact h.2.2.2.2.2

private lemma aux_s0_eq :
    (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ))))) =
    (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ)))) := by
  have hB : toSigned .w32 (p_64 % (4294967296 : ℤ)) % (18446744073709551616 : ℤ) = e_sz_B := by
    rw [H.h_pre_18]; exact Int.emod_eq_of_lt H.h_e_sz_B_nonneg (by have := H.h_pre_20; rw [H.h_pre_18] at this; omega)
  have hNH : toSigned .w32 (p_68 % (4294967296 : ℤ)) % (18446744073709551616 : ℤ) = e_input_num_head := by
    have hlt : toSigned .w32 (p_68 % (4294967296 : ℤ)) < (2147483648 : ℤ) := by
      unfold toSigned; simp only [Width.bits]; have := Int.emod_lt_of_pos p_68 (by decide : (0 : ℤ) < 4294967296); split_ifs <;> omega
    rw [H.h_pre_14] at hlt ⊢; exact Int.emod_eq_of_lt H.h_e_input_num_head_nonneg (by omega)
  have hNSM : toSigned .w32 (p_76 % (4294967296 : ℤ)) % (18446744073709551616 : ℤ) = e_input_num_sm := by
    have hlt : toSigned .w32 (p_76 % (4294967296 : ℤ)) < (2147483648 : ℤ) := by
      unfold toSigned; simp only [Width.bits]; have := Int.emod_lt_of_pos p_76 (by decide : (0 : ℤ) < 4294967296); split_ifs <;> omega
    rw [H.h_pre_15] at hlt ⊢; exact Int.emod_eq_of_lt H.h_e_input_num_sm_nonneg (by omega)
  have hpack : ((if toSigned .w64 p_154 ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) ↔ (e_input_packgqa = (1 : ℤ)) := by
    have h154 : toSigned .w64 p_154 = p_154 := by
      have := H.h_p_154_lo; have := H.h_p_154_hi; unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    rw [h154, H.h_pre_17]; split_ifs <;> simp_all
  rw [hB, hNH, hNSM]
  congr 1
  have hsum :
      (∑ j_0 ∈ Finset.Ico (0 : ℤ) e_sz_B,
        (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ)))))) =
      (∑ j_0 ∈ Finset.Ico (0 : ℤ) e_sz_B,
        (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN))) := by
    refine Finset.sum_congr rfl fun j_0 hj => ?_
    rw [aux_seqlen_q H j_0 hj, aux_seqlen_k H j_0 hj, H.h_pre_11, H.h_pre_12, H.h_pre_13]
    simp only [hpack]
  rw [hsum]
  ring

/-- equalBy intEq () -/
private lemma obl_join_17 :
    (let _s0 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    let _s1 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    ((if (p_80 = (1 : ℤ)) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) + _s0) - (1 : ℤ)) / _s0)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ)))) = (if ((toSigned .w32 ((p_80) % (4294967296 : ℤ))) = (1 : ℤ)) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) + _s1) - (1 : ℤ)) / _s1)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ)))))) := by
  intro _s0 _s1
  have hs : _s0 = _s1 := rfl
  rw [hs, (aux_p80_eq H).1, (aux_ctaidX_eq H).2, add_comm (ctaidX * (3968 : ℤ)) p_48]

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((ctaidZ * (140737488355328 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidZ * (140737488355328 : ℤ))) := by
  recon_rule_step [obl_rule_2 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) % (18446744073709551616 : ℤ)) = ((ctaidZ * (140737488355328 : ℤ)) + ctaidX)) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    (((ctaidY * (2147483648 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidY * (2147483648 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_3 :
    (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_4 (hg_0 : ¬ ((toSigned .w32 (p_80)) = (1 : ℤ))) :
    (((tid) % (32 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_6 H hg_0]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (1 : ℤ) else (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) =
    (if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (1 : ℤ) else (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (1 : ℤ) else (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ))))) =
    (if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (1 : ℤ) else (cut_183 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

/-- Kernel stage 2: `norm.r0.a.rules0` -/
private lemma stage_k_2 :
    (if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (1 : ℤ) else (cut_183 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ))))) =
    (if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (1 : ℤ) else (cut_183 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) := by
  recon_apply_rules [rule_step_4 H]

/-- Kernel stage 3: `norm.r0.a.normal0` -/
private lemma stage_k_3 :
    (if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (1 : ℤ) else (cut_183 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) =
    (if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (1 : ℤ) else (cut_183 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ))))) := by
  recon_stage_normal

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (let _s0 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    (if (p_80 = (1 : ℤ)) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) + _s0) - (1 : ℤ)) / _s0)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ))))) =
    (let _s0 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    (if ((toSigned .w32 ((p_80) % (4294967296 : ℤ))) = (1 : ℤ)) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) + _s0) - (1 : ℤ)) / _s0)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ))))) :=
  obl_join_17 H

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    (let _s0 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    (if ((toSigned .w32 ((p_80) % (4294967296 : ℤ))) = (1 : ℤ)) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) + _s0) - (1 : ℤ)) / _s0)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ))))) =
    (let _s0 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ))));
    (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) (((e_input_seqlen_k [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN) + _s0) - (1 : ℤ)) / _s0)) (e_input_num_splits_static))) ((1 : ℤ))))) := by
  have hs0 := aux_s0_eq H
  have hcx := aux_ctaidX_eq H
  have htid := (aux_tid_eq H).1
  have hB31 : ¬ ((992 : ℤ) < e_sz_B) := by have := H.h_pre_20; rw [H.h_pre_18] at this; omega
  have hidx_eq : ((toSigned .w32 (ctaidX % (4294967296 : ℤ))) * (992 : ℤ) + tid) % (18446744073709551616 : ℤ) =
      ctaidX * (992 : ℤ) + tid := by
    rw [hcx.1]; exact Int.emod_eq_of_lt (by have := H.h_ctaidX_lo; have := H.htid_lo; omega)
      (by have := H.h_ctaidX_hi; have := H.htid_hi; omega)
  have hidx_mem : ctaidX * (992 : ℤ) + tid ∈ Finset.Ico (0 : ℤ) e_sz_B := by
    rw [Finset.mem_Ico]
    have h1 := H.h_inView_1; rw [hidx_eq] at h1
    exact ⟨by have := H.h_ctaidX_lo; have := H.htid_lo; omega, h1⟩
  have hsk := aux_seqlen_k H (ctaidX * (992 : ℤ) + tid) hidx_mem
  dsimp only
  rw [hs0, hcx.2, htid, hidx_eq, H.h_pre_16, H.h_pre_12]
  simp only [hB31, false_or]
  have hr1 : ctaidX * (3968 : ℤ) + p_56 + tid * (4 : ℤ) = p_56 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr2 : p_48 + ctaidX * (3968 : ℤ) + tid * (4 : ℤ) = p_48 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr3 : (4 : ℤ) + p_24 + ctaidX * (3968 : ℤ) + tid * (4 : ℤ) = (4 : ℤ) + p_24 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr4 : p_24 + ctaidX * (3968 : ℤ) + tid * (4 : ℤ) = p_24 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr5 : ∀ x : ℤ, ctaidX * (3968 : ℤ) + x + tid * (4 : ℤ) = x + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := fun x => by ring
  have hr6 : (4 : ℤ) + ctaidX * (3968 : ℤ) + tid * (4 : ℤ) + p_32 = (4 : ℤ) + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) + p_32 := by ring
  have hr7 : ctaidX * (3968 : ℤ) + tid * (4 : ℤ) + p_32 = (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) + p_32 := by ring
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hsk]

/-- Kernel stage 4: `substituteDefinitions` -/
private lemma stage_k_4 :
    (if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (1 : ℤ) else (cut_183 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ))))) =
    (let _s0 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    (if (p_80 = (1 : ℤ)) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) + _s0) - (1 : ℤ)) / _s0)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ))))) := by
  refine Eq.trans ?_ ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H)).symm
  have h80 := aux_p80_eq H
  have hcx := aux_ctaidX_eq H
  have htid := aux_tid_eq H
  have hidx_eq : ((toSigned .w32 (ctaidX % (4294967296 : ℤ))) * (992 : ℤ) + tid) % (18446744073709551616 : ℤ) =
      ctaidX * (992 : ℤ) + tid := by
    rw [hcx.1]; exact Int.emod_eq_of_lt (by have := H.h_ctaidX_lo; have := H.htid_lo; omega)
      (by have := H.h_ctaidX_hi; have := H.htid_hi; omega)
  have hidx_lt : ctaidX * (992 : ℤ) + tid < e_sz_B := by
    have := H.h_inView_1; rwa [hidx_eq] at this
  have ha7 := H.h_assert_7
  have ha5 := H.h_assert_5
  have ha1 := H.h_assert_1
  have hr5 := obl_rule_5 H
  dsimp only at ha7 ⊢
  rw [hr5] at ha1
  rw [hr5, htid.1] at ha7 ha5
  have hcut_lt : ¬ ((2147483648 : ℤ) ≤ cut_183 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) tid) := by
    intro hge; rw [if_pos hge] at ha5; omega
  rcases ha7 with hbad | hbad | hcut_eq
  · exact absurd hidx_lt hbad
  · exact absurd htid.2 hbad
  · rw [if_neg hcut_lt] at hcut_eq
    have hcut_simp : cut_183 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) tid =
        (cut_183 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) tid - (4294967296 : ℤ)) + (4294967296 : ℤ) := by ring
    rw [h80.2.1, h80.2.2, htid.1, hidx_eq, hcut_simp, hcut_eq]
    have hB31 : ¬ ((992 : ℤ) < e_sz_B) := by have := H.h_pre_20; rw [H.h_pre_18] at this; omega
    simp only [hB31, false_or]
    have hceil_eq :
        Int.ceil (((((((∑ j_0 ∈ Finset.Ico (0 : ℤ) e_sz_B, (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN))) : ℤ) : ℝ) * ((e_input_num_head : ℤ) : ℝ)) * (((11 : ℤ) : ℤ) : ℝ)) / (((e_input_num_sm : ℤ) : ℝ) * (((10 : ℤ) : ℤ) : ℝ)))) =
        Int.ceil (((((((∑ j_0 ∈ Finset.Ico (0 : ℤ) e_sz_B, (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN))) : ℤ) : ℝ) * ((((11 : ℤ) : ℤ) : ℝ) / (((10 : ℤ) : ℤ) : ℝ))) * ((e_input_num_head : ℤ) : ℝ)) / ((e_input_num_sm : ℤ) : ℝ))) := by
      congr 1; ring
    rw [hceil_eq]
    split_ifs <;> rfl

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (1 : ℤ) else (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) =
    (let _s0 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    (if (p_80 = (1 : ℤ)) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) + _s0) - (1 : ℤ)) / _s0)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (1 : ℤ) else (cut_183 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) =
    (let _s0 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ))));
    (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) (((e_input_seqlen_k [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN) + _s0) - (1 : ℤ)) / _s0)) (e_input_num_splits_static))) ((1 : ℤ))))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 80 (PtxSem.Semantics.Width.w32))
  let n1 : SymTerm := SymTerm.const (1)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n0 n1
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 48 (PtxSem.Semantics.Width.w64))
  let n4 : SymTerm := SymTerm.const (0)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n3 n4
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 24 (PtxSem.Semantics.Width.w64))
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 56 (PtxSem.Semantics.Width.w64))
  let n8 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n5 n6 n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n8 n4
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n7 n4
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 4 (PtxSem.Semantics.Width.w32))
  let n12 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n11
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n14 : SymTerm := SymTerm.const (3968)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n7
  let n17 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n18 : SymTerm := SymTerm.const (31)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n18
  let n20 : SymTerm := SymTerm.const (4)
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n19 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n16 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n12 n24
  let n26 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n10 n12 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n3
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n27 n21
  let n29 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n28
  let n30 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n29
  let n31 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n5 n26 n30
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n20 n6
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n32 n15
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n21
  let n35 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n34
  let n36 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n6 n15
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n37 n21
  let n39 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n38
  let n40 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n36 n40
  let n42 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n10 n36 n41
  let n43 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n5 n42 n30
  let n44 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n10 n6 n7
  let n45 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n5 n44 n7
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n45
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n46 n21
  let n48 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n47
  let n49 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n48
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n43 n49
  let n51 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n31 n50
  let n52 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 32 (PtxSem.Semantics.Width.w64))
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n52 n4
  let n54 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n55 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n54
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n20 n15
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n56 n21
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n57 n52
  let n59 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n58
  let n60 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n59
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n21
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n61 n52
  let n63 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n62
  let n64 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n63
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n60 n64
  let n66 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n53 n55 n65
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n51 n66
  let n68 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 96 (PtxSem.Semantics.Width.w32))
  let n69 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n68
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n67 n69
  let n71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n70 n1
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n71 n69
  let n73 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 64 (PtxSem.Semantics.Width.w32))
  let n74 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n73
  let n75 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 154 (PtxSem.Semantics.Width.w8))
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.ne)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n75 n4
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n76 n1
  let n78 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 40 (PtxSem.Semantics.Width.w64))
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n78 n4
  let n80 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n80 n4
  let n82 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w32))
  let n83 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n82
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n20 n80
  let n85 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n85 n20
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n84 n86
  let n88 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n87
  let n89 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n88
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n80 n86
  let n91 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n90
  let n92 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n91
  let n93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n89 n92
  let n94 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n81 n83 n93
  let n95 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n86 n78
  let n96 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n95
  let n97 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n96
  let n98 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n79 n94 n97
  let n99 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 72 (PtxSem.Semantics.Width.w32))
  let n100 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n99
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n98 n100
  let n102 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n77 n101 n98
  let n103 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 84 (PtxSem.Semantics.Width.w32))
  let n104 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n103
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n102 n104
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n105 n1
  let n107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n106 n104
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n86
  let n109 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n108
  let n110 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n109
  let n111 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n12 n110
  let n112 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n10 n12 n111
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n3 n86
  let n114 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n113
  let n115 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n114
  let n116 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n5 n112 n115
  let n117 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n32 n86
  let n118 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n117
  let n119 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n118
  let n120 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n6 n86
  let n121 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n120
  let n122 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n121
  let n123 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n119 n122
  let n124 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n10 n119 n123
  let n125 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n5 n124 n115
  let n126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n45 n86
  let n127 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n126
  let n128 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n127
  let n129 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n125 n128
  let n130 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n116 n129
  let n131 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n20 n86
  let n132 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n131 n52
  let n133 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n132
  let n134 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n133
  let n135 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n86 n52
  let n136 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n135
  let n137 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n136
  let n138 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n134 n137
  let n139 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n53 n55 n138
  let n140 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n130 n139
  let n141 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n140 n69
  let n142 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n141 n1
  let n143 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n142 n69
  let n144 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n107 n143
  let n145 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n4 n74 n144
  let n146 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n145
  let n147 : SymTerm := SymTerm.const (11)
  let n148 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n147
  let n149 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n146 n148
  let n150 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 68 (PtxSem.Semantics.Width.w32))
  let n151 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n150
  let n152 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n151
  let n153 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n149 n152
  let n154 : SymTerm := SymTerm.const (10)
  let n155 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n154
  let n156 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 76 (PtxSem.Semantics.Width.w32))
  let n157 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n156
  let n158 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n157
  let n159 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n155 n158
  let n160 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n153 n159
  let n161 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.roundInt (PtxSem.Semantics.IRnd.rp)) n160
  let n162 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n72 n161
  let n163 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n162 n1
  let n164 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n163 n161
  let n165 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n0
  let n166 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n164 n165
  let n167 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n166 n1
  let n168 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n2 n1 n167
  n168

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 80 (PtxSem.Semantics.Width.w32))
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n0
  let n2 : SymTerm := SymTerm.const (1)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n1 n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 48 (PtxSem.Semantics.Width.w64))
  let n5 : SymTerm := SymTerm.const (0)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n4 n5
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 24 (PtxSem.Semantics.Width.w64))
  let n8 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 56 (PtxSem.Semantics.Width.w64))
  let n9 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n7 n8
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n9 n5
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n8 n5
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 4 (PtxSem.Semantics.Width.w32))
  let n13 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n12
  let n14 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n15 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n14
  let n16 : SymTerm := SymTerm.const (3968)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n8
  let n19 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n20 : SymTerm := SymTerm.const (31)
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n19 n20
  let n22 : SymTerm := SymTerm.const (4)
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n21 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n18 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n13 n26
  let n28 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n11 n13 n27
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n17
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n29 n23
  let n31 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n30
  let n32 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n31
  let n33 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n28 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n22 n7
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n34 n17
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n35 n23
  let n37 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n36
  let n38 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n17
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n39 n23
  let n41 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n38 n42
  let n44 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n11 n38 n43
  let n45 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n44 n32
  let n46 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n11 n7 n8
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n46 n8
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n47
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n48 n23
  let n50 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n49
  let n51 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n50
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n45 n51
  let n53 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n10 n33 n52
  let n54 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 32 (PtxSem.Semantics.Width.w64))
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n54 n5
  let n56 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n57 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n56
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n22 n17
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n58 n23
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n59 n54
  let n61 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n60
  let n62 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n61
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n23
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n63 n54
  let n65 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n64
  let n66 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n65
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n62 n66
  let n68 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n55 n57 n67
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n53 n68
  let n70 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 96 (PtxSem.Semantics.Width.w32))
  let n71 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n70
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n69 n71
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n72 n2
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n73 n71
  let n75 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 64 (PtxSem.Semantics.Width.w32))
  let n76 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n75
  let n77 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 154 (PtxSem.Semantics.Width.w8))
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.ne)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n77 n5
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n78 n2
  let n80 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 40 (PtxSem.Semantics.Width.w64))
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n80 n5
  let n82 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n82 n5
  let n84 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w32))
  let n85 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n84
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n22 n82
  let n87 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n87 n22
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n86 n88
  let n90 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n89
  let n91 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n90
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n82 n88
  let n93 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n92
  let n94 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n93
  let n95 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n91 n94
  let n96 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n83 n85 n95
  let n97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n88 n80
  let n98 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n97
  let n99 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n98
  let n100 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n81 n96 n99
  let n101 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 72 (PtxSem.Semantics.Width.w32))
  let n102 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n101
  let n103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n100 n102
  let n104 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n79 n103 n100
  let n105 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 84 (PtxSem.Semantics.Width.w32))
  let n106 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n105
  let n107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n104 n106
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n107 n2
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n108 n106
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n88
  let n111 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n110
  let n112 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n111
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n13 n112
  let n114 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n11 n13 n113
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n88
  let n116 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n115
  let n117 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n116
  let n118 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n114 n117
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n34 n88
  let n120 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n119
  let n121 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n120
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n88
  let n123 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n122
  let n124 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n123
  let n125 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n121 n124
  let n126 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n11 n121 n125
  let n127 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n126 n117
  let n128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n47 n88
  let n129 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n128
  let n130 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n129
  let n131 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n127 n130
  let n132 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n10 n118 n131
  let n133 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n22 n88
  let n134 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n133 n54
  let n135 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n134
  let n136 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n135
  let n137 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n88 n54
  let n138 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n137
  let n139 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n138
  let n140 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n136 n139
  let n141 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n55 n57 n140
  let n142 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n132 n141
  let n143 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n142 n71
  let n144 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n143 n2
  let n145 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n144 n71
  let n146 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n109 n145
  let n147 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n5 n76 n146
  let n148 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n147
  let n149 : SymTerm := SymTerm.const (11)
  let n150 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n149
  let n151 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n148 n150
  let n152 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 68 (PtxSem.Semantics.Width.w32))
  let n153 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n152
  let n154 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n153
  let n155 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n151 n154
  let n156 : SymTerm := SymTerm.const (10)
  let n157 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n156
  let n158 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 76 (PtxSem.Semantics.Width.w32))
  let n159 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n158
  let n160 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n159
  let n161 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n157 n160
  let n162 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n155 n161
  let n163 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.roundInt (PtxSem.Semantics.IRnd.rp)) n162
  let n164 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n74 n163
  let n165 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n164 n2
  let n166 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n165 n163
  let n167 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n166 n1
  let n168 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n167 n2
  let n169 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n3 n2 n168
  n169

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.Write2_Site216
