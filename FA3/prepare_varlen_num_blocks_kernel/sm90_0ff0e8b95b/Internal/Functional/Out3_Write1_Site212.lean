import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 3 write 1 (site 212): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 5, lifted cells: 0
- Kernel steps: 24, Spec steps: 52, Join steps: 1
- Replay plan: 14 obligations, 13 condRules, 5 kernel stages, 0 spec stages -/

namespace FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.Out3_Write1_Site212
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_80 p_48 p_24 p_56 p_4 ctaidX tid p_32 p_8 p_96 p_64 p_154 p_40 p_16 p_0 p_72 p_84 p_68 p_76 p_156 ctaidZ ctaidY p_144 nctaidX p_136 nctaidY nctaidZ ntidX ntidY ntidZ p_128 p_120 : ℤ)
    (e_input_seqlen_k : List ℤ → ℤ)
    (e_input_kBlockN : ℤ)
    (e_sz_B : ℤ)
    (e_input_num_splits_static : ℤ)
    (e_input_packgqa : ℤ)
    (e_input_seqlen_q : List ℤ → ℤ)
    (e_input_qhead_per_khead : ℤ)
    (e_input_kBlockM : ℤ)
    (e_input_num_head : ℤ)
    (e_input_num_sm : ℤ)
    (e_input_max_kvblocks_in_l2 : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_140 : ℤ → ℤ → ℤ)
    (cut_185 : ℤ → ℤ → ℤ) : Prop where
  h_e_input_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen_k xs
  h_e_input_kBlockN_nonneg : (0 : ℤ) ≤ e_input_kBlockN
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_input_num_splits_static_nonneg : (0 : ℤ) ≤ e_input_num_splits_static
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
  h_p_156_lo : (0 : ℤ) ≤ p_156
  h_p_156_hi : p_156 < (4294967296 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_p_144_lo : (0 : ℤ) ≤ p_144
  h_p_144_hi : p_144 < (18446744073709551616 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (tid)) = (31 : ℤ)) ∨ ((toSigned .w32 (((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((((ctaidX * (992 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) ≥ (toSigned .w32 (p_64)))))
  h_guard_1 : (¬ ((toSigned .w64 (p_144)) = (0 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_assert_0 : ((0 : ℤ) ≤ (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))
  h_assert_1 : ((cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) < (4294967296 : ℤ))
  h_assert_2 : ((¬ ((¬ (((toSigned .w32 (((tid) % (32 : ℤ)))) = (31 : ℤ)) ∨ ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (31 : ℤ)) + ((((BitVec.ofNat 32 ((((tid) % (32 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((((ctaidX * (992 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)))) ≥ (toSigned .w32 (p_64))))) ∧ ((((0 : ℤ) ≤ (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))) ∧ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ))) < e_sz_B)) ∧ ((tid % (32 : ℤ)) < (31 : ℤ))))) ∨ ((cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) = (((max (0 : ℤ) (((e_input_seqlen_k [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN) % (4294967296 : ℤ))))
  h_assert_3 : ((¬ (((0 : ℤ) ≤ (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))) ∧ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ))) < e_sz_B))) ∨ ((¬ ((tid % (32 : ℤ)) < (31 : ℤ))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) then ((cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) - (4294967296 : ℤ)) else (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) = ((max (0 : ℤ) (((e_input_seqlen_k [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN))))
  h_assert_4 : ((0 : ℤ) ≤ (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))
  h_assert_5 : ((cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) < (4294967296 : ℤ))
  h_assert_6 : (let _s0 : ℤ := (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)));
    let _s1 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN);
    let _s2 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ))));
    let _s3 : ℤ := (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s1 + _s2) - (1 : ℤ)) / _s2)) (e_input_num_splits_static))) ((1 : ℤ))));
    ((¬ ((¬ (((toSigned .w32 (nctaidX)) > (1 : ℤ)) ∨ ((toSigned .w32 (p_80)) = (1 : ℤ)))) ∧ ((((0 : ℤ) ≤ _s0) ∧ (_s0 < e_sz_B)) ∧ ((tid % (32 : ℤ)) < (31 : ℤ))))) ∨ ((cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) = ((((_s1 + _s3) - (1 : ℤ)) / _s3) % (4294967296 : ℤ)))))
  h_assert_7 : (let _s0 : ℤ := (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)));
    let _s1 : ℤ := (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid));
    let _s2 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN);
    let _s3 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ))));
    let _s4 : ℤ := (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s2 + _s3) - (1 : ℤ)) / _s3)) (e_input_num_splits_static))) ((1 : ℤ))));
    ((¬ (((0 : ℤ) ≤ _s0) ∧ (_s0 < e_sz_B))) ∨ ((¬ ((tid % (32 : ℤ)) < (31 : ℤ))) ∨ ((if ((2147483648 : ℤ) ≤ _s1) then (_s1 - (4294967296 : ℤ)) else _s1) = (((_s2 + _s4) - (1 : ℤ)) / _s4)))))
  h_assert_8 : ((¬ ((¬ (((toSigned .w32 (((tid) % (32 : ℤ)))) = (31 : ℤ)) ∨ ((toSigned .w32 ((((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ))) % (4294967296 : ℤ)))) ≥ (toSigned .w32 (p_64))))) ∧ ((((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ))) < e_sz_B) ∧ (((tid) % (32 : ℤ)) < (31 : ℤ))))) ∨ ((cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) = (((max (0 : ℤ) (((e_input_seqlen_k [((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ)))]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN) % (4294967296 : ℤ))))
  h_assert_9 : ((¬ (((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ))) < e_sz_B)) ∨ ((¬ (((tid) % (32 : ℤ)) < (31 : ℤ))) ∨ ((((cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) = ((max (0 : ℤ) (((e_input_seqlen_k [((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ)))]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN))))
  h_assert_10 : (let _s0 : ℤ := ((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ)));
    let _s1 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN);
    let _s2 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((e_input_num_head) : ℤ) : ℝ)) * ((((11 : ℤ)) : ℤ) : ℝ)) / ((((e_input_num_sm) : ℤ) : ℝ) * ((((10 : ℤ)) : ℤ) : ℝ)))));
    let _s3 : ℤ := (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s1 + _s2) - (1 : ℤ)) / _s2)) (e_input_num_splits_static))) ((1 : ℤ))));
    ((¬ ((¬ (((toSigned .w32 (nctaidX)) > (1 : ℤ)) ∨ ((toSigned .w32 (p_80)) = (1 : ℤ)))) ∧ ((_s0 < e_sz_B) ∧ (((tid) % (32 : ℤ)) < (31 : ℤ))))) ∨ ((cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) = ((((_s1 + _s3) - (1 : ℤ)) / _s3) % (4294967296 : ℤ)))))
  h_assert_11 : (let _s0 : ℤ := ((ctaidX * (992 : ℤ)) + ((tid) % (32 : ℤ)));
    let _s1 : ℤ := (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ))));
    let _s2 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN);
    let _s3 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((e_input_num_head) : ℤ) : ℝ)) * ((((11 : ℤ)) : ℤ) : ℝ)) / ((((e_input_num_sm) : ℤ) : ℝ) * ((((10 : ℤ)) : ℤ) : ℝ)))));
    let _s4 : ℤ := (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s2 + _s3) - (1 : ℤ)) / _s3)) (e_input_num_splits_static))) ((1 : ℤ))));
    ((¬ (_s0 < e_sz_B)) ∨ ((¬ (((tid) % (32 : ℤ)) < (31 : ℤ))) ∨ (((_s1 - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ _s1) then (0 : ℤ) else (4294967296 : ℤ))) = (((_s2 + _s4) - (1 : ℤ)) / _s4)))))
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
  h_pre_17 : ((toSigned .w32 ((p_156) % (4294967296 : ℤ))) = e_input_max_kvblocks_in_l2)
  h_pre_18 : (p_154 = (if e_input_packgqa = (1 : ℤ) then (1 : ℤ) else 0))
  h_pre_19 : ((toSigned .w32 ((p_64) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_20 : (p_136 = (0 : ℤ))
  h_pre_21 : ((toSigned .w32 ((p_64) % (4294967296 : ℤ))) ≤ (31 : ℤ))
  h_pre_22 : (((((((toSigned .w32 ((p_64) % (4294967296 : ℤ))) + (991 : ℤ)) / (992 : ℤ)) - (1 : ℤ)) * (992 : ℤ)) + (32 : ℤ)) ≤ (2147483648 : ℤ))
  h_pre_23 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) + (991 : ℤ)) / (992 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_24 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (32 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_25 : (ntidX = (32 : ℤ))
  h_pre_26 : (ntidY = (1 : ℤ))
  h_pre_27 : (ntidZ = (1 : ℤ))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_128 + (j_0 * (4 : ℤ)))) ∧ (((p_128 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_29 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_120 + (j_0 * (4 : ℤ)))) ∧ (((p_120 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_30 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_136 + (j_0 * (4 : ℤ)))) ∧ (((p_136 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_31 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_144 + (j_0 * (4 : ℤ)))) ∧ (((p_144 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_32 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_40 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_40 + (j_0 * (4 : ℤ)))) ∧ (((p_40 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_16 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_16 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_16 + (j_0 * (4 : ℤ)))) ∧ (((p_16 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_33 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_48 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_48 + (j_0 * (4 : ℤ)))) ∧ (((p_48 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (if (¬ (p_56 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_56 + (j_0 * (4 : ℤ)))) ∧ (((p_56 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))) else (if (¬ (p_24 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_24 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_24 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_24 + (j_0 * (4 : ℤ)))) ∧ (((p_24 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (if (¬ (p_56 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_56 + (j_0 * (4 : ℤ)))) ∧ (((p_56 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))) else (if (¬ (p_56 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_56 + (j_0 * (4 : ℤ)))) ∧ (((p_56 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_32 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + (j_0 * (4 : ℤ)))) ∧ (((p_32 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {p_80 p_48 p_24 p_56 p_4 ctaidX tid p_32 p_8 p_96 p_64 p_154 p_40 p_16 p_0 p_72 p_84 p_68 p_76 p_156 ctaidZ ctaidY p_144 nctaidX p_136 nctaidY nctaidZ ntidX ntidY ntidZ p_128 p_120 : ℤ}
  {e_input_seqlen_k : List ℤ → ℤ}
  {e_input_kBlockN : ℤ}
  {e_sz_B : ℤ}
  {e_input_num_splits_static : ℤ}
  {e_input_packgqa : ℤ}
  {e_input_seqlen_q : List ℤ → ℤ}
  {e_input_qhead_per_khead : ℤ}
  {e_input_kBlockM : ℤ}
  {e_input_num_head : ℤ}
  {e_input_num_sm : ℤ}
  {e_input_max_kvblocks_in_l2 : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_140 : ℤ → ℤ → ℤ}
  {cut_185 : ℤ → ℤ → ℤ}
  (H : CertHyps p_80 p_48 p_24 p_56 p_4 ctaidX tid p_32 p_8 p_96 p_64 p_154 p_40 p_16 p_0 p_72 p_84 p_68 p_76 p_156 ctaidZ ctaidY p_144 nctaidX p_136 nctaidY nctaidZ ntidX ntidY ntidZ p_128 p_120 e_input_seqlen_k e_input_kBlockN e_sz_B e_input_num_splits_static e_input_packgqa e_input_seqlen_q e_input_qhead_per_khead e_input_kBlockM e_input_num_head e_input_num_sm e_input_max_kvblocks_in_l2 mem_32 memReal_32 cut_140 cut_185)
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

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)) = p_154) := by
  have hp : p_154 = 0 ∨ p_154 = 1 := by
    have h := H.h_pre_18; split_ifs at h <;> simp [h]
  rcases hp with rfl | rfl <;> decide

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_6 (hg_0 : ((toSigned .w32 (p_80)) = (1 : ℤ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_7 (hg_0 : ¬ ((toSigned .w32 (p_80)) = (1 : ℤ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_8 (hg_0 : ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_9 (hg_0 : ¬ ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_10 (hg_0 : ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_2 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_11 (hg_0 : ¬ ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_2 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_12 (hg_0 : ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_2 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_3 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : ¬ ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_2 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_3 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (32 : ℤ))) :=
  ⟨H.htid_lo, H.htid_hi⟩

omit H in
private def fOut3 (p_156 p_72 p_68 x y : ℤ) : ℤ :=
  let s3 : ℤ := ((max (toSigned .w32 x) (1 : ℤ)) % (4294967296 : ℤ))
  let s4 : ℤ := ((min ((toSigned .w32 ((((if ((toSigned .w32 (((s3 * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((s3 * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((s3 * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((s3 * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if (y = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))
  (((-4294967296 : ℤ) + s4) + (if ((2147483648 : ℤ) ≤ s4) then (0 : ℤ) else (4294967296 : ℤ)))

omit H in
private lemma aux_u32_pos {p v : ℤ} (hlo : 0 ≤ p) (hhi : p < 4294967296) (hv : 0 < v)
    (heq : toSigned .w32 (p % 4294967296) = v) :
    toSigned .w32 (p % 4294967296) = p ∧ toSigned .w32 p = p ∧ p = v := by
  have hmod : p % 4294967296 = p := Int.emod_eq_of_lt hlo hhi
  rw [hmod] at heq ⊢
  have hts : toSigned .w32 p = p := by
    unfold toSigned at heq ⊢; simp only [Width.bits] at heq ⊢; split_ifs at heq ⊢ <;> omega
  exact ⟨hts, hts, hts ▸ heq⟩

private lemma aux_p80_eq : toSigned .w32 (p_80 % 4294967296) = p_80 ∧ toSigned .w32 p_80 = p_80 ∧ p_80 = e_input_num_splits_static :=
  aux_u32_pos H.h_p_80_lo H.h_p_80_hi H.h_pre_5 H.h_pre_16

private lemma aux_p68_eq : toSigned .w32 (p_68 % 4294967296) = p_68 ∧ toSigned .w32 p_68 = p_68 ∧ p_68 = e_input_num_head :=
  aux_u32_pos H.h_p_68_lo H.h_p_68_hi H.h_pre_2 H.h_pre_14

private lemma aux_p72_eq : toSigned .w32 (p_72 % 4294967296) = p_72 ∧ toSigned .w32 p_72 = p_72 ∧ p_72 = e_input_qhead_per_khead :=
  aux_u32_pos H.h_p_72_lo H.h_p_72_hi H.h_pre_3 H.h_pre_13

private lemma aux_p156_eq : toSigned .w32 (p_156 % 4294967296) = toSigned .w32 p_156 ∧ toSigned .w32 p_156 = e_input_max_kvblocks_in_l2 := by
  have hmod : p_156 % 4294967296 = p_156 := Int.emod_eq_of_lt H.h_p_156_lo H.h_p_156_hi
  have h := H.h_pre_17
  rw [hmod] at h ⊢
  exact ⟨rfl, h⟩

private lemma aux_p154_eq :
    toSigned .w16 p_154 = p_154 ∧
    toSigned .w64 p_154 = p_154 ∧
    (((if toSigned .w64 p_154 ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) ↔ (e_input_packgqa = (1 : ℤ))) ∧
    ((if p_154 = (0 : ℤ) then p_72 else (1 : ℤ)) = (if ((if toSigned .w64 p_154 ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then (1 : ℤ) else p_72)) := by
  have hp : p_154 = (if e_input_packgqa = (1 : ℤ) then (1 : ℤ) else 0) := H.h_pre_18
  by_cases hq : e_input_packgqa = (1 : ℤ)
  · simp only [hq, ↓reduceIte] at hp; subst hp
    have h1 : toSigned .w64 (1 : ℤ) = 1 := by decide
    refine ⟨by decide, h1, ?_, ?_⟩
    · simp [h1, hq]
    · simp [h1]
  · simp only [hq, ↓reduceIte] at hp; subst hp
    have h0 : toSigned .w64 (0 : ℤ) = 0 := by decide
    refine ⟨by decide, h0, ?_, ?_⟩
    · simp [h0, hq]
    · simp [h0]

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

private lemma aux_idx_mem : ctaidX * (992 : ℤ) + tid ∈ Finset.Ico (0 : ℤ) e_sz_B := by
  rw [Finset.mem_Ico]
  have h1 := H.h_inView_1; rw [aux_idx_eq H] at h1
  exact ⟨by have := H.h_ctaidX_lo; have := H.htid_lo; omega, h1⟩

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

private lemma aux_s0_k_eq :
    ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) =
    ((max (0 : ℤ) (((e_input_seqlen_k [ctaidX * (992 : ℤ) + tid]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN) := by
  rw [(aux_tid_eq H).1, H.h_pre_12]
  have hr1 : ctaidX * (3968 : ℤ) + p_56 + tid * (4 : ℤ) = p_56 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr2 : ctaidX * (3968 : ℤ) + p_48 + tid * (4 : ℤ) = p_48 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr3 : (4 : ℤ) + p_24 + ctaidX * (3968 : ℤ) + tid * (4 : ℤ) = (4 : ℤ) + p_24 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr4 : p_24 + ctaidX * (3968 : ℤ) + tid * (4 : ℤ) = p_24 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr5 : ∀ x : ℤ, ctaidX * (3968 : ℤ) + x + tid * (4 : ℤ) = x + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := fun x => by ring
  have hr6 : (4 : ℤ) + ctaidX * (3968 : ℤ) + tid * (4 : ℤ) + p_32 = (4 : ℤ) + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) + p_32 := by ring
  have hr7 : ctaidX * (3968 : ℤ) + tid * (4 : ℤ) + p_32 = (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) + p_32 := by ring
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, aux_seqlen_k H _ (aux_idx_mem H)]

private lemma aux_s0_s_eq :
    ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) =
    ((max (0 : ℤ) (((e_input_seqlen_k [ctaidX * (992 : ℤ) + tid]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN) := by
  rw [(aux_ctaidX_eq H).2, (aux_tid_eq H).1, H.h_pre_12]
  have hr1 : ctaidX * (3968 : ℤ) + p_56 + tid * (4 : ℤ) = p_56 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr2 : p_48 + ctaidX * (3968 : ℤ) + tid * (4 : ℤ) = p_48 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr3 : (4 : ℤ) + p_24 + ctaidX * (3968 : ℤ) + tid * (4 : ℤ) = (4 : ℤ) + p_24 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr4 : p_24 + ctaidX * (3968 : ℤ) + tid * (4 : ℤ) = p_24 + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := by ring
  have hr5 : ∀ x : ℤ, ctaidX * (3968 : ℤ) + x + tid * (4 : ℤ) = x + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) := fun x => by ring
  have hr6 : (4 : ℤ) + ctaidX * (3968 : ℤ) + tid * (4 : ℤ) + p_32 = (4 : ℤ) + (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) + p_32 := by ring
  have hr7 : ctaidX * (3968 : ℤ) + tid * (4 : ℤ) + p_32 = (ctaidX * (992 : ℤ) + tid) * (4 : ℤ) + p_32 := by ring
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, aux_seqlen_k H _ (aux_idx_mem H)]

private lemma aux_s1_eq :
    (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ))))) =
    (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ)))) := by
  have hB : toSigned .w32 (p_64 % (4294967296 : ℤ)) % (18446744073709551616 : ℤ) = e_sz_B := by
    rw [H.h_pre_19]; exact Int.emod_eq_of_lt H.h_e_sz_B_nonneg (by have := H.h_pre_21; rw [H.h_pre_19] at this; omega)
  have hNH : toSigned .w32 (p_68 % (4294967296 : ℤ)) % (18446744073709551616 : ℤ) = e_input_num_head := by
    have hlt : toSigned .w32 (p_68 % (4294967296 : ℤ)) < (2147483648 : ℤ) := by
      unfold toSigned; simp only [Width.bits]; have := Int.emod_lt_of_pos p_68 (by decide : (0 : ℤ) < 4294967296); split_ifs <;> omega
    rw [H.h_pre_14] at hlt ⊢; exact Int.emod_eq_of_lt H.h_e_input_num_head_nonneg (by omega)
  have hNSM : toSigned .w32 (p_76 % (4294967296 : ℤ)) % (18446744073709551616 : ℤ) = e_input_num_sm := by
    have hlt : toSigned .w32 (p_76 % (4294967296 : ℤ)) < (2147483648 : ℤ) := by
      unfold toSigned; simp only [Width.bits]; have := Int.emod_lt_of_pos p_76 (by decide : (0 : ℤ) < 4294967296); split_ifs <;> omega
    rw [H.h_pre_15] at hlt ⊢; exact Int.emod_eq_of_lt H.h_e_input_num_sm_nonneg (by omega)
  have hpack := (aux_p154_eq H).2.2.1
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

private lemma aux_fOut3_join (s0 s1 : ℤ) (hs0_lo : 0 ≤ s0) (hs0_hi : 16 * s0 < 2147483648) :
    let s2 : ℤ := max (min ((s0 + s1 - 1) / s1) (toSigned .w32 (p_80 % 4294967296))) 1
    let s7 : ℤ := if toSigned .w32 (p_80 % 4294967296) = 1 then 1 else s2
    let s8 : ℤ := max ((s0 + s7 - 1) / s7) 1
    fOut3 p_156 p_72 p_68 (if p_80 = 1 then s0 else (s0 + s2 - 1) / s2) p_154 =
    min ((if s8 * 16 ≤ toSigned .w32 (p_156 % 4294967296) then 16
          else if s8 * 8 ≤ toSigned .w32 (p_156 % 4294967296) then 8
          else if s8 * 4 ≤ toSigned .w32 (p_156 % 4294967296) then 4
          else if s8 * 2 ≤ toSigned .w32 (p_156 % 4294967296) then 2 else 1) *
         (if (if toSigned .w64 p_154 ≠ 0 then (1 : ℤ) else 0) = 1 then 1 else toSigned .w32 (p_72 % 4294967296)))
        (toSigned .w32 (p_68 % 4294967296)) := by
  intro s2 s7 s8
  have h80 := aux_p80_eq H
  have h68 := aux_p68_eq H
  have h72 := aux_p72_eq H
  have h156 := aux_p156_eq H
  have h154 := aux_p154_eq H
  have hs2_pos : 1 ≤ s2 := le_max_right _ _
  have hdiv_bound : ∀ d : ℤ, 1 ≤ d → 0 ≤ (s0 + d - 1) / d ∧ (s0 + d - 1) / d ≤ s0 := by
    intro d hd
    constructor
    · exact Int.ediv_nonneg (by omega) (by omega)
    · have hlt : s0 + d - 1 < (s0 + 1) * d := by nlinarith
      have := (Int.ediv_lt_iff_lt_mul (by omega)).mpr hlt
      omega
  have hx_eq : (if p_80 = 1 then s0 else (s0 + s2 - 1) / s2) = (s0 + s7 - 1) / s7 := by
    dsimp only [s7]; rw [h80.1]
    split_ifs with h1
    · simp
    · rfl
  have hx_lo : 0 ≤ (s0 + s7 - 1) / s7 := (hdiv_bound s7 (by dsimp only [s7]; split_ifs <;> omega)).1
  have hx_hi : (s0 + s7 - 1) / s7 ≤ s0 := (hdiv_bound s7 (by dsimp only [s7]; split_ifs <;> omega)).2
  have hts_x : toSigned .w32 ((s0 + s7 - 1) / s7) = (s0 + s7 - 1) / s7 := by
    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  have hs8_lo : 1 ≤ s8 := le_max_right _ _
  have hs8_16 : 16 * s8 < 2147483648 := by
    dsimp only [s8]; by_cases h0 : s0 = 0
    · have : (s0 + s7 - 1) / s7 = 0 := by omega
      rw [this]; omega
    · have : max ((s0 + s7 - 1) / s7) 1 ≤ s0 := max_le hx_hi (by omega)
      omega
  have hs3_eq : (max (toSigned .w32 ((s0 + s7 - 1) / s7)) 1) % 4294967296 = s8 := by
    rw [hts_x]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hts_mul : ∀ k : ℤ, 1 ≤ k → k ≤ 16 → toSigned .w32 ((s8 * k) % 4294967296) = s8 * k := by
    intro k hk1 hk16
    have hlo : 0 ≤ s8 * k := by nlinarith
    have hlt : s8 * k < 2147483648 := by nlinarith
    have hm : (s8 * k) % 4294967296 = s8 * k := Int.emod_eq_of_lt hlo (by omega)
    rw [hm]; unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  unfold fOut3
  dsimp only
  rw [hx_eq, hs3_eq, hts_mul 16 (by omega) (by omega), hts_mul 8 (by omega) (by omega),
      hts_mul 4 (by omega) (by omega), hts_mul 2 (by omega) (by omega),
      h156.1, h154.2.2.2, h72.1, h68.1, h68.2.1]
  have hif2 : (if s8 * 2 > toSigned .w32 p_156 then (1 : ℤ) else 2) =
      (if s8 * 2 ≤ toSigned .w32 p_156 then (2 : ℤ) else 1) := by
    split_ifs <;> omega
  rw [hif2]
  set f1 : ℤ :=
    if s8 * 16 ≤ toSigned .w32 p_156 then 16
    else if s8 * 8 ≤ toSigned .w32 p_156 then 8
    else if s8 * 4 ≤ toSigned .w32 p_156 then 4
    else if s8 * 2 ≤ toSigned .w32 p_156 then 2 else 1
  set f2 : ℤ := if (if toSigned .w64 p_154 ≠ 0 then (1 : ℤ) else 0) = 1 then 1 else p_72
  have hf1_bounds : 1 ≤ f1 ∧ f1 ≤ 16 := by dsimp only [f1]; split_ifs <;> omega
  have hf2_bounds : 1 ≤ f2 ∧ f2 ≤ e_input_qhead_per_khead := by
    have hq_pos := H.h_pre_3
    dsimp only [f2]; rw [h72.2.2]; split_ifs <;> omega
  have hprod_lo : 0 ≤ f1 * f2 := by nlinarith
  have hprod_hi : f1 * f2 < 2147483648 := by have := H.h_pre_6; nlinarith
  have hprod_mod : (f1 * f2) % 4294967296 = f1 * f2 := Int.emod_eq_of_lt hprod_lo (by omega)
  have hprod_ts : toSigned .w32 (f1 * f2) = f1 * f2 := by
    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  rw [hprod_mod, hprod_ts]
  have hmin_lo : 0 ≤ min (f1 * f2) p_68 := le_min hprod_lo (by have := H.h_pre_2; omega)
  have hmin_hi : min (f1 * f2) p_68 < 2147483648 := lt_of_le_of_lt (min_le_left _ _) hprod_hi
  have hmin_mod : (min (f1 * f2) p_68) % 4294967296 = min (f1 * f2) p_68 :=
    Int.emod_eq_of_lt hmin_lo (by omega)
  rw [hmin_mod]
  split_ifs <;> omega

/-- equalBy intEq () -/
private lemma obl_join_36 :
    (let _s0 : ℤ := ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))));
    let _s1 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    let _s2 : ℤ := (max ((min ((((_s0 + _s1) - (1 : ℤ)) / _s1)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ)));
    let _s3 : ℤ := ((max ((toSigned .w32 ((if (p_80 = (1 : ℤ)) then _s0 else (((_s0 + _s2) - (1 : ℤ)) / _s2))))) ((1 : ℤ))) % (4294967296 : ℤ));
    let _s4 : ℤ := ((min ((toSigned .w32 ((((if ((toSigned .w32 (((_s3 * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((_s3 * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((_s3 * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((_s3 * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if (p_154 = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ));
    let _s5 : ℤ := ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))));
    let _s6 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    let _s7 : ℤ := (if ((toSigned .w32 ((p_80) % (4294967296 : ℤ))) = (1 : ℤ)) then (1 : ℤ) else (max ((min ((((_s5 + _s6) - (1 : ℤ)) / _s6)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ))));
    let _s8 : ℤ := (max ((((_s5 + _s7) - (1 : ℤ)) / _s7)) ((1 : ℤ)));
    ((((-4294967296 : ℤ) + _s4) + (if ((2147483648 : ℤ) ≤ _s4) then (0 : ℤ) else (4294967296 : ℤ))) = (min (((if ((_s8 * (16 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (16 : ℤ) else (if ((_s8 * (8 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (8 : ℤ) else (if ((_s8 * (4 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (4 : ℤ) else (if ((_s8 * (2 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (2 : ℤ) else (1 : ℤ))))) * (if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then (1 : ℤ) else (toSigned .w32 ((p_72) % (4294967296 : ℤ)))))) ((toSigned .w32 ((p_68) % (4294967296 : ℤ))))))) := by
  intro _s0 _s1 _s2 _s3 _s4 _s5 _s6 _s7 _s8
  have h50 : _s5 = _s0 := (aux_s0_s_eq H).trans (aux_s0_k_eq H).symm
  have h61 : _s6 = _s1 := rfl
  have hs0_lo : 0 ≤ _s0 := by
    have := aux_s0_k_eq H
    change _s0 = _ at this; rw [this]
    exact Int.ediv_nonneg (le_max_left _ _) (le_of_lt H.h_pre_1)
  have hs0_hi : 16 * _s0 < 2147483648 := by
    have := aux_s0_k_eq H
    change _s0 = _ at this; rw [this]
    exact (H.h_pre_7 _ (aux_idx_mem H)).2.2
  have hmain := aux_fOut3_join H _s0 _s1 hs0_lo hs0_hi
  dsimp only [fOut3] at hmain
  simpa only [_s2, _s3, _s4, _s7, _s8, h50, h61] using hmain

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

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)) = p_154) :=
  obl_rule_5 H

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_5 (hg_0 : ((toSigned .w32 (p_80)) = (1 : ℤ))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_6 (hg_0 : ¬ ((toSigned .w32 (p_80)) = (1 : ℤ))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_7 (hg_0 : ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_8 (hg_0 : ¬ ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_9 (hg_0 : ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_2 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_10 (hg_0 : ¬ ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_2 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_2 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_3 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_12 (hg_0 : ¬ ((toSigned .w32 (p_80)) = (1 : ℤ))) (hg_1 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_2 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) (hg_3 : ¬ ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156)))) :
    (((tid) % (32 : ℤ)) = tid) :=
  (aux_tid_eq H).1

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (((-4294967296 : ℤ) + ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)))) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) + (if ((2147483648 : ℤ) ≤ ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)))) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) then (0 : ℤ) else (4294967296 : ℤ))) =
    (((-4294967296 : ℤ) + ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)))) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) + (if ((2147483648 : ℤ) ≤ ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)))) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) then (0 : ℤ) else (4294967296 : ℤ))) := by
  change fOut3 p_156 p_72 p_68 _ _ = fOut3 p_156 p_72 p_68 _ _
  rw [(aux_tid_eq H).1]

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (((-4294967296 : ℤ) + ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)))) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) + (if ((2147483648 : ℤ) ≤ ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)))) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) then (0 : ℤ) else (4294967296 : ℤ))) =
    (((-4294967296 : ℤ) + ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) + (if ((2147483648 : ℤ) ≤ ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) then (0 : ℤ) else (4294967296 : ℤ))) := by
  change fOut3 p_156 p_72 p_68 _ _ = fOut3 p_156 p_72 p_68 _ _
  rw [obl_rule_4 H, obl_rule_5 H]

/-- Kernel stage 2: `norm.r0.a.rules0` -/
private lemma stage_k_2 :
    (((-4294967296 : ℤ) + ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) + (if ((2147483648 : ℤ) ≤ ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) then (0 : ℤ) else (4294967296 : ℤ))) =
    (((-4294967296 : ℤ) + ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) + (if ((2147483648 : ℤ) ≤ ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) then (0 : ℤ) else (4294967296 : ℤ))) := by
  change fOut3 p_156 p_72 p_68 _ _ = fOut3 p_156 p_72 p_68 _ _
  rw [(aux_tid_eq H).1]

/-- Kernel stage 3: `norm.r0.a.normal0` -/
private lemma stage_k_3 :
    (((-4294967296 : ℤ) + ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) + (if ((2147483648 : ℤ) ≤ ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) then (0 : ℤ) else (4294967296 : ℤ))) =
    (((-4294967296 : ℤ) + ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) + (if ((2147483648 : ℤ) ≤ ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) then (0 : ℤ) else (4294967296 : ℤ))) := by
  change fOut3 p_156 p_72 p_68 _ _ = fOut3 p_156 p_72 p_68 _ _
  rw [(aux_tid_eq H).1]

/-- Kernel stage 4: `substituteDefinitions` -/
private lemma stage_k_4 :
    (((-4294967296 : ℤ) + ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) + (if ((2147483648 : ℤ) ≤ ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))) else (cut_185 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (32 : ℤ)))))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (p_154)) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) then (0 : ℤ) else (4294967296 : ℤ))) =
    (let _s0 : ℤ := ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))));
    let _s1 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    let _s2 : ℤ := (max ((min ((((_s0 + _s1) - (1 : ℤ)) / _s1)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ)));
    let _s3 : ℤ := ((max ((toSigned .w32 ((if (p_80 = (1 : ℤ)) then _s0 else (((_s0 + _s2) - (1 : ℤ)) / _s2))))) ((1 : ℤ))) % (4294967296 : ℤ));
    let _s4 : ℤ := ((min ((toSigned .w32 ((((if ((toSigned .w32 (((_s3 * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((_s3 * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((_s3 * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((_s3 * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if (p_154 = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ));
    (((-4294967296 : ℤ) + _s4) + (if ((2147483648 : ℤ) ≤ _s4) then (0 : ℤ) else (4294967296 : ℤ)))) := by
  have h80 := aux_p80_eq H
  have h154 := aux_p154_eq H
  have htid := aux_tid_eq H
  have hr4 := obl_rule_4 H
  have hidx_lt : ctaidX * (992 : ℤ) + tid < e_sz_B := (Finset.mem_Ico.mp (aux_idx_mem H)).2
  have hB31 : ¬ ((992 : ℤ) < e_sz_B) := by have := H.h_pre_21; rw [H.h_pre_19] at this; omega
  have hcut140 :
      cut_140 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (tid % 32) =
      ((max (0 : ℤ) (((e_input_seqlen_k [ctaidX * (992 : ℤ) + tid]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN) := by
    have ha0 := H.h_assert_0
    have ha1 := H.h_assert_1
    have ha9 := H.h_assert_9
    rw [hr4] at ha0 ha1 ha9
    rw [htid.1] at ha9 ⊢
    rcases ha9 with h | h | heq
    · exact absurd hidx_lt h
    · exact absurd htid.2 h
    · have hnn : 0 ≤ (max (0 : ℤ) (((e_input_seqlen_k [ctaidX * (992 : ℤ) + tid]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN :=
        Int.ediv_nonneg (le_max_left _ _) (le_of_lt H.h_pre_1)
      split_ifs at heq <;> omega
  have hcut185 :
      p_80 ≠ (1 : ℤ) →
      let _s0 := (max (0 : ℤ) (((e_input_seqlen_k [ctaidX * (992 : ℤ) + tid]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN
      let _s1 := Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ)))
      let _s2 := max (min ((_s0 + _s1 - 1) / _s1) e_input_num_splits_static) 1
      cut_185 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (tid % 32) =
      (_s0 + _s2 - 1) / _s2 := by
    intro hp80 _s0 _s1 _s2
    have ha4 := H.h_assert_4
    have ha5 := H.h_assert_5
    have ha11 := H.h_assert_11
    dsimp only at ha11
    rw [hr4] at ha4 ha5 ha11
    rw [htid.1] at ha11 ⊢
    rcases ha11 with h | h | heq
    · exact absurd hidx_lt h
    · exact absurd htid.2 h
    · have hceil_eq :
          Int.ceil (((((((∑ j_0 ∈ Finset.Ico (0 : ℤ) e_sz_B, (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN))) : ℤ) : ℝ) * ((e_input_num_head : ℤ) : ℝ)) * (((11 : ℤ) : ℤ) : ℝ)) / (((e_input_num_sm : ℤ) : ℝ) * (((10 : ℤ) : ℤ) : ℝ)))) = _s1 := by
        dsimp only [_s1]; congr 1; ring
      have hne1 : ¬ (e_input_num_splits_static = (1 : ℤ)) := by rw [← h80.2.2]; exact hp80
      rw [hceil_eq] at heq
      simp only [hB31, hne1, or_self, ↓reduceIte] at heq
      have hs0_nn : 0 ≤ _s0 := Int.ediv_nonneg (le_max_left _ _) (le_of_lt H.h_pre_1)
      have hs2_pos : 1 ≤ _s2 := le_max_right _ _
      have hdiv_nn : 0 ≤ (_s0 + _s2 - 1) / _s2 := Int.ediv_nonneg (by omega) (by omega)
      dsimp only [_s0, _s2] at hdiv_nn ⊢
      split_ifs at heq <;> omega
  change fOut3 p_156 p_72 p_68 _ _ = fOut3 p_156 p_72 p_68 _ _
  congr 1
  · rw [h80.2.1]
    by_cases hp80 : p_80 = 1
    · simp only [hp80, ↓reduceIte]; rw [aux_s0_k_eq H]; exact hcut140
    · simp only [hp80, ↓reduceIte]; rw [aux_s0_k_eq H, aux_s1_eq H, H.h_pre_16]; exact hcut185 hp80
  · exact h154.1

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (((-4294967296 : ℤ) + ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)))) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) + (if ((2147483648 : ℤ) ≤ ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)))) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) then (0 : ℤ) else (4294967296 : ℤ))) =
    (let _s0 : ℤ := ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))));
    let _s1 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    let _s2 : ℤ := (max ((min ((((_s0 + _s1) - (1 : ℤ)) / _s1)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ)));
    let _s3 : ℤ := ((max ((toSigned .w32 ((if (p_80 = (1 : ℤ)) then _s0 else (((_s0 + _s2) - (1 : ℤ)) / _s2))))) ((1 : ℤ))) % (4294967296 : ℤ));
    let _s4 : ℤ := ((min ((toSigned .w32 ((((if ((toSigned .w32 (((_s3 * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((_s3 * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((_s3 * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((_s3 * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if (p_154 = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ));
    (((-4294967296 : ℤ) + _s4) + (if ((2147483648 : ℤ) ≤ _s4) then (0 : ℤ) else (4294967296 : ℤ)))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (let _s0 : ℤ := ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + p_48) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((ctaidX * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))));
    let _s1 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    let _s2 : ℤ := (max ((min ((((_s0 + _s1) - (1 : ℤ)) / _s1)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ)));
    let _s3 : ℤ := ((max ((toSigned .w32 ((if (p_80 = (1 : ℤ)) then _s0 else (((_s0 + _s2) - (1 : ℤ)) / _s2))))) ((1 : ℤ))) % (4294967296 : ℤ));
    let _s4 : ℤ := ((min ((toSigned .w32 ((((if ((toSigned .w32 (((_s3 * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((_s3 * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((_s3 * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((_s3 * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if (p_154 = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ));
    (((-4294967296 : ℤ) + _s4) + (if ((2147483648 : ℤ) ≤ _s4) then (0 : ℤ) else (4294967296 : ℤ)))) =
    (let _s0 : ℤ := ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))));
    let _s1 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    let _s2 : ℤ := (if ((toSigned .w32 ((p_80) % (4294967296 : ℤ))) = (1 : ℤ)) then (1 : ℤ) else (max ((min ((((_s0 + _s1) - (1 : ℤ)) / _s1)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ))));
    let _s3 : ℤ := (max ((((_s0 + _s2) - (1 : ℤ)) / _s2)) ((1 : ℤ)));
    (min (((if ((_s3 * (16 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (16 : ℤ) else (if ((_s3 * (8 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (8 : ℤ) else (if ((_s3 * (4 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (4 : ℤ) else (if ((_s3 * (2 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (2 : ℤ) else (1 : ℤ))))) * (if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then (1 : ℤ) else (toSigned .w32 ((p_72) % (4294967296 : ℤ)))))) ((toSigned .w32 ((p_68) % (4294967296 : ℤ)))))) :=
  obl_join_36 H

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    (let _s0 : ℤ := ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + p_56) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + p_24) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 (((p_24 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((p_48 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56)) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 (((((4 : ℤ) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ)) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))));
    let _s1 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_64) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((max (0 : ℤ) (((if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then ((if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40))))) * (toSigned .w32 ((p_72) % (4294967296 : ℤ)))) else (if (p_40 = (0 : ℤ)) then (if (p_16 = (0 : ℤ)) then (toSigned .w32 ((p_0) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_16) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_40)))))) + (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_84) % (4294967296 : ℤ)))) * ((max (0 : ℤ) ((((if ((if (p_48 = (0 : ℤ)) then p_24 else p_56) = (0 : ℤ)) then (if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 ((p_4) % (4294967296 : ℤ))) else ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_56 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) else ((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then (toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + p_24) + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_24 + (j_0 * (4 : ℤ)))))))) else (toSigned .w32 (mem_32 ((p_48 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 (((if (p_48 = (0 : ℤ)) then (if (p_56 = (0 : ℤ)) then p_24 else p_56) else p_56) + (j_0 * (4 : ℤ)))))))) + (if (p_32 = (0 : ℤ)) then (toSigned .w32 ((p_8) % (4294967296 : ℤ))) else ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 (((j_0 * (4 : ℤ)) + p_32))))))) + (toSigned .w32 ((p_96) % (4294967296 : ℤ)))) - (1 : ℤ))) / (toSigned .w32 ((p_96) % (4294967296 : ℤ))))))) : ℤ) : ℝ) * ((((11 : ℤ)) : ℤ) : ℝ)) * (((((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)) / (((((10 : ℤ)) : ℤ) : ℝ) * (((((toSigned .w32 ((p_76) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) : ℤ) : ℝ)))));
    let _s2 : ℤ := (if ((toSigned .w32 ((p_80) % (4294967296 : ℤ))) = (1 : ℤ)) then (1 : ℤ) else (max ((min ((((_s0 + _s1) - (1 : ℤ)) / _s1)) ((toSigned .w32 ((p_80) % (4294967296 : ℤ)))))) ((1 : ℤ))));
    let _s3 : ℤ := (max ((((_s0 + _s2) - (1 : ℤ)) / _s2)) ((1 : ℤ)));
    (min (((if ((_s3 * (16 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (16 : ℤ) else (if ((_s3 * (8 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (8 : ℤ) else (if ((_s3 * (4 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (4 : ℤ) else (if ((_s3 * (2 : ℤ)) ≤ (toSigned .w32 ((p_156) % (4294967296 : ℤ)))) then (2 : ℤ) else (1 : ℤ))))) * (if ((if (toSigned .w64 (p_154)) ≠ (0 : ℤ) then (1 : ℤ) else 0) = (1 : ℤ)) then (1 : ℤ) else (toSigned .w32 ((p_72) % (4294967296 : ℤ)))))) ((toSigned .w32 ((p_68) % (4294967296 : ℤ)))))) =
    (let _s0 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN);
    let _s1 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ))));
    let _s2 : ℤ := (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s0 + _s1) - (1 : ℤ)) / _s1)) (e_input_num_splits_static))) ((1 : ℤ))));
    let _s3 : ℤ := (max ((((_s0 + _s2) - (1 : ℤ)) / _s2)) ((1 : ℤ)));
    (min (((if ((_s3 * (16 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (16 : ℤ) else (if ((_s3 * (8 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (8 : ℤ) else (if ((_s3 * (4 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (4 : ℤ) else (if ((_s3 * (2 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (2 : ℤ) else (1 : ℤ))))) * (if (e_input_packgqa = (1 : ℤ)) then (1 : ℤ) else e_input_qhead_per_khead))) (e_input_num_head))) := by
  have hB31 : ¬ ((992 : ℤ) < e_sz_B) := by have := H.h_pre_21; rw [H.h_pre_19] at this; omega
  have hpack := (aux_p154_eq H).2.2.1
  have hs0 : _ = _ := aux_s0_s_eq H
  have hs1 : _ = _ := aux_s1_eq H
  have hidx := aux_idx_eq H
  have h80 := H.h_pre_16
  have h156 := H.h_pre_17
  have h72 := H.h_pre_13
  have h68 := H.h_pre_14
  have hspec_fn : ∀ (a b c d e f g : ℤ) (P Q : Prop) [Decidable P] [Decidable Q],
      a = b → c = d → (P ↔ Q) →
      (let s2 := if P then (1 : ℤ) else max (min (((a + c) - 1) / c) e) 1
       let s3 := max (((a + s2) - 1) / s2) 1
       min ((if s3 * 16 ≤ f then 16 else if s3 * 8 ≤ f then 8 else if s3 * 4 ≤ f then 4 else if s3 * 2 ≤ f then 2 else 1) *
            (if P then 1 else g)) g) =
      (let s2 := if Q then (1 : ℤ) else max (min (((b + d) - 1) / d) e) 1
       let s3 := max (((b + s2) - 1) / s2) 1
       min ((if s3 * 16 ≤ f then 16 else if s3 * 8 ≤ f then 8 else if s3 * 4 ≤ f then 4 else if s3 * 2 ≤ f then 2 else 1) *
            (if Q then 1 else g)) g) := fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 => by subst h1 h2; simp only [h3]
  clear hspec_fn
  have hf_eq : ∀ (a1 a2 b1 b2 e1 e2 f1 f2 g1 g2 h1 h2 : ℤ) (P1 P2 Q1 Q2 : Prop)
      [Decidable P1] [Decidable P2] [Decidable Q1] [Decidable Q2],
      a1 = a2 → b1 = b2 → e1 = e2 → f1 = f2 → g1 = g2 → h1 = h2 → (P1 ↔ P2) → (Q1 ↔ Q2) →
      (let s2 := if P1 then (1 : ℤ) else max (min (((a1 + b1) - 1) / b1) e1) 1
       let s3 := max (((a1 + s2) - 1) / s2) 1
       min ((if s3 * 16 ≤ f1 then 16 else if s3 * 8 ≤ f1 then 8 else if s3 * 4 ≤ f1 then 4 else if s3 * 2 ≤ f1 then 2 else 1) *
            (if Q1 then 1 else g1)) h1) =
      (let s2 := if P2 then (1 : ℤ) else max (min (((a2 + b2) - 1) / b2) e2) 1
       let s3 := max (((a2 + s2) - 1) / s2) 1
       min ((if s3 * 16 ≤ f2 then 16 else if s3 * 8 ≤ f2 then 8 else if s3 * 4 ≤ f2 then 4 else if s3 * 2 ≤ f2 then 2 else 1) *
            (if Q2 then 1 else g2)) h2) := by
    intro a1 a2 b1 b2 e1 e2 f1 f2 g1 g2 h1 h2 P1 P2 Q1 Q2 _ _ _ _ ha hb he hf hg hh hP hQ
    subst ha hb he hf hg hh; simp only [hP, hQ]
  exact hf_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by rw [hs0, hidx]) hs1 h80 h156 h72 h68
    (by rw [h80]; simp [hB31]) hpack

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (((-4294967296 : ℤ) + ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)))) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) + (if ((2147483648 : ℤ) ≤ ((min ((toSigned .w32 ((((if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (16 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (8 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (8 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (4 : ℤ)) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (p_156))) then (4 : ℤ) else (if ((toSigned .w32 (((((max ((toSigned .w32 ((if ((toSigned .w32 (p_80)) = (1 : ℤ)) then (cut_140 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) else (cut_185 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))))) ((1 : ℤ))) % (4294967296 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)))) > (toSigned .w32 (p_156))) then (1 : ℤ) else (2 : ℤ))))) * (if ((toSigned .w16 (((toSigned .w8 ((p_154) % (256 : ℤ))) % (65536 : ℤ)))) = (0 : ℤ)) then p_72 else (1 : ℤ))) % (4294967296 : ℤ))))) ((toSigned .w32 (p_68)))) % (4294967296 : ℤ))) then (0 : ℤ) else (4294967296 : ℤ))) =
    (let _s0 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN);
    let _s1 : ℤ := (Int.ceil ((((((((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [j_0]) * e_input_qhead_per_khead) else (e_input_seqlen_q [j_0])) + e_input_kBlockM) - (1 : ℤ))) / e_input_kBlockM) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_input_kBlockN) - (1 : ℤ))) / e_input_kBlockN)))) : ℤ) : ℝ) * (((((11 : ℤ)) : ℤ) : ℝ) / ((((10 : ℤ)) : ℤ) : ℝ))) * (((e_input_num_head) : ℤ) : ℝ)) / (((e_input_num_sm) : ℤ) : ℝ))));
    let _s2 : ℤ := (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s0 + _s1) - (1 : ℤ)) / _s1)) (e_input_num_splits_static))) ((1 : ℤ))));
    let _s3 : ℤ := (max ((((_s0 + _s2) - (1 : ℤ)) / _s2)) ((1 : ℤ)));
    (min (((if ((_s3 * (16 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (16 : ℤ) else (if ((_s3 * (8 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (8 : ℤ) else (if ((_s3 * (4 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (4 : ℤ) else (if ((_s3 * (2 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (2 : ℤ) else (1 : ℤ))))) * (if (e_input_packgqa = (1 : ℤ)) then (1 : ℤ) else e_input_qhead_per_khead))) (e_input_num_head))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (-4294967296)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 80 (PtxSem.Semantics.Width.w32))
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
  let n15 : SymTerm := SymTerm.const (3968)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n16 n8
  let n18 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n19 : SymTerm := SymTerm.const (31)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n18 n19
  let n21 : SymTerm := SymTerm.const (4)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n24
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n13 n25
  let n27 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n11 n13 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n16 n4
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n28 n22
  let n30 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n29
  let n31 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n30
  let n32 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n27 n31
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n21 n7
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n16
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n34 n22
  let n36 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n35
  let n37 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n16
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n38 n22
  let n40 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n39
  let n41 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n37 n41
  let n43 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n11 n37 n42
  let n44 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n43 n31
  let n45 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n11 n7 n8
  let n46 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n45 n8
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n16 n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n47 n22
  let n49 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n48
  let n50 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n49
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n44 n50
  let n52 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n10 n32 n51
  let n53 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 32 (PtxSem.Semantics.Width.w64))
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n53 n5
  let n55 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n56 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n55
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n21 n16
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n57 n22
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n58 n53
  let n60 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n59
  let n61 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n60
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n16 n22
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n62 n53
  let n64 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n63
  let n65 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n64
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n61 n65
  let n67 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n54 n56 n66
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n52 n67
  let n69 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 96 (PtxSem.Semantics.Width.w32))
  let n70 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n69
  let n71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n68 n70
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n71 n2
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n72 n70
  let n74 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 64 (PtxSem.Semantics.Width.w32))
  let n75 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n74
  let n76 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 154 (PtxSem.Semantics.Width.w8))
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.ne)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n76 n5
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n77 n2
  let n79 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 40 (PtxSem.Semantics.Width.w64))
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n79 n5
  let n81 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n81 n5
  let n83 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w32))
  let n84 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n83
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n21 n81
  let n86 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n86 n21
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n85 n87
  let n89 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n88
  let n90 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n89
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n81 n87
  let n92 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n91
  let n93 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n92
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n90 n93
  let n95 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n82 n84 n94
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n87 n79
  let n97 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n96
  let n98 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n97
  let n99 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n80 n95 n98
  let n100 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 72 (PtxSem.Semantics.Width.w32))
  let n101 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n100
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n99 n101
  let n103 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n78 n102 n99
  let n104 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 84 (PtxSem.Semantics.Width.w32))
  let n105 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n104
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n103 n105
  let n107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n106 n2
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n107 n105
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n87
  let n110 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n109
  let n111 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n110
  let n112 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n13 n111
  let n113 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n11 n13 n112
  let n114 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n87
  let n115 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n114
  let n116 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n115
  let n117 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n113 n116
  let n118 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n87
  let n119 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n118
  let n120 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n119
  let n121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n87
  let n122 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n121
  let n123 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n122
  let n124 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n120 n123
  let n125 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n11 n120 n124
  let n126 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n125 n116
  let n127 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n46 n87
  let n128 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n127
  let n129 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n128
  let n130 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n126 n129
  let n131 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n10 n117 n130
  let n132 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n21 n87
  let n133 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n132 n53
  let n134 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n133
  let n135 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n134
  let n136 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n87 n53
  let n137 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n136
  let n138 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n137
  let n139 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n135 n138
  let n140 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n54 n56 n139
  let n141 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n131 n140
  let n142 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n141 n70
  let n143 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n142 n2
  let n144 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n143 n70
  let n145 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n108 n144
  let n146 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n5 n75 n145
  let n147 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n146
  let n148 : SymTerm := SymTerm.const (11)
  let n149 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n148
  let n150 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n147 n149
  let n151 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 68 (PtxSem.Semantics.Width.w32))
  let n152 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n151
  let n153 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n152
  let n154 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n150 n153
  let n155 : SymTerm := SymTerm.const (10)
  let n156 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n155
  let n157 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 76 (PtxSem.Semantics.Width.w32))
  let n158 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n157
  let n159 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n158
  let n160 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n156 n159
  let n161 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n154 n160
  let n162 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.roundInt (PtxSem.Semantics.IRnd.rp)) n161
  let n163 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n73 n162
  let n164 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n163 n2
  let n165 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n164 n162
  let n166 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n1
  let n167 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n165 n166
  let n168 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n167 n2
  let n169 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n73 n168
  let n170 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n169 n2
  let n171 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n170 n168
  let n172 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n3 n73 n171
  let n173 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.max)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n172 n2
  let n174 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n173 n21
  let n175 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 156 (PtxSem.Semantics.Width.w32))
  let n176 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.le)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n174 n175
  let n177 : SymTerm := SymTerm.const (16)
  let n178 : SymTerm := SymTerm.const (3)
  let n179 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n173 n178
  let n180 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.le)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n179 n175
  let n181 : SymTerm := SymTerm.const (8)
  let n182 : SymTerm := SymTerm.const (2)
  let n183 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n173 n182
  let n184 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.le)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n183 n175
  let n185 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n173 n2
  let n186 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.gt)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n185 n175
  let n187 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n186 n2 n182
  let n188 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n184 n21 n187
  let n189 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n180 n181 n188
  let n190 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n176 n177 n189
  let n191 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n76 n5
  let n192 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n191 n100 n2
  let n193 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n190 n192
  let n194 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.min)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n193 n151
  let n195 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n0 n194
  let n196 : SymTerm := SymTerm.const (2147483648)
  let n197 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n196 n194
  let n198 : SymTerm := SymTerm.const (4294967296)
  let n199 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n197 n5 n198
  let n200 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n195 n199
  n200

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 48 (PtxSem.Semantics.Width.w64))
  let n1 : SymTerm := SymTerm.const (0)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n0 n1
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 24 (PtxSem.Semantics.Width.w64))
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 56 (PtxSem.Semantics.Width.w64))
  let n5 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n2 n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n5 n1
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n4 n1
  let n8 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 4 (PtxSem.Semantics.Width.w32))
  let n9 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n11 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n10
  let n12 : SymTerm := SymTerm.const (3968)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n11 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n13 n4
  let n15 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n16 : SymTerm := SymTerm.const (31)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n15 n16
  let n18 : SymTerm := SymTerm.const (4)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n9 n22
  let n24 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n7 n9 n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n0 n13
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n25 n19
  let n27 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n26
  let n28 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n27
  let n29 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n2 n24 n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n18 n3
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n30 n13
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n19
  let n33 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n32
  let n34 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n3 n13
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n35 n19
  let n37 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n36
  let n38 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n34 n38
  let n40 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n7 n34 n39
  let n41 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n2 n40 n28
  let n42 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n7 n3 n4
  let n43 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n2 n42 n4
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n13 n43
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n44 n19
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n41 n47
  let n49 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n29 n48
  let n50 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 32 (PtxSem.Semantics.Width.w64))
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n50 n1
  let n52 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n53 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n52
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n18 n13
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n54 n19
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n55 n50
  let n57 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n56
  let n58 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n57
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n13 n19
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n59 n50
  let n61 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n60
  let n62 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n61
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n58 n62
  let n64 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n51 n53 n63
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n49 n64
  let n66 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 96 (PtxSem.Semantics.Width.w32))
  let n67 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n66
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n65 n67
  let n69 : SymTerm := SymTerm.const (1)
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n68 n69
  let n71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n70 n67
  let n72 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 80 (PtxSem.Semantics.Width.w32))
  let n73 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n72
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n73 n69
  let n75 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 64 (PtxSem.Semantics.Width.w32))
  let n76 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n75
  let n77 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 154 (PtxSem.Semantics.Width.w8))
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.ne)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n77 n1
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n78 n69
  let n80 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 40 (PtxSem.Semantics.Width.w64))
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n80 n1
  let n82 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n82 n1
  let n84 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w32))
  let n85 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n84
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n18 n82
  let n87 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n87 n18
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
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n107 n69
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n108 n106
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n88
  let n111 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n110
  let n112 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n111
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n9 n112
  let n114 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n7 n9 n113
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n0 n88
  let n116 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n115
  let n117 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n116
  let n118 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n2 n114 n117
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n30 n88
  let n120 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n119
  let n121 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n120
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n3 n88
  let n123 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n122
  let n124 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n123
  let n125 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n121 n124
  let n126 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n7 n121 n125
  let n127 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n2 n126 n117
  let n128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n88
  let n129 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n128
  let n130 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n129
  let n131 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n127 n130
  let n132 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n6 n118 n131
  let n133 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n18 n88
  let n134 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n133 n50
  let n135 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n134
  let n136 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n135
  let n137 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n88 n50
  let n138 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n137
  let n139 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n138
  let n140 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n136 n139
  let n141 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n51 n53 n140
  let n142 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n132 n141
  let n143 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n142 n67
  let n144 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n143 n69
  let n145 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n144 n67
  let n146 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n109 n145
  let n147 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n1 n76 n146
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
  let n164 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n71 n163
  let n165 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n164 n69
  let n166 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n165 n163
  let n167 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n166 n73
  let n168 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n167 n69
  let n169 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n74 n69 n168
  let n170 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n71 n169
  let n171 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n170 n69
  let n172 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n171 n169
  let n173 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n172 n69
  let n174 : SymTerm := SymTerm.const (16)
  let n175 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n173 n174
  let n176 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 156 (PtxSem.Semantics.Width.w32))
  let n177 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n176
  let n178 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n175 n177
  let n179 : SymTerm := SymTerm.const (8)
  let n180 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n173 n179
  let n181 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n180 n177
  let n182 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n173 n18
  let n183 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n182 n177
  let n184 : SymTerm := SymTerm.const (2)
  let n185 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n173 n184
  let n186 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n185 n177
  let n187 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n186 n184 n69
  let n188 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n183 n18 n187
  let n189 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n181 n179 n188
  let n190 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n178 n174 n189
  let n191 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n79 n69 n102
  let n192 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n190 n191
  let n193 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n192 n153
  n193

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.Out3_Write1_Site212
