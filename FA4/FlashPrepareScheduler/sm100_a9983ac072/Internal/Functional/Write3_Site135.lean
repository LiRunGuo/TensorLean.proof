import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 2 write 3 (site 135): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 10, lifted cells: 0
- Kernel steps: 31, Spec steps: 44, Join steps: 1
- Replay plan: 13 obligations, 16 condRules, 5 kernel stages, 0 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.sm100_a9983ac072.Functional.Write3_Site135
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (nctaidX p_56 tid ctaidX p_32 p_8 p_48 p_16 p_52 ctaidZ ctaidY given_input_n_blocks_per_split nctaidY nctaidZ ntidX p_112 p_128 p_144 : ℤ)
    (e_sz_B : ℤ)
    (e_input_num_splits_static : ℤ)
    (e_input_seqlen_k : List ℤ → ℤ)
    (e_sz_tile_n : ℤ)
    (e_input_seqlen_q : List ℤ → ℤ)
    (e_sz_tile_m : ℤ)
    (e_input_num_sm : ℤ)
    (e_input_nheads_computed : ℤ)
    (e_input_max_kvblocks_in_l2 : ℤ)
    (e_input_qhead_per_khead : ℤ)
    (e_input_zfill_padded_output : ℤ)
    (e_input_n_blocks_per_split : ℤ)
    (e_input_packgqa : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_65 : ℤ → ℤ → ℤ)
    (cut_114 : ℤ → ℤ → ℤ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_input_num_splits_static_nonneg : (0 : ℤ) ≤ e_input_num_splits_static
  h_e_input_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen_k xs
  h_e_sz_tile_n_nonneg : (0 : ℤ) ≤ e_sz_tile_n
  h_e_input_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen_q xs
  h_e_sz_tile_m_nonneg : (0 : ℤ) ≤ e_sz_tile_m
  h_e_input_num_sm_nonneg : (0 : ℤ) ≤ e_input_num_sm
  h_e_input_nheads_computed_nonneg : (0 : ℤ) ≤ e_input_nheads_computed
  h_e_input_qhead_per_khead_nonneg : (0 : ℤ) ≤ e_input_qhead_per_khead
  h_e_input_n_blocks_per_split_nonneg : (0 : ℤ) ≤ e_input_n_blocks_per_split
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (1024 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_32_lo : (0 : ℤ) ≤ p_32
  h_p_32_hi : p_32 < (18446744073709551616 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (18446744073709551616 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_p_112_lo : (0 : ℤ) ≤ p_112
  h_p_112_hi : p_112 < (18446744073709551616 : ℤ)
  h_p_128_lo : (0 : ℤ) ≤ p_128
  h_p_128_hi : p_128 < (18446744073709551616 : ℤ)
  h_p_144_lo : (0 : ℤ) ≤ p_144
  h_p_144_hi : p_144 < (18446744073709551616 : ℤ)
  h_guard_0 : (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) ≠ (31 : ℤ))
  h_guard_1 : ((toSigned .w32 (((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)) + ((((BitVec.ofNat 32 ((((ctaidX * (992 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((((tid) % (32 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)))) < (toSigned .w32 (p_48)))
  h_inView_0 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + (((tid) % (32 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + (((tid) % (32 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_assert_0 : ((0 : ℤ) ≤ (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))
  h_assert_1 : ((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) < (4294967296 : ℤ))
  h_assert_2 : ((¬ ((((0 : ℤ) ≤ (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))) ∧ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ))) < e_sz_B)) ∧ ((tid % (32 : ℤ)) < (31 : ℤ)))) ∨ ((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) = (((max (0 : ℤ) (((e_input_seqlen_k [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) % (4294967296 : ℤ))))
  h_assert_3 : ((¬ (((0 : ℤ) ≤ (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))) ∧ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ))) < e_sz_B))) ∨ ((¬ ((tid % (32 : ℤ)) < (31 : ℤ))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) then ((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) - (4294967296 : ℤ)) else (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) = ((max (0 : ℤ) (((e_input_seqlen_k [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n))))
  h_assert_4 : ((0 : ℤ) ≤ (cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))
  h_assert_5 : ((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) < (4294967296 : ℤ))
  h_assert_6 : (let _s0 : ℤ := (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)));
    let _s1 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + e_input_n_blocks_per_split) - (1 : ℤ)) / e_input_n_blocks_per_split)) (e_input_num_splits_static));
    let _s2 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s3 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + _s2) - (1 : ℤ)) / _s2)) (e_input_num_splits_static));
    let _s4 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n);
    let _s5 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + e_input_n_blocks_per_split) - (1 : ℤ)) / e_input_n_blocks_per_split)) (e_input_num_splits_static));
    let _s6 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s7 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + _s6) - (1 : ℤ)) / _s6)) (e_input_num_splits_static));
    let _s8 : ℤ := (if (given_input_n_blocks_per_split = 1) then (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s5) ((1 : ℤ))) else _s5) else (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s7) ((1 : ℤ))) else _s7)));
    ((¬ ((¬ ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) ∧ ((((0 : ℤ) ≤ _s0) ∧ (_s0 < e_sz_B)) ∧ ((tid % (32 : ℤ)) < (31 : ℤ))))) ∨ ((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) = ((if ((0 : ℤ) < (if (given_input_n_blocks_per_split = 1) then (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s1) ((1 : ℤ))) else _s1) else (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s3) ((1 : ℤ))) else _s3)))) then (((_s4 + _s8) - (1 : ℤ)) / _s8) else _s4) % (4294967296 : ℤ)))))
  h_assert_7 : (let _s0 : ℤ := (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)));
    let _s1 : ℤ := (cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid));
    let _s2 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + e_input_n_blocks_per_split) - (1 : ℤ)) / e_input_n_blocks_per_split)) (e_input_num_splits_static));
    let _s3 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s4 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + _s3) - (1 : ℤ)) / _s3)) (e_input_num_splits_static));
    let _s5 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n);
    let _s6 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + e_input_n_blocks_per_split) - (1 : ℤ)) / e_input_n_blocks_per_split)) (e_input_num_splits_static));
    let _s7 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s8 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + _s7) - (1 : ℤ)) / _s7)) (e_input_num_splits_static));
    let _s9 : ℤ := (if (given_input_n_blocks_per_split = 1) then (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s6) ((1 : ℤ))) else _s6) else (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s8) ((1 : ℤ))) else _s8)));
    ((¬ (((0 : ℤ) ≤ _s0) ∧ (_s0 < e_sz_B))) ∨ ((¬ ((tid % (32 : ℤ)) < (31 : ℤ))) ∨ ((if ((2147483648 : ℤ) ≤ _s1) then (_s1 - (4294967296 : ℤ)) else _s1) = (if ((0 : ℤ) < (if (given_input_n_blocks_per_split = 1) then (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s2) ((1 : ℤ))) else _s2) else (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s4) ((1 : ℤ))) else _s4)))) then (((_s5 + _s9) - (1 : ℤ)) / _s9) else _s5)))))
  h_assert_8 : ((¬ (((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)))) + ((tid) % (32 : ℤ))) < e_sz_B) ∧ (((tid) % (32 : ℤ)) < (31 : ℤ)))) ∨ ((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) = (((max (0 : ℤ) (((e_input_seqlen_k [((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)) + (ctaidX * (992 : ℤ))) + ((tid) % (32 : ℤ)))]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) % (4294967296 : ℤ))))
  h_assert_9 : ((¬ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)))) + ((tid) % (32 : ℤ))) < e_sz_B)) ∨ ((¬ (((tid) % (32 : ℤ)) < (31 : ℤ))) ∨ ((((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) = ((max (0 : ℤ) (((e_input_seqlen_k [((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)) + (ctaidX * (992 : ℤ))) + ((tid) % (32 : ℤ)))]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)))))
  h_assert_10 : (let _s0 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)) + (ctaidX * (992 : ℤ))) + ((tid) % (32 : ℤ)))]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ));
    let _s1 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s2 : ℤ := (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s0 + _s1) - (1 : ℤ)) / _s1)) (e_input_num_splits_static))) ((1 : ℤ))));
    ((¬ ((¬ ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) ∧ (((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)))) + ((tid) % (32 : ℤ))) < e_sz_B) ∧ (((tid) % (32 : ℤ)) < (31 : ℤ))))) ∨ ((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) = ((if ((0 : ℤ) < _s2) then (((_s0 + _s2) - (1 : ℤ)) / _s2) else _s0) % (4294967296 : ℤ)))))
  h_assert_11 : (let _s0 : ℤ := (cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ))));
    let _s1 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)) + (ctaidX * (992 : ℤ))) + ((tid) % (32 : ℤ)))]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ));
    let _s2 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s3 : ℤ := (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s1 + _s2) - (1 : ℤ)) / _s2)) (e_input_num_splits_static))) ((1 : ℤ))));
    ((¬ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)))) + ((tid) % (32 : ℤ))) < e_sz_B)) ∨ ((¬ (((tid) % (32 : ℤ)) < (31 : ℤ))) ∨ (((_s0 - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ _s0) then (0 : ℤ) else (4294967296 : ℤ))) = (if ((0 : ℤ) < _s3) then (((_s1 + _s3) - (1 : ℤ)) / _s3) else _s1)))))
  h_pre_0 : (¬ (e_input_packgqa = (1 : ℤ)))
  h_pre_1 : (e_input_zfill_padded_output = (1 : ℤ))
  h_pre_2 : (¬ (given_input_n_blocks_per_split = 1))
  h_pre_3 : ((0 : ℤ) < e_sz_tile_m)
  h_pre_4 : ((0 : ℤ) < e_sz_tile_n)
  h_pre_5 : ((0 : ℤ) < e_input_nheads_computed)
  h_pre_6 : ((0 : ℤ) < e_input_qhead_per_khead)
  h_pre_7 : ((0 : ℤ) < e_input_num_sm)
  h_pre_8 : ((0 : ℤ) < e_input_num_splits_static)
  h_pre_9 : (((16 : ℤ) * e_input_qhead_per_khead) < (2147483648 : ℤ))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((e_input_seqlen_q [j_0]) + e_sz_tile_m) ≤ (2147483648 : ℤ)) ∧ ((((e_input_seqlen_k [j_0]) + e_sz_tile_n) ≤ (2147483648 : ℤ)) ∧ (((16 : ℤ) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n)) < (2147483648 : ℤ)))))
  h_pre_11 : ((((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) ∨ (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((e_input_seqlen_q [j_0]) + e_sz_tile_m) - (1 : ℤ))) / e_sz_tile_m) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n))) < (2147483648 : ℤ)) ∧ (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + (max ((0 : ℤ)) ((1 : ℤ)))) ≤ (2147483648 : ℤ)))))
  h_pre_12 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ ((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))))))) = (e_input_seqlen_q [j_0])))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ ((p_32 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_32 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((((toSigned .w32 (mem_32 ((p_32 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_32 + ((j_0 * (1 : ℤ)) * (4 : ℤ))))))) - (0 : ℤ)) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) = (e_input_seqlen_k [j_0])))))
  h_pre_14 : ((128 : ℤ) = e_sz_tile_m)
  h_pre_15 : ((128 : ℤ) = e_sz_tile_n)
  h_pre_16 : ((1 : ℤ) = e_input_qhead_per_khead)
  h_pre_17 : ((4 : ℤ) = e_input_nheads_computed)
  h_pre_18 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_input_num_sm)
  h_pre_19 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_input_num_splits_static)
  h_pre_20 : ((512 : ℤ) = e_input_max_kvblocks_in_l2)
  h_pre_21 : ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_22 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (991 : ℤ)) / (992 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_23 : (ntidX = (1024 : ℤ))
  h_pre_24 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_112 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_112 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_128 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_128 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_144 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_144 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((0 : ℤ) ≤ (p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((0 : ℤ) ≤ (p_32 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {nctaidX p_56 tid ctaidX p_32 p_8 p_48 p_16 p_52 ctaidZ ctaidY given_input_n_blocks_per_split nctaidY nctaidZ ntidX p_112 p_128 p_144 : ℤ}
  {e_sz_B : ℤ}
  {e_input_num_splits_static : ℤ}
  {e_input_seqlen_k : List ℤ → ℤ}
  {e_sz_tile_n : ℤ}
  {e_input_seqlen_q : List ℤ → ℤ}
  {e_sz_tile_m : ℤ}
  {e_input_num_sm : ℤ}
  {e_input_nheads_computed : ℤ}
  {e_input_max_kvblocks_in_l2 : ℤ}
  {e_input_qhead_per_khead : ℤ}
  {e_input_zfill_padded_output : ℤ}
  {e_input_n_blocks_per_split : ℤ}
  {e_input_packgqa : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_65 : ℤ → ℤ → ℤ}
  {cut_114 : ℤ → ℤ → ℤ}
  (H : CertHyps nctaidX p_56 tid ctaidX p_32 p_8 p_48 p_16 p_52 ctaidZ ctaidY given_input_n_blocks_per_split nctaidY nctaidZ ntidX p_112 p_128 p_144 e_sz_B e_input_num_splits_static e_input_seqlen_k e_sz_tile_n e_input_seqlen_q e_sz_tile_m e_input_num_sm e_input_nheads_computed e_input_max_kvblocks_in_l2 e_input_qhead_per_khead e_input_zfill_padded_output e_input_n_blocks_per_split e_input_packgqa mem_32 memReal_32 cut_65 cut_114)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_0 :
    (((ctaidZ * (140737488355328 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidZ * (140737488355328 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_1 :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) % (18446744073709551616 : ℤ)) = ((ctaidZ * (140737488355328 : ℤ)) + ctaidX)) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 :
    (((ctaidY * (2147483648 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidY * (2147483648 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_4 (hg_0 : ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (1024 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_5 (hg_0 : ¬ ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (1024 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (16 : ℤ)) % (4294967296 : ℤ)) = (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (4 : ℤ)) % (4294967296 : ℤ)) = (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    ((((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (8 : ℤ)) % (4294967296 : ℤ)) = (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_9 (hg_0 : ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) (hg_1 : ¬ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ))))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (1024 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_10 (hg_0 : ¬ ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) (hg_1 : ¬ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ))))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (1024 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 (hg_0 : ¬ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ))))) :
    ((((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (2 : ℤ)) % (4294967296 : ℤ)) = (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ)))) := by
  recon_cert_int

private lemma idx_in_range :
    let idx := (ctaidX * (992 : ℤ) + (31 : ℤ) * (((tid / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (32 : ℤ))) + tid % (32 : ℤ)
    0 ≤ idx ∧ idx < e_sz_B ∧ tid % (32 : ℤ) < 31 ∧
      ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + (((tid) % (32 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)))) % (18446744073709551616 : ℤ)) = idx ∧
      (((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) ↔ (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ)))) := by
  have hcx_lo := H.h_ctaidX_lo; have hcx_hi := H.h_ctaidX_hi
  have htid_lo := H.htid_lo; have htid_hi := H.htid_hi
  have hg0 := H.h_guard_0
  rw [int_tmod_eq_emod_of_nonneg htid_lo (by decide)] at hg0
  have hg0' : tid % 32 < 31 := by
    have : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  have hcx_s : toSigned .w32 (ctaidX % 4294967296) = ctaidX :=
    toSigned_w32_emod_of_bounds (by omega) hcx_hi
  have hnx := H.h_pre_22 0 (by decide)
  simp only [ite_true] at hnx
  have hB_lt : e_sz_B < 2147483648 := by
    have h1 := H.h_pre_21; have := H.h_p_48_lo; have := H.h_p_48_hi
    rw [Int.emod_eq_of_lt ‹_› ‹_›] at h1
    simp only [toSigned_w32] at h1; split_ifs at h1 <;> omega
  have hB_nn := H.h_e_sz_B_nonneg
  have hnx_eq : nctaidX = (e_sz_B + 991) / 992 := by rw [hnx, H.h_pre_21]
  have hp56_eq : p_56 = e_input_num_splits_static := by
    have h1 := H.h_pre_19; have := H.h_p_56_lo; have := H.h_p_56_hi; have := H.h_pre_8
    rw [Int.emod_eq_of_lt ‹_› ‹_›] at h1
    simp only [toSigned_w32] at h1; split_ifs at h1 <;> omega
  have hcx_lt : ctaidX < (e_sz_B + 991) / 992 := by
    have := H.h_ctaidX_lt_nctaidX; rw [hnx_eq] at this; exact this
  have hdiv : (tid / 32) % 18446744073709551616 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have hdiv32 : (tid / 32) % 32 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have hiv := H.h_inView_1
  rw [hcx_s, hdiv, hdiv32] at hiv
  have hmod : (ctaidX * 992 + (tid % 32 + tid / 32 * 31)) % 18446744073709551616 =
      ctaidX * 992 + (tid % 32 + tid / 32 * 31) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod] at hiv
  refine ⟨by rw [hdiv, hdiv32]; omega, by rw [hdiv, hdiv32]; omega, hg0', ?_, by omega⟩
  rw [hcx_s, hdiv, hdiv32, hmod]; ring

/-- equalBy intEq () -/
private lemma obl_join_29 :
    (let _s0 : ℤ := ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ));
    let _s1 : ℤ := ((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + _s0) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((_s0 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ));
    let _s2 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s3 : ℤ := (max ((min ((((_s1 + _s2) - (1 : ℤ)) / _s2)) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ)));
    let _s4 : ℤ := (if ((0 : ℤ) < _s3) then (((_s1 + _s3) - (1 : ℤ)) / _s3) else _s1);
    let _s5 : ℤ := (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then _s1 else (_s4 + (if (_s4 < (0 : ℤ)) then (4294967296 : ℤ) else (0 : ℤ))));
    let _s6 : ℤ := ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ));
    let _s7 : ℤ := ((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + _s6) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((_s6 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ));
    let _s8 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s9 : ℤ := (if (((992 : ℤ) < (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) ∨ ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s7 + _s8) - (1 : ℤ)) / _s8)) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))));
    let _s10 : ℤ := (if ((0 : ℤ) < _s9) then (((_s7 + _s9) - (1 : ℤ)) / _s9) else _s7);
    ((if (((toSigned .w32 (((_s5 * (16 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) ∨ (((toSigned .w32 (((_s5 * (4 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) ∨ ((toSigned .w32 (((_s5 * (8 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 (((_s5 * (2 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) = (min ((if ((_s10 * (16 : ℤ)) ≤ (512 : ℤ)) then (16 : ℤ) else (if ((_s10 * (8 : ℤ)) ≤ (512 : ℤ)) then (8 : ℤ) else (if ((_s10 * (4 : ℤ)) ≤ (512 : ℤ)) then (4 : ℤ) else (if ((_s10 * (2 : ℤ)) ≤ (512 : ℤ)) then (2 : ℤ) else (1 : ℤ)))))) ((4 : ℤ))))) := by
  obtain ⟨hidx_lo, hidx_hi, _, _, hcond_iff⟩ := idx_in_range H
  dsimp only
  rw [toSigned_w32_emod_w64_of_bounds H.h_ctaidX_lo H.h_ctaidX_hi, H.h_pre_21, H.h_pre_19]
  set w := ((tid / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (32 : ℤ)
  set idx := (ctaidX * (992 : ℤ) + (31 : ℤ) * w) + tid % (32 : ℤ)
  have hp13 := (H.h_pre_13 idx (Finset.mem_Ico.mpr ⟨hidx_lo, hidx_hi⟩)).2.2
  simp only [sub_zero] at hp13
  have ha1 : ((((4 : ℤ) + w * 124) + ctaidX * 3968) + (tid % 32) * 4) + p_32 = p_32 + (idx + 1) * 1 * 4 := by
    simp only [idx]; ring
  have ha2 : (((w * 124) + ctaidX * 3968) + (tid % 32) * 4) + p_32 = p_32 + idx * 1 * 4 := by
    simp only [idx]; ring
  rw [ha1, ha2, hp13]
  set nb := (max (0 : ℤ) ((e_input_seqlen_k [idx] + 128) - 1)) / 128
  have hnb_nn : 0 ≤ nb := by
    have := H.h_e_input_seqlen_k_nonneg [idx]; omega
  have hnb_16 : 16 * nb < 2147483648 := by
    have := (H.h_pre_10 idx (Finset.mem_Ico.mpr ⟨hidx_lo, hidx_hi⟩)).2.2
    rw [← H.h_pre_15] at this; exact this
  set s3 := max (min (((nb + max (0 : ℤ) 1) - 1) / max (0 : ℤ) 1) e_input_num_splits_static) 1
  have hs3_pos : 1 ≤ s3 := le_max_right _ _
  have hdiv_le : (nb + s3 - 1) / s3 ≤ nb := by
    have h1 : nb + s3 - 1 < (nb + 1) * s3 := by nlinarith
    have h2 : (nb + s3 - 1) / s3 < nb + 1 := Int.ediv_lt_of_lt_mul (by omega) (by linarith)
    omega
  have hdiv_nn : 0 ≤ (nb + s3 - 1) / s3 := Int.ediv_nonneg (by omega) (by omega)
  have hs5_eq_s10 :
      (if (nctaidX > 1 ∨ p_56 = 1) then nb else
        (if (0 < s3) then (nb + s3 - 1) / s3 else nb) +
          if (if (0 < s3) then (nb + s3 - 1) / s3 else nb) < 0 then 4294967296 else 0) =
      (if (0 < if (992 < e_sz_B ∨ e_input_num_splits_static = 1) then 1 else s3) then
        (nb + (if (992 < e_sz_B ∨ e_input_num_splits_static = 1) then 1 else s3) - 1) /
          (if (992 < e_sz_B ∨ e_input_num_splits_static = 1) then 1 else s3)
       else nb) := by
    by_cases hc : nctaidX > 1 ∨ p_56 = 1
    · rw [if_pos hc, if_pos (hcond_iff.mp hc)]; simp
    · rw [if_neg hc, if_neg (fun h => hc (hcond_iff.mpr h)), if_pos (by omega), if_neg (by omega), add_zero]
  set v := if (nctaidX > 1 ∨ p_56 = 1) then nb else
      (if (0 < s3) then (nb + s3 - 1) / s3 else nb) +
        if (if (0 < s3) then (nb + s3 - 1) / s3 else nb) < 0 then 4294967296 else 0
  have hv_nn : 0 ≤ v := by
    dsimp only [v]; split_ifs <;> omega
  have hv_le : v ≤ nb := by
    dsimp only [v]; split_ifs <;> omega
  rw [← hs5_eq_s10]
  rw [toSigned_w32_emod_of_bounds (by clear H ha1 ha2 hp13; omega : -2147483648 ≤ v * 16) (by clear H ha1 ha2 hp13; omega : v * 16 < 2147483648),
      toSigned_w32_emod_of_bounds (by clear H ha1 ha2 hp13; omega : -2147483648 ≤ v * 4) (by clear H ha1 ha2 hp13; omega : v * 4 < 2147483648),
      toSigned_w32_emod_of_bounds (by clear H ha1 ha2 hp13; omega : -2147483648 ≤ v * 8) (by clear H ha1 ha2 hp13; omega : v * 8 < 2147483648),
      toSigned_w32_emod_of_bounds (by clear H ha1 ha2 hp13; omega : -2147483648 ≤ v * 2) (by clear H ha1 ha2 hp13; omega : v * 2 < 2147483648)]
  clear H ha1 ha2 hp13 hs5_eq_s10
  split_ifs <;> omega

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((ctaidZ * (140737488355328 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidZ * (140737488355328 : ℤ))) := by
  recon_rule_step [obl_rule_0 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) % (18446744073709551616 : ℤ)) = ((ctaidZ * (140737488355328 : ℤ)) + ctaidX)) := by
  recon_rule_step [obl_rule_1 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    (((ctaidY * (2147483648 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidY * (2147483648 : ℤ))) := by
  recon_rule_step [obl_rule_2 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_3 :
    (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_4 (hg_0 : ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) :
    (((tid) % (1024 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_4 H hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_5 (hg_0 : ¬ ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) :
    (((tid) % (1024 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_5 H hg_0]

/-- CondRule (kernel): "a choice of integers of one operation, the operation at the choice of the operand they differ in" [apply_ite: (c ? f a z : f b z) = f (c ? a : b) z, (c ? f z a : f z b) = f z (c ? a : b), (c ? g a : ] -/
private lemma rule_step_6 :
    ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))) = (((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (16 : ℤ)) % (4294967296 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    ((((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (16 : ℤ)) % (4294967296 : ℤ)) = (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a choice of integers of one operation, the operation at the choice of the operand they differ in" [apply_ite: (c ? f a z : f b z) = f (c ? a : b) z, (c ? f z a : f z b) = f z (c ? a : b), (c ? g a : ] -/
private lemma rule_step_8 :
    ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))) = (((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (4 : ℤ)) % (4294967296 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (4 : ℤ)) % (4294967296 : ℤ)) = (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a choice of integers of one operation, the operation at the choice of the operand they differ in" [apply_ite: (c ? f a z : f b z) = f (c ? a : b) z, (c ? f z a : f z b) = f z (c ? a : b), (c ? g a : ] -/
private lemma rule_step_10 :
    ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))) = (((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (8 : ℤ)) % (4294967296 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_11 :
    ((((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (8 : ℤ)) % (4294967296 : ℤ)) = (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_12 (hg_0 : ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) (hg_1 : ¬ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ))))) :
    (((tid) % (1024 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_9 H hg_0 hg_1]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_13 (hg_0 : ¬ ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) (hg_1 : ¬ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ))))) :
    (((tid) % (1024 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_10 H hg_0 hg_1]

/-- CondRule (kernel): "a choice of integers of one operation, the operation at the choice of the operand they differ in" [apply_ite: (c ? f a z : f b z) = f (c ? a : b) z, (c ? f z a : f z b) = f z (c ? a : b), (c ? g a : ] -/
private lemma rule_step_14 (hg_0 : ¬ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ))))) :
    ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ))) = (((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (2 : ℤ)) % (4294967296 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_15 (hg_0 : ¬ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ))))) :
    ((((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) else (cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) * (2 : ℤ)) % (4294967296 : ℤ)) = (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H hg_0]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) =
    (if (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) =
    (if (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

/-- Kernel stage 2: `norm.r0.a.rules0` -/
private lemma stage_k_2 :
    (if (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) =
    (if (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) := by
  recon_apply_rules [rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H]

/-- Kernel stage 3: `norm.r0.a.normal0` -/
private lemma stage_k_3 :
    (if (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) =
    (if (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) := by
  recon_stage_normal

/-- Kernel stage 4: `substituteDefinitions` -/
private lemma stage_k_4 :
    (if (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) * (2 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) =
    (let _s0 : ℤ := ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ));
    let _s1 : ℤ := ((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + _s0) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((_s0 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ));
    let _s2 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s3 : ℤ := (max ((min ((((_s1 + _s2) - (1 : ℤ)) / _s2)) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ)));
    let _s4 : ℤ := (if ((0 : ℤ) < _s3) then (((_s1 + _s3) - (1 : ℤ)) / _s3) else _s1);
    let _s5 : ℤ := (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then _s1 else (_s4 + (if (_s4 < (0 : ℤ)) then (4294967296 : ℤ) else (0 : ℤ))));
    (if (((toSigned .w32 (((_s5 * (16 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) ∨ (((toSigned .w32 (((_s5 * (4 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) ∨ ((toSigned .w32 (((_s5 * (8 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 (((_s5 * (2 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ)))) := by
  obtain ⟨hidx_lo, hidx_hi, ht31, _, hcond_iff⟩ := idx_in_range H
  set w := ((tid / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (32 : ℤ)
  set idx := (ctaidX * (992 : ℤ) + (31 : ℤ) * w) + tid % (32 : ℤ)
  have hidx_eq : (w * 31 + ctaidX * 992) + tid % 32 = idx := by ring
  have hp13 := (H.h_pre_13 idx (Finset.mem_Ico.mpr ⟨hidx_lo, hidx_hi⟩)).2.2
  simp only [sub_zero] at hp13
  have ha1 : ((((4 : ℤ) + w * 124) + ctaidX * 3968) + (tid % 32) * 4) + p_32 = p_32 + (idx + 1) * 1 * 4 := by
    simp only [idx]; ring
  have ha2 : (((w * 124) + ctaidX * 3968) + (tid % 32) * 4) + p_32 = p_32 + idx * 1 * 4 := by
    simp only [idx]; ring
  set nb := (max (0 : ℤ) ((e_input_seqlen_k [idx] + 128) - 1)) / 128
  have hnb_nn : 0 ≤ nb := by have := H.h_e_input_seqlen_k_nonneg [idx]; omega
  have hnb_lt : nb < 2147483648 := by
    have := (H.h_pre_10 idx (Finset.mem_Ico.mpr ⟨hidx_lo, hidx_hi⟩)).2.2
    rw [← H.h_pre_15] at this; omega
  have hcut65 : cut_65 (((ctaidZ * 140737488355328) + ctaidX) + ctaidY * 2147483648) (tid % 1024) = nb := by
    have ha8 := H.h_assert_8
    rw [rule_step_3 H] at ha8
    have h := ha8.resolve_left (fun h => h ⟨hidx_hi, ht31⟩)
    rw [hidx_eq] at h
    rw [h, Int.emod_eq_of_lt hnb_nn (by omega)]
  dsimp only
  rw [ha1, ha2, hp13, H.h_pre_19, hcut65]
  by_cases hc : nctaidX > 1 ∨ p_56 = 1
  · simp only [if_pos hc]; rfl
  · have ha10 := H.h_assert_10
    dsimp only at ha10
    rw [rule_step_3 H] at ha10
    have h114 := ha10.resolve_left (fun h => h ⟨hc, hidx_hi, ht31⟩)
    rw [hidx_eq, if_neg (fun h => hc (hcond_iff.mpr h))] at h114
    set s3 := max (min (((nb + max (0 : ℤ) 1) - 1) / max (0 : ℤ) 1) e_input_num_splits_static) 1
    have hs3_pos : 1 ≤ s3 := le_max_right _ _
    have hdiv_le : (nb + s3 - 1) / s3 ≤ nb := by
      have h1 : nb + s3 - 1 < (nb + 1) * s3 := by nlinarith
      have h2 : (nb + s3 - 1) / s3 < nb + 1 := Int.ediv_lt_of_lt_mul (by omega) (by linarith)
      omega
    have hdiv_nn : 0 ≤ (nb + s3 - 1) / s3 := Int.ediv_nonneg (by omega) (by omega)
    rw [if_pos (by omega : 0 < s3), Int.emod_eq_of_lt hdiv_nn (by omega)] at h114
    simp only [if_neg hc, h114, if_pos (by omega : 0 < s3)]
    change (if
        toSigned Width.w32 ((nb + s3 - 1) / s3 * 16 % 4294967296) < 513 ∨
          toSigned Width.w32 ((nb + s3 - 1) / s3 * 4 % 4294967296) < 513 ∨
            toSigned Width.w32 ((nb + s3 - 1) / s3 * 8 % 4294967296) < 513 then
      4
    else if toSigned Width.w32 ((nb + s3 - 1) / s3 * 2 % 4294967296) < 513 then 2 else 1) =
    if
        toSigned Width.w32 (((nb + s3 - 1) / s3 + if (nb + s3 - 1) / s3 < 0 then 4294967296 else 0) * 16 % 4294967296) < 513 ∨
          toSigned Width.w32 (((nb + s3 - 1) / s3 + if (nb + s3 - 1) / s3 < 0 then 4294967296 else 0) * 4 % 4294967296) < 513 ∨
            toSigned Width.w32 (((nb + s3 - 1) / s3 + if (nb + s3 - 1) / s3 < 0 then 4294967296 else 0) * 8 % 4294967296) < 513 then
      4
    else if toSigned Width.w32 (((nb + s3 - 1) / s3 + if (nb + s3 - 1) / s3 < 0 then 4294967296 else 0) * 2 % 4294967296) < 513 then 2 else 1
    simp only [not_lt.mpr hdiv_nn, ite_false, add_zero]

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) =
    (let _s0 : ℤ := ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ));
    let _s1 : ℤ := ((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + _s0) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((_s0 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ));
    let _s2 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s3 : ℤ := (max ((min ((((_s1 + _s2) - (1 : ℤ)) / _s2)) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ)));
    let _s4 : ℤ := (if ((0 : ℤ) < _s3) then (((_s1 + _s3) - (1 : ℤ)) / _s3) else _s1);
    let _s5 : ℤ := (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then _s1 else (_s4 + (if (_s4 < (0 : ℤ)) then (4294967296 : ℤ) else (0 : ℤ))));
    (if (((toSigned .w32 (((_s5 * (16 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) ∨ (((toSigned .w32 (((_s5 * (4 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) ∨ ((toSigned .w32 (((_s5 * (8 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 (((_s5 * (2 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ)))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (let _s0 : ℤ := ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ));
    let _s1 : ℤ := ((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + _s0) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((_s0 + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ));
    let _s2 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s3 : ℤ := (max ((min ((((_s1 + _s2) - (1 : ℤ)) / _s2)) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ)));
    let _s4 : ℤ := (if ((0 : ℤ) < _s3) then (((_s1 + _s3) - (1 : ℤ)) / _s3) else _s1);
    let _s5 : ℤ := (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then _s1 else (_s4 + (if (_s4 < (0 : ℤ)) then (4294967296 : ℤ) else (0 : ℤ))));
    (if (((toSigned .w32 (((_s5 * (16 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) ∨ (((toSigned .w32 (((_s5 * (4 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) ∨ ((toSigned .w32 (((_s5 * (8 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 (((_s5 * (2 : ℤ)) % (4294967296 : ℤ)))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ)))) =
    (let _s0 : ℤ := ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ));
    let _s1 : ℤ := ((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + _s0) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((_s0 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ));
    let _s2 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s3 : ℤ := (if (((992 : ℤ) < (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) ∨ ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s1 + _s2) - (1 : ℤ)) / _s2)) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))));
    let _s4 : ℤ := (if ((0 : ℤ) < _s3) then (((_s1 + _s3) - (1 : ℤ)) / _s3) else _s1);
    (min ((if ((_s4 * (16 : ℤ)) ≤ (512 : ℤ)) then (16 : ℤ) else (if ((_s4 * (8 : ℤ)) ≤ (512 : ℤ)) then (8 : ℤ) else (if ((_s4 * (4 : ℤ)) ≤ (512 : ℤ)) then (4 : ℤ) else (if ((_s4 * (2 : ℤ)) ≤ (512 : ℤ)) then (2 : ℤ) else (1 : ℤ)))))) ((4 : ℤ)))) :=
  obl_join_29 H

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    (let _s0 : ℤ := ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ));
    let _s1 : ℤ := ((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + _s0) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((_s0 + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ));
    let _s2 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s3 : ℤ := (if (((992 : ℤ) < (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) ∨ ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s1 + _s2) - (1 : ℤ)) / _s2)) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))));
    let _s4 : ℤ := (if ((0 : ℤ) < _s3) then (((_s1 + _s3) - (1 : ℤ)) / _s3) else _s1);
    (min ((if ((_s4 * (16 : ℤ)) ≤ (512 : ℤ)) then (16 : ℤ) else (if ((_s4 * (8 : ℤ)) ≤ (512 : ℤ)) then (8 : ℤ) else (if ((_s4 * (4 : ℤ)) ≤ (512 : ℤ)) then (4 : ℤ) else (if ((_s4 * (2 : ℤ)) ≤ (512 : ℤ)) then (2 : ℤ) else (1 : ℤ)))))) ((4 : ℤ)))) =
    (let _s0 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + (((tid) % (32 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)))) % (18446744073709551616 : ℤ))]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n);
    let _s1 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s2 : ℤ := (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s0 + _s1) - (1 : ℤ)) / _s1)) (e_input_num_splits_static))) ((1 : ℤ))));
    let _s3 : ℤ := (if ((0 : ℤ) < _s2) then (((_s0 + _s2) - (1 : ℤ)) / _s2) else _s0);
    (min (((if ((_s3 * (16 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (16 : ℤ) else (if ((_s3 * (8 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (8 : ℤ) else (if ((_s3 * (4 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (4 : ℤ) else (if ((_s3 * (2 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (2 : ℤ) else (1 : ℤ))))) * e_input_qhead_per_khead)) (e_input_nheads_computed))) := by
  obtain ⟨hidx_lo, hidx_hi, _, hidx_rhs, _⟩ := idx_in_range H
  dsimp only
  rw [toSigned_w32_emod_w64_of_bounds H.h_ctaidX_lo H.h_ctaidX_hi, hidx_rhs, H.h_pre_21, H.h_pre_19,
      ← H.h_pre_15, ← H.h_pre_16, ← H.h_pre_17, ← H.h_pre_20, mul_one]
  set w := ((tid / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (32 : ℤ)
  set idx := (ctaidX * (992 : ℤ) + (31 : ℤ) * w) + tid % (32 : ℤ)
  have hp13 := (H.h_pre_13 idx (Finset.mem_Ico.mpr ⟨hidx_lo, hidx_hi⟩)).2.2
  simp only [sub_zero] at hp13
  have ha1 : ((((4 : ℤ) + w * 124) + ctaidX * 3968) + (tid % 32) * 4) + p_32 = p_32 + (idx + 1) * 1 * 4 := by
    simp only [idx]; ring
  have ha2 : (((w * 124) + ctaidX * 3968) + (tid % 32) * 4) + p_32 = p_32 + idx * 1 * 4 := by
    simp only [idx]; ring
  rw [ha1, ha2, hp13]

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (16 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ (((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (4 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) ∨ ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (8 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)))) then (4 : ℤ) else (if ((toSigned .w32 ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ)) else (((cut_114 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) * (2 : ℤ)) % (4294967296 : ℤ))))) < (513 : ℤ)) then (2 : ℤ) else (1 : ℤ))) =
    (let _s0 : ℤ := ((max (0 : ℤ) (((e_input_seqlen_k [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + (((tid) % (32 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)))) % (18446744073709551616 : ℤ))]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n);
    let _s1 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s2 : ℤ := (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((_s0 + _s1) - (1 : ℤ)) / _s1)) (e_input_num_splits_static))) ((1 : ℤ))));
    let _s3 : ℤ := (if ((0 : ℤ) < _s2) then (((_s0 + _s2) - (1 : ℤ)) / _s2) else _s0);
    (min (((if ((_s3 * (16 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (16 : ℤ) else (if ((_s3 * (8 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (8 : ℤ) else (if ((_s3 * (4 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (4 : ℤ) else (if ((_s3 * (2 : ℤ)) ≤ e_input_max_kvblocks_in_l2) then (2 : ℤ) else (1 : ℤ))))) * e_input_qhead_per_khead)) (e_input_nheads_computed))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.nctaidX))
  let n1 : SymTerm := SymTerm.const (1)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.gt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n0 n1
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 56 (PtxSem.Semantics.Width.w32))
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) n3 n1
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n2 n4
  let n6 : SymTerm := SymTerm.const (4)
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n8 : SymTerm := SymTerm.const (5)
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n7 n8
  let n10 : SymTerm := SymTerm.const (31)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n10
  let n12 : SymTerm := SymTerm.const (124)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n11 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n6 n13
  let n15 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n16 : SymTerm := SymTerm.const (3968)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n7 n10
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n19 n6
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n18 n20
  let n22 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 32 (PtxSem.Semantics.Width.w64))
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n21 n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n24
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n13 n17
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n26 n20
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n27 n22
  let n29 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n28
  let n30 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n25 n30
  let n32 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n33 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n33
  let n35 : SymTerm := SymTerm.const (128)
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n34 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n36 n1
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n37 n35
  let n39 : SymTerm := SymTerm.const (0)
  let n40 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 48 (PtxSem.Semantics.Width.w32))
  let n41 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n40
  let n42 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n6 n42
  let n44 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n44 n6
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n46
  let n48 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n47
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n42 n45
  let n50 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n49
  let n51 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n50
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n48 n51
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n52 n35
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n53 n1
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n54 n35
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n6 n45
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n56 n22
  let n58 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n57
  let n59 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n58
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n45 n22
  let n61 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n60
  let n62 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n61
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n59 n62
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n63 n33
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n64 n35
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n65 n1
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n66 n35
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n55 n67
  let n69 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n39 n41 n68
  let n70 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n69
  let n71 : SymTerm := SymTerm.const (11)
  let n72 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n71
  let n73 : SymTerm := SymTerm.const (10)
  let n74 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n73
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n72 n74
  let n76 : SymTerm := SymTerm.const (2)
  let n77 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 52 (PtxSem.Semantics.Width.w32))
  let n78 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n77
  let n79 : SymTerm := SymTerm.const (-1)
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n78 n79
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n80 n1
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n44 n81
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n78 n82
  let n84 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n83
  let n85 : SymTerm := SymTerm.const (872)
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n44 n85
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n35 n86
  let n88 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n87
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n84 n88
  let n90 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n39 n76 n89
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.max)) n75 n90
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n70 n91
  let n93 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n6
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n92 n93
  let n95 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n78
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n94 n95
  let n97 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.roundInt (PtxSem.Semantics.IRnd.rm)) n96
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n97 n1
  let n99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n38 n98
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n99 n1
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n100 n98
  let n102 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n3
  let n103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n101 n102
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n103 n1
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n39 n104
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n38 n104
  let n107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n106 n1
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n107 n104
  let n109 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n105 n108 n38
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n109 n39
  let n111 : SymTerm := SymTerm.const (4294967296)
  let n112 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n110 n111 n39
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n109 n112
  let n114 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n5 n38 n113
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n114 n6
  let n116 : SymTerm := SymTerm.const (513)
  let n117 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n115 n116
  let n118 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n114 n76
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n118 n116
  let n120 : SymTerm := SymTerm.const (3)
  let n121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n114 n120
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n121 n116
  let n123 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n119 n122
  let n124 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n117 n123
  let n125 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n114 n1
  let n126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n125 n116
  let n127 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n126 n76 n1
  let n128 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n124 n6 n127
  n128

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (992)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 48 (PtxSem.Semantics.Width.w32))
  let n3 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n2
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n1 n3
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 56 (PtxSem.Semantics.Width.w32))
  let n6 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n5
  let n7 : SymTerm := SymTerm.const (1)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n6 n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n4 n8
  let n10 : SymTerm := SymTerm.const (4)
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n12 : SymTerm := SymTerm.const (5)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n12
  let n14 : SymTerm := SymTerm.const (31)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.const (124)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n10 n17
  let n19 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n20 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n19
  let n21 : SymTerm := SymTerm.const (3968)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n18 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n11 n14
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n24 n10
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n23 n25
  let n27 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 32 (PtxSem.Semantics.Width.w64))
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n26 n27
  let n29 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n28
  let n30 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n22
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n25
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n32 n27
  let n34 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n33
  let n35 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n30 n35
  let n37 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n38 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n38
  let n40 : SymTerm := SymTerm.const (128)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n39 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n41 n7
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n42 n40
  let n44 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n10 n44
  let n46 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n46 n10
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n45 n47
  let n49 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n48
  let n50 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n49
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n44 n47
  let n52 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n51
  let n53 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n52
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n50 n53
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n54 n40
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n55 n7
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n56 n40
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n10 n47
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n58 n27
  let n60 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n59
  let n61 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n60
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n47 n27
  let n63 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n62
  let n64 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n63
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n61 n64
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n65 n38
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n66 n40
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n67 n7
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n68 n40
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n57 n69
  let n71 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n0 n3 n70
  let n72 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n71
  let n73 : SymTerm := SymTerm.const (11)
  let n74 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n73
  let n75 : SymTerm := SymTerm.const (10)
  let n76 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n75
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n74 n76
  let n78 : SymTerm := SymTerm.const (2)
  let n79 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 52 (PtxSem.Semantics.Width.w32))
  let n80 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n79
  let n81 : SymTerm := SymTerm.const (-1)
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n80 n81
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n82 n7
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n46 n83
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n80 n84
  let n86 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n85
  let n87 : SymTerm := SymTerm.const (872)
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n46 n87
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n40 n88
  let n90 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n89
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n86 n90
  let n92 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n78 n91
  let n93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.max)) n77 n92
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n72 n93
  let n95 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n10
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n94 n95
  let n97 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n80
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n96 n97
  let n99 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.roundInt (PtxSem.Semantics.IRnd.rm)) n98
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n99 n7
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n100
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n101 n7
  let n103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n102 n100
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n103 n6
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n104 n7
  let n106 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n7 n105
  let n107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n0 n106
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n106
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n108 n7
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n109 n106
  let n111 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n107 n110 n43
  let n112 : SymTerm := SymTerm.const (16)
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n111 n112
  let n114 : SymTerm := SymTerm.const (512)
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n113 n114
  let n116 : SymTerm := SymTerm.const (8)
  let n117 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n111 n116
  let n118 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n117 n114
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n111 n10
  let n120 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n119 n114
  let n121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n111 n78
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n121 n114
  let n123 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n122 n78 n7
  let n124 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n120 n10 n123
  let n125 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n118 n116 n124
  let n126 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n115 n112 n125
  let n127 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n126 n10
  n127

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.sm100_a9983ac072.Functional.Write3_Site135
