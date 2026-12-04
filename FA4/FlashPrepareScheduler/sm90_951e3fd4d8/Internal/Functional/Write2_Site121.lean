import Reconstruct.CertTactic

set_option maxHeartbeats 2400000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 1 write 2 (site 121): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 10, lifted cells: 0
- Kernel steps: 14, Spec steps: 14, Join steps: 1
- Replay plan: 6 obligations, 5 condRules, 5 kernel stages, 0 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.«951e3fd4d8».Functional.Write2_Site121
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
    (e_input_zfill_padded_output : ℤ)
    (e_input_n_blocks_per_split : ℤ)
    (e_input_packgqa : ℤ)
    (e_input_qhead_per_khead : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_108 : ℤ → ℤ → ℤ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_input_num_splits_static_nonneg : (0 : ℤ) ≤ e_input_num_splits_static
  h_e_input_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen_k xs
  h_e_sz_tile_n_nonneg : (0 : ℤ) ≤ e_sz_tile_n
  h_e_input_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen_q xs
  h_e_sz_tile_m_nonneg : (0 : ℤ) ≤ e_sz_tile_m
  h_e_input_num_sm_nonneg : (0 : ℤ) ≤ e_input_num_sm
  h_e_input_nheads_computed_nonneg : (0 : ℤ) ≤ e_input_nheads_computed
  h_e_input_n_blocks_per_split_nonneg : (0 : ℤ) ≤ e_input_n_blocks_per_split
  h_e_input_qhead_per_khead_nonneg : (0 : ℤ) ≤ e_input_qhead_per_khead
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
  h_assert_0 : ((0 : ℤ) ≤ (cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))
  h_assert_1 : ((cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) < (4294967296 : ℤ))
  h_assert_2 : (let _s0 : ℤ := (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)));
    let _s1 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + e_input_n_blocks_per_split) - (1 : ℤ)) / e_input_n_blocks_per_split)) (e_input_num_splits_static));
    let _s2 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s3 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + _s2) - (1 : ℤ)) / _s2)) (e_input_num_splits_static));
    ((¬ ((¬ ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) ∧ ((((0 : ℤ) ≤ _s0) ∧ (_s0 < e_sz_B)) ∧ ((tid % (32 : ℤ)) < (31 : ℤ))))) ∨ ((cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) = ((if (given_input_n_blocks_per_split = 1) then (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s1) ((1 : ℤ))) else _s1) else (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s3) ((1 : ℤ))) else _s3))) % (4294967296 : ℤ)))))
  h_assert_3 : (let _s0 : ℤ := (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)));
    let _s1 : ℤ := (cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid));
    let _s2 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + e_input_n_blocks_per_split) - (1 : ℤ)) / e_input_n_blocks_per_split)) (e_input_num_splits_static));
    let _s3 : ℤ := (max ((0 : ℤ)) ((1 : ℤ)));
    let _s4 : ℤ := (min ((((((max (0 : ℤ) (((e_input_seqlen_k [_s0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + _s3) - (1 : ℤ)) / _s3)) (e_input_num_splits_static));
    ((¬ (((0 : ℤ) ≤ _s0) ∧ (_s0 < e_sz_B))) ∨ ((¬ ((tid % (32 : ℤ)) < (31 : ℤ))) ∨ ((if ((2147483648 : ℤ) ≤ _s1) then (_s1 - (4294967296 : ℤ)) else _s1) = (if (given_input_n_blocks_per_split = 1) then (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s2) ((1 : ℤ))) else _s2) else (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (if (e_input_zfill_padded_output = (1 : ℤ)) then (max (_s4) ((1 : ℤ))) else _s4)))))))
  h_assert_4 : ((¬ ((¬ ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) ∧ (((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)))) + ((tid) % (32 : ℤ))) < e_sz_B) ∧ (((tid) % (32 : ℤ)) < (31 : ℤ))))) ∨ ((cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) = ((if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) (((e_input_seqlen_k [((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)) + (ctaidX * (992 : ℤ))) + ((tid) % (32 : ℤ)))]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) (e_input_num_splits_static))) ((1 : ℤ)))) % (4294967296 : ℤ))))
  h_assert_5 : ((¬ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)))) + ((tid) % (32 : ℤ))) < e_sz_B)) ∨ ((¬ (((tid) % (32 : ℤ)) < (31 : ℤ))) ∨ ((((cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) = (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) (((e_input_seqlen_k [((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)) + (ctaidX * (992 : ℤ))) + ((tid) % (32 : ℤ)))]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) (e_input_num_splits_static))) ((1 : ℤ)))))))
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
  h_pre_20 : ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (991 : ℤ)) / (992 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (1024 : ℤ))
  h_pre_23 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_112 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_112 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_24 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_128 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_128 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_144 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_144 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((0 : ℤ) ≤ (p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((0 : ℤ) ≤ (p_32 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))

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
  {e_input_zfill_padded_output : ℤ}
  {e_input_n_blocks_per_split : ℤ}
  {e_input_packgqa : ℤ}
  {e_input_qhead_per_khead : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_108 : ℤ → ℤ → ℤ}
  (H : CertHyps nctaidX p_56 tid ctaidX p_32 p_8 p_48 p_16 p_52 ctaidZ ctaidY given_input_n_blocks_per_split nctaidY nctaidZ ntidX p_112 p_128 p_144 e_sz_B e_input_num_splits_static e_input_seqlen_k e_sz_tile_n e_input_seqlen_q e_sz_tile_m e_input_num_sm e_input_nheads_computed e_input_zfill_padded_output e_input_n_blocks_per_split e_input_packgqa e_input_qhead_per_khead mem_32 memReal_32 cut_108)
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
private lemma obl_rule_5 (hg_0 : ¬ ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (1024 : ℤ))) := by
  recon_cert_int

/-- equalBy intEq () -/
private lemma obl_join_8 :
    ((if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else ((max ((min ((((((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))) + (if ((max ((min ((((((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))) < (0 : ℤ)) then (4294967296 : ℤ) else (0 : ℤ)))) = (if (((992 : ℤ) < (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) ∨ ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))))) := by
  have hCx : ((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidX := by
    have h1 : ctaidX < (4294967296 : ℤ) := by have := H.h_ctaidX_hi; omega
    have h2 : ctaidX < (18446744073709551616 : ℤ) := by have := H.h_ctaidX_hi; omega
    rw [Int.emod_eq_of_lt H.h_ctaidX_lo h1, toSigned_w32_of_bounds H.h_ctaidX_lo H.h_ctaidX_hi, Int.emod_eq_of_lt H.h_ctaidX_lo h2]
  have hMax : ∀ x : ℤ, ¬ (max x (1 : ℤ) < (0 : ℤ)) := fun x => by
    have := le_max_right x (1 : ℤ); omega
  rw [hCx]
  simp only [hMax, ite_false, add_zero]
  have hGrid : nctaidX = ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (991 : ℤ)) / (992 : ℤ) := by
    simpa using H.h_pre_21 0 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hB0 : (0 : ℤ) ≤ toSigned .w32 ((p_48) % (4294967296 : ℤ)) := H.h_pre_20.symm ▸ H.h_e_sz_B_nonneg
  have hP56 : toSigned .w32 ((p_56) % (4294967296 : ℤ)) = p_56 := by
    have hpos : (0 : ℤ) < toSigned .w32 ((p_56) % (4294967296 : ℤ)) := H.h_pre_19.symm ▸ H.h_pre_8
    rw [Int.emod_eq_of_lt H.h_p_56_lo H.h_p_56_hi] at hpos ⊢
    rw [toSigned_w32] at hpos ⊢
    have := H.h_p_56_hi
    split_ifs at hpos ⊢ <;> omega
  have hCond : ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) ↔
      (((992 : ℤ) < (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) ∨ ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = (1 : ℤ))) := by
    rw [hGrid, hP56]; omega
  exact ite_congr (propext hCond) (fun _ => rfl) (fun _ => rfl)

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
private lemma rule_step_4 (hg_0 : ¬ ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ)))) :
    (((tid) % (1024 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_5 H hg_0]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else (cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) =
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else (cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else (cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ))))) =
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else (cut_108 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

/-- Kernel stage 2: `norm.r0.a.rules0` -/
private lemma stage_k_2 :
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else (cut_108 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ))))) =
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else (cut_108 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) := by
  recon_apply_rules [rule_step_4 H]

/-- Kernel stage 3: `norm.r0.a.normal0` -/
private lemma stage_k_3 :
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else (cut_108 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) =
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else (cut_108 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ))))) := by
  recon_stage_normal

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
  have hnx := H.h_pre_21 0 (by decide)
  simp only [ite_true] at hnx
  have hB_lt : e_sz_B < 2147483648 := by
    have h1 := H.h_pre_20; have := H.h_p_48_lo; have := H.h_p_48_hi
    rw [Int.emod_eq_of_lt ‹_› ‹_›] at h1
    simp only [toSigned_w32] at h1; split_ifs at h1 <;> omega
  have hB_nn := H.h_e_sz_B_nonneg
  have hnx_eq : nctaidX = (e_sz_B + 991) / 992 := by rw [hnx, H.h_pre_20]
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

/-- Kernel stage 4: `substituteDefinitions` -/
private lemma stage_k_4 :
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else (cut_108 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ))))) =
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else ((max ((min ((((((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))) + (if ((max ((min ((((((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))) < (0 : ℤ)) then (4294967296 : ℤ) else (0 : ℤ)))) := by
  by_cases hc : (nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))
  · simp only [if_pos hc]
  · simp only [if_neg hc]
    obtain ⟨hidx_lo, hidx_hi, ht31, _, hcond_iff⟩ := idx_in_range H
    set w := ((tid / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (32 : ℤ)
    set idx := (ctaidX * (992 : ℤ) + (31 : ℤ) * w) + tid % (32 : ℤ)
    have ha4 := H.h_assert_4
    rw [rule_step_3 H] at ha4
    have hcut := ha4.resolve_left (fun h => h ⟨hc, hidx_hi, ht31⟩)
    have hidx_eq : (w * 31 + ctaidX * 992) + tid % 32 = idx := by ring
    rw [hidx_eq, if_neg (fun h => hc (hcond_iff.mpr h))] at hcut
    have hp13 := (H.h_pre_13 idx (Finset.mem_Ico.mpr ⟨hidx_lo, hidx_hi⟩)).2.2
    simp only [sub_zero] at hp13
    have ha1 : ((((4 : ℤ) + w * 124) + ctaidX * 3968) + (tid % 32) * 4) + p_32 = p_32 + (idx + 1) * 1 * 4 := by
      simp only [idx]; ring
    have ha2 : (((w * 124) + ctaidX * 3968) + (tid % 32) * 4) + p_32 = p_32 + idx * 1 * 4 := by
      simp only [idx]; ring
    rw [ha1, ha2, hp13, H.h_pre_19, hcut]
    set val := max (min (((max (0 : ℤ) (e_input_seqlen_k [idx] + 128 - 1) / 128 + max (0 : ℤ) 1) - 1) / max (0 : ℤ) 1) e_input_num_splits_static) 1
    have hns_lt : e_input_num_splits_static < 2147483648 := by
      have h1 := H.h_pre_19; have := H.h_p_56_lo; have := H.h_p_56_hi
      rw [Int.emod_eq_of_lt ‹_› ‹_›] at h1
      simp only [toSigned_w32] at h1; split_ifs at h1 <;> omega
    have hval_lo : 1 ≤ val := le_max_right _ _
    have hval_hi : val < 4294967296 := by
      have : val ≤ max e_input_num_splits_static 1 := max_le_max_right 1 (min_le_right _ _)
      omega
    rw [Int.emod_eq_of_lt (by omega) hval_hi, if_neg (by omega), add_zero]

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else (cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) =
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else ((max ((min ((((((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))) + (if ((max ((min ((((((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))) < (0 : ℤ)) then (4294967296 : ℤ) else (0 : ℤ)))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else ((max ((min ((((((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))) + (if ((max ((min ((((((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ))) < (0 : ℤ)) then (4294967296 : ℤ) else (0 : ℤ)))) =
    (if (((992 : ℤ) < (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) ∨ ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ)))) :=
  obl_join_8 H

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    (if (((992 : ℤ) < (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) ∨ ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) (((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32)))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + (((tid) % (32 : ℤ)) * (4 : ℤ))) + p_32))))) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) ((toSigned .w32 ((p_56) % (4294967296 : ℤ)))))) ((1 : ℤ)))) =
    (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) (((e_input_seqlen_k [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + (((tid) % (32 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)))) % (18446744073709551616 : ℤ))]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) (e_input_num_splits_static))) ((1 : ℤ)))) := by
  obtain ⟨hidx_lo, hidx_hi, _, hidx_rhs, _⟩ := idx_in_range H
  rw [toSigned_w32_emod_w64_of_bounds H.h_ctaidX_lo H.h_ctaidX_hi, hidx_rhs, H.h_pre_20, H.h_pre_19, ← H.h_pre_15]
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
    (if ((nctaidX > (1 : ℤ)) ∨ (p_56 = (1 : ℤ))) then (1 : ℤ) else (cut_108 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) =
    (if (((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) then (1 : ℤ) else (max ((min ((((((max (0 : ℤ) (((e_input_seqlen_k [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + (((tid) % (32 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)))) % (18446744073709551616 : ℤ))]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + (max ((0 : ℤ)) ((1 : ℤ)))) - (1 : ℤ)) / (max ((0 : ℤ)) ((1 : ℤ))))) (e_input_num_splits_static))) ((1 : ℤ)))) :=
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
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n104 n39
  let n106 : SymTerm := SymTerm.const (4294967296)
  let n107 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n105 n106 n39
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n104 n107
  let n109 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n5 n1 n108
  n109

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (992)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 48 (PtxSem.Semantics.Width.w32))
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n1
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n0 n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 56 (PtxSem.Semantics.Width.w32))
  let n5 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n4
  let n6 : SymTerm := SymTerm.const (1)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n5 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n3 n7
  let n9 : SymTerm := SymTerm.const (4)
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n11 : SymTerm := SymTerm.const (5)
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n10 n11
  let n13 : SymTerm := SymTerm.const (31)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n12 n13
  let n15 : SymTerm := SymTerm.const (124)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n9 n16
  let n18 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n18
  let n20 : SymTerm := SymTerm.const (3968)
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n19 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n10 n13
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n23 n9
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n22 n24
  let n26 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 32 (PtxSem.Semantics.Width.w64))
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n25 n26
  let n28 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n27
  let n29 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n16 n21
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n30 n24
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n26
  let n33 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n32
  let n34 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n29 n34
  let n36 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n37 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n35 n37
  let n39 : SymTerm := SymTerm.const (128)
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n38 n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n40 n6
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n41 n39
  let n43 : SymTerm := SymTerm.const (0)
  let n44 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n9 n44
  let n46 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n46 n9
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n45 n47
  let n49 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n48
  let n50 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n49
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n44 n47
  let n52 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n51
  let n53 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n52
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n50 n53
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n54 n39
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n55 n6
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n56 n39
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n9 n47
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n58 n26
  let n60 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n59
  let n61 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n60
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n47 n26
  let n63 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n62
  let n64 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n63
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n61 n64
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n65 n37
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n66 n39
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n67 n6
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n68 n39
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n57 n69
  let n71 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n43 n2 n70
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
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n82 n6
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n46 n83
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n80 n84
  let n86 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n85
  let n87 : SymTerm := SymTerm.const (872)
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n46 n87
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n39 n88
  let n90 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n89
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n86 n90
  let n92 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n43 n78 n91
  let n93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.max)) n77 n92
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n72 n93
  let n95 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n9
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n94 n95
  let n97 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n80
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n96 n97
  let n99 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.roundInt (PtxSem.Semantics.IRnd.rm)) n98
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n99 n6
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n42 n100
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n101 n6
  let n103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n102 n100
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n103 n5
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n104 n6
  let n106 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n8 n6 n105
  n106

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.«951e3fd4d8».Functional.Write2_Site121
