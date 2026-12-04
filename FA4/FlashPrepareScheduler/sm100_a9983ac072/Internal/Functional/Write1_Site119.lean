import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 1 (site 119): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 10, lifted cells: 0
- Kernel steps: 14, Spec steps: 4, Join steps: 1
- Replay plan: 6 obligations, 5 condRules, 5 kernel stages, 0 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.sm100_a9983ac072.Functional.Write1_Site119
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidX p_16 ctaidZ ctaidY p_48 p_32 p_8 nctaidX nctaidY nctaidZ ntidX p_112 p_128 p_144 : ℤ)
    (e_input_seqlen_q : List ℤ → ℤ)
    (e_sz_tile_m : ℤ)
    (e_sz_B : ℤ)
    (e_input_packgqa : ℤ)
    (e_input_qhead_per_khead : ℤ)
    (e_input_seqlen_k : List ℤ → ℤ)
    (e_sz_tile_n : ℤ)
    (e_input_num_splits_static : ℤ)
    (e_input_num_sm : ℤ)
    (e_input_nheads_computed : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_49 : ℤ → ℤ → ℤ) : Prop where
  h_e_input_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen_q xs
  h_e_sz_tile_m_nonneg : (0 : ℤ) ≤ e_sz_tile_m
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_input_qhead_per_khead_nonneg : (0 : ℤ) ≤ e_input_qhead_per_khead
  h_e_input_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen_k xs
  h_e_sz_tile_n_nonneg : (0 : ℤ) ≤ e_sz_tile_n
  h_e_input_num_splits_static_nonneg : (0 : ℤ) ≤ e_input_num_splits_static
  h_e_input_num_sm_nonneg : (0 : ℤ) ≤ e_input_num_sm
  h_e_input_nheads_computed_nonneg : (0 : ℤ) ≤ e_input_nheads_computed
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (1024 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (18446744073709551616 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_32_lo : (0 : ℤ) ≤ p_32
  h_p_32_hi : p_32 < (18446744073709551616 : ℤ)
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
  h_assert_0 : ((0 : ℤ) ≤ (cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))
  h_assert_1 : ((cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) < (4294967296 : ℤ))
  h_assert_2 : ((¬ ((((0 : ℤ) ≤ (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))) ∧ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ))) < e_sz_B)) ∧ ((tid % (32 : ℤ)) < (31 : ℤ)))) ∨ ((cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) = (((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))]) * e_input_qhead_per_khead) else (e_input_seqlen_q [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))])) + e_sz_tile_m) - (1 : ℤ))) / e_sz_tile_m) % (4294967296 : ℤ))))
  h_assert_3 : ((¬ (((0 : ℤ) ≤ (((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))) ∧ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ))) < e_sz_B))) ∨ ((¬ ((tid % (32 : ℤ)) < (31 : ℤ))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) then ((cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) - (4294967296 : ℤ)) else (cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) = ((max (0 : ℤ) (((if (e_input_packgqa = (1 : ℤ)) then ((e_input_seqlen_q [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))]) * e_input_qhead_per_khead) else (e_input_seqlen_q [(((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (tid / (32 : ℤ)))) + (tid % (32 : ℤ)))])) + e_sz_tile_m) - (1 : ℤ))) / e_sz_tile_m))))
  h_assert_4 : ((¬ (((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)))) + ((tid) % (32 : ℤ))) < e_sz_B) ∧ (((tid) % (32 : ℤ)) < (31 : ℤ)))) ∨ ((cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) = (((max (0 : ℤ) (((e_input_seqlen_q [((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)) + (ctaidX * (992 : ℤ))) + ((tid) % (32 : ℤ)))]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) % (4294967296 : ℤ))))
  h_assert_5 : ((¬ ((((ctaidX * (992 : ℤ)) + ((31 : ℤ) * (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)))) + ((tid) % (32 : ℤ))) < e_sz_B)) ∨ ((¬ (((tid) % (32 : ℤ)) < (31 : ℤ))) ∨ ((((cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) = ((max (0 : ℤ) (((e_input_seqlen_q [((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)) + (ctaidX * (992 : ℤ))) + ((tid) % (32 : ℤ)))]) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)))))
  h_pre_0 : (¬ (e_input_packgqa = (1 : ℤ)))
  h_pre_1 : ((0 : ℤ) < e_sz_tile_m)
  h_pre_2 : ((0 : ℤ) < e_input_qhead_per_khead)
  h_pre_3 : (((16 : ℤ) * e_input_qhead_per_khead) < (2147483648 : ℤ))
  h_pre_4 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((e_input_seqlen_q [j_0]) + e_sz_tile_m) ≤ (2147483648 : ℤ)) ∧ ((((e_input_seqlen_k [j_0]) + e_sz_tile_n) ≤ (2147483648 : ℤ)) ∧ (((16 : ℤ) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n)) < (2147483648 : ℤ)))))
  h_pre_5 : ((((992 : ℤ) < e_sz_B) ∨ (e_input_num_splits_static = (1 : ℤ))) ∨ (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((max (0 : ℤ) (((e_input_seqlen_q [j_0]) + e_sz_tile_m) - (1 : ℤ))) / e_sz_tile_m) * ((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n))) < (2147483648 : ℤ)) ∧ (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((max (0 : ℤ) (((e_input_seqlen_k [j_0]) + e_sz_tile_n) - (1 : ℤ))) / e_sz_tile_n) + (max ((0 : ℤ)) ((1 : ℤ)))) ≤ (2147483648 : ℤ)))))
  h_pre_6 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ ((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))))))) = (e_input_seqlen_q [j_0])))))
  h_pre_7 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ ((p_32 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_32 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((((toSigned .w32 (mem_32 ((p_32 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_32 + ((j_0 * (1 : ℤ)) * (4 : ℤ))))))) - (0 : ℤ)) + (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) = (e_input_seqlen_k [j_0])))))
  h_pre_8 : ((128 : ℤ) = e_sz_tile_m)
  h_pre_9 : ((1 : ℤ) = e_input_qhead_per_khead)
  h_pre_10 : ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_11 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (991 : ℤ)) / (992 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_12 : (ntidX = (1024 : ℤ))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_112 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_112 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_128 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_128 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_15 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (p_144 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_144 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_16 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((0 : ℤ) ≤ (p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((0 : ℤ) ≤ (p_32 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_32 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_32 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidX p_16 ctaidZ ctaidY p_48 p_32 p_8 nctaidX nctaidY nctaidZ ntidX p_112 p_128 p_144 : ℤ}
  {e_input_seqlen_q : List ℤ → ℤ}
  {e_sz_tile_m : ℤ}
  {e_sz_B : ℤ}
  {e_input_packgqa : ℤ}
  {e_input_qhead_per_khead : ℤ}
  {e_input_seqlen_k : List ℤ → ℤ}
  {e_sz_tile_n : ℤ}
  {e_input_num_splits_static : ℤ}
  {e_input_num_sm : ℤ}
  {e_input_nheads_computed : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_49 : ℤ → ℤ → ℤ}
  (H : CertHyps tid ctaidX p_16 ctaidZ ctaidY p_48 p_32 p_8 nctaidX nctaidY nctaidZ ntidX p_112 p_128 p_144 e_input_seqlen_q e_sz_tile_m e_sz_B e_input_packgqa e_input_qhead_per_khead e_input_seqlen_k e_sz_tile_n e_input_num_splits_static e_input_num_sm e_input_nheads_computed mem_32 memReal_32 cut_49)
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

/-- equalBy intEq () -/
private lemma obl_join_7 :
    (((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) = ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))) := by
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
    (cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) =
    (cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (1024 : ℤ)))) =
    (cut_49 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

/-- Kernel stage 2: `norm.r0.a.rules0` -/
private lemma stage_k_2 :
    (cut_49 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) =
    (cut_49 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) := by
  recon_apply_rules [rule_step_4 H]

/-- Kernel stage 3: `norm.r0.a.normal0` -/
private lemma stage_k_3 :
    (cut_49 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid)) =
    (cut_49 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) := by
  recon_stage_normal

private lemma idx_in_range :
    let idx := (ctaidX * (992 : ℤ) + (31 : ℤ) * (((tid / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (32 : ℤ))) + tid % (32 : ℤ)
    0 ≤ idx ∧ idx < e_sz_B ∧ tid % (32 : ℤ) < 31 ∧
      ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + (((tid) % (32 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)))) % (18446744073709551616 : ℤ)) = idx := by
  have hcx_lo := H.h_ctaidX_lo; have hcx_hi := H.h_ctaidX_hi
  have htid_lo := H.htid_lo; have htid_hi := H.htid_hi
  have hg0 := H.h_guard_0
  rw [int_tmod_eq_emod_of_nonneg htid_lo (by decide)] at hg0
  have hg0' : tid % 32 < 31 := by
    have : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  have hcx_s : toSigned .w32 (ctaidX % 4294967296) = ctaidX :=
    toSigned_w32_emod_of_bounds (by omega) hcx_hi
  have hnx := H.h_pre_11 0 (by decide)
  simp only [ite_true] at hnx
  have hB_lt : e_sz_B < 2147483648 := by
    have h1 := H.h_pre_10; have := H.h_p_48_lo; have := H.h_p_48_hi
    rw [Int.emod_eq_of_lt ‹_› ‹_›] at h1
    simp only [toSigned_w32] at h1; split_ifs at h1 <;> omega
  have hcx_lt : ctaidX < (e_sz_B + 991) / 992 := by
    have := H.h_ctaidX_lt_nctaidX; rw [hnx, H.h_pre_10] at this; exact this
  have hdiv : (tid / 32) % 18446744073709551616 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have hdiv32 : (tid / 32) % 32 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have hiv := H.h_inView_1
  rw [hcx_s, hdiv, hdiv32] at hiv
  have hmod : (ctaidX * 992 + (tid % 32 + tid / 32 * 31)) % 18446744073709551616 =
      ctaidX * 992 + (tid % 32 + tid / 32 * 31) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod] at hiv
  refine ⟨by rw [hdiv, hdiv32]; omega, by rw [hdiv, hdiv32]; omega, hg0', ?_⟩
  rw [hcx_s, hdiv, hdiv32, hmod]; ring

/-- Kernel stage 4: `substituteDefinitions` -/
private lemma stage_k_4 :
    (cut_49 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (1024 : ℤ)))) =
    ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) := by
  obtain ⟨hidx_lo, hidx_hi, ht31, _⟩ := idx_in_range H
  set w := ((tid / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (32 : ℤ)
  set idx := (ctaidX * (992 : ℤ) + (31 : ℤ) * w) + tid % (32 : ℤ)
  have ha4 := H.h_assert_4
  rw [rule_step_3 H] at ha4
  have hcut : cut_49 (((ctaidZ * 140737488355328) + ctaidX) + ctaidY * 2147483648) (tid % 1024) =
      ((max (0 : ℤ) (((e_input_seqlen_q [((w * 31 + ctaidX * 992) + tid % 32)]) + 128) - 1)) / 128) % 4294967296 :=
    ha4.resolve_left (fun h => h ⟨hidx_hi, ht31⟩)
  have hidx_eq : (w * 31 + ctaidX * 992) + tid % 32 = idx := by ring
  rw [hidx_eq] at hcut
  have hq_nn := H.h_e_input_seqlen_q_nonneg [idx]
  have hq_hi := (H.h_pre_4 idx (Finset.mem_Ico.mpr ⟨hidx_lo, hidx_hi⟩)).1
  rw [← H.h_pre_8] at hq_hi
  have hmod_q : ((max (0 : ℤ) (((e_input_seqlen_q [idx]) + 128) - 1)) / 128) % 4294967296 =
      (max (0 : ℤ) (((e_input_seqlen_q [idx]) + 128) - 1)) / 128 := by
    apply Int.emod_eq_of_lt
    · exact Int.ediv_nonneg (le_max_left _ _) (by decide)
    · have : max (0 : ℤ) (((e_input_seqlen_q [idx]) + 128) - 1) < 4294967296 * 128 := by
        clear ha4 hcut H; omega
      exact Int.ediv_lt_of_lt_mul (by decide) (by linarith)
  rw [hmod_q] at hcut
  rw [hcut]
  have hp6 := (H.h_pre_6 idx (Finset.mem_Ico.mpr ⟨hidx_lo, hidx_hi⟩)).2.2
  have ha1 : ((((4 : ℤ) + w * 124) + ctaidX * 3968) + p_16) + (tid % 32) * 4 = p_16 + (idx + 1) * 1 * 4 := by
    simp only [idx]; ring
  have ha2 : (((w * 124) + ctaidX * 3968) + p_16) + (tid % 32) * 4 = p_16 + idx * 1 * 4 := by
    simp only [idx]; ring
  rw [ha1, ha2, hp6]

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) =
    ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (ctaidX * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) =
    ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) := by
  rw [toSigned_w32_emod_w64_of_bounds H.h_ctaidX_lo H.h_ctaidX_hi]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    ((max (0 : ℤ) ((((toSigned .w32 (mem_32 ((((((4 : ℤ) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ))) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (124 : ℤ)) + (((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (3968 : ℤ))) + p_16) + (((tid) % (32 : ℤ)) * (4 : ℤ))))))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ)) =
    ((max (0 : ℤ) (((e_input_seqlen_q [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + (((tid) % (32 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)))) % (18446744073709551616 : ℤ))]) + e_sz_tile_m) - (1 : ℤ))) / e_sz_tile_m) := by
  obtain ⟨hidx_lo, hidx_hi, _, hidx_rhs⟩ := idx_in_range H
  rw [toSigned_w32_emod_w64_of_bounds H.h_ctaidX_lo H.h_ctaidX_hi, hidx_rhs, ← H.h_pre_8]
  set w := ((tid / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (32 : ℤ)
  set idx := (ctaidX * (992 : ℤ) + (31 : ℤ) * w) + tid % (32 : ℤ)
  have hp6 := (H.h_pre_6 idx (Finset.mem_Ico.mpr ⟨hidx_lo, hidx_hi⟩)).2.2
  have ha1 : ((((4 : ℤ) + w * 124) + ctaidX * 3968) + p_16) + (tid % 32) * 4 = p_16 + (idx + 1) * 1 * 4 := by
    simp only [idx]; ring
  have ha2 : (((w * 124) + ctaidX * 3968) + p_16) + (tid % 32) * 4 = p_16 + idx * 1 * 4 := by
    simp only [idx]; ring
  rw [ha1, ha2, hp6]

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (cut_49 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) =
    ((max (0 : ℤ) (((e_input_seqlen_q [((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (992 : ℤ)) + (((tid) % (32 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (31 : ℤ)))) % (18446744073709551616 : ℤ))]) + e_sz_tile_m) - (1 : ℤ))) / e_sz_tile_m) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (4)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (5)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (31)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.const (124)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n5 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n0 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n10 : SymTerm := SymTerm.const (3968)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n9 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n11
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n4
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n15 n0
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n16
  let n18 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n11
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n20 n13
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n21 n16
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n19 n24
  let n26 : SymTerm := SymTerm.const (128)
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n27 n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n29 n26
  n30

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (4)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (5)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (31)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.const (124)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n5 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n0 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n10 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n9
  let n11 : SymTerm := SymTerm.const (3968)
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n10 n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n12
  let n14 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w64))
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n4
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n16 n0
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n18
  let n20 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n12
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n21 n14
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n22 n17
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n24
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n20 n25
  let n27 : SymTerm := SymTerm.const (128)
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n26 n27
  let n29 : SymTerm := SymTerm.const (1)
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n28 n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n30 n27
  n31

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.sm100_a9983ac072.Functional.Write1_Site119
