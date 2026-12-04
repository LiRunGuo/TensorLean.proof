import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 2 write 7 (site 1252): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 9, lifted cells: 0
- Kernel steps: 46, Spec steps: 17, Join steps: 0
- Replay plan: 14 obligations, 11 condRules, 9 kernel stages, 10 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_sm.c5dd280e2d.Functional.Write7_Site1252
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_0 ctaidZ ctaidY boxElem ctaidX tid tmapDim_768_0 tmapDim_768_1 tmapDim_768_2 tmapDim_768_3 p_16 given_input_toBatchAttn_window_size_left given_input_toBatchAttn_window_size_right given_input_toBatchAttn_blocksparse_tensors given_input_toBatchAttn_mask_mod given_input_toBatchAttn_score_mod given_input_toBatchAttn_softmax_scale given_state_mdK given_state_mdV p_8 p_24 p_28 p_12 p_4 p_36 nctaidX nctaidY nctaidZ ntidX : ℤ)
    (e_input_mdO : List ℤ → ℝ)
    (e_sz_G : ℤ)
    (e_input_toBatchAttn_softmax_scale_log2 : ℝ)
    (e_input_toBatchAttn_mQ : List ℤ → ℝ)
    (e_input_toBatchAttn_mK : List ℤ → ℝ)
    (e_input_mLSE : List ℤ → ℝ)
    (e_sz_D : ℤ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_k : List ℤ → ℤ)
    (e_sz_Hk : ℤ)
    (e_sz_Dv : ℤ)
    (e_input_toBatchAttn_window_size_left : ℤ)
    (e_input_toBatchAttn_window_size_right : ℤ)
    (e_input_toBatchAttn_blocksparse_tensors_blockQ : ℤ)
    (e_input_toBatchAttn_blocksparse_tensors_blockK : ℤ)
    (e_sz_NQB : ℤ)
    (e_sz_NKB : ℤ)
    (e_input_toBatchAttn_blocksparse_tensors_fullBlock : List ℤ → ℤ)
    (e_input_toBatchAttn_blocksparse_tensors_maskBlock : List ℤ → ℤ)
    (e_input_toBatchAttn_mask_mod : List ℤ → ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ) : Prop where
  h_e_sz_G_nonneg : (0 : ℤ) ≤ e_sz_G
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_k xs
  h_e_sz_Hk_nonneg : (0 : ℤ) ≤ e_sz_Hk
  h_e_sz_Dv_nonneg : (0 : ℤ) ≤ e_sz_Dv
  h_e_input_toBatchAttn_window_size_left_nonneg : (0 : ℤ) ≤ e_input_toBatchAttn_window_size_left
  h_e_input_toBatchAttn_window_size_right_nonneg : (0 : ℤ) ≤ e_input_toBatchAttn_window_size_right
  h_e_input_toBatchAttn_blocksparse_tensors_blockQ_nonneg : (0 : ℤ) ≤ e_input_toBatchAttn_blocksparse_tensors_blockQ
  h_e_input_toBatchAttn_blocksparse_tensors_blockK_nonneg : (0 : ℤ) ≤ e_input_toBatchAttn_blocksparse_tensors_blockK
  h_e_sz_NQB_nonneg : (0 : ℤ) ≤ e_sz_NQB
  h_e_sz_NKB_nonneg : (0 : ℤ) ≤ e_sz_NKB
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (512 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : (tid / (32 : ℤ)) % (16 : ℤ) = (4 : ℤ)
  h_boxElem_lo : (0 : ℤ) ≤ boxElem
  h_boxElem_hi : boxElem < 8192
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (4294967296 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_tmapDim_768_0_lo : (0 : ℤ) ≤ tmapDim_768_0
  h_tmapDim_768_0_hi : tmapDim_768_0 < (18446744073709551616 : ℤ)
  h_tmapDim_768_1_lo : (0 : ℤ) ≤ tmapDim_768_1
  h_tmapDim_768_1_hi : tmapDim_768_1 < (18446744073709551616 : ℤ)
  h_tmapDim_768_2_lo : (0 : ℤ) ≤ tmapDim_768_2
  h_tmapDim_768_2_hi : tmapDim_768_2 < (18446744073709551616 : ℤ)
  h_tmapDim_768_3_lo : (0 : ℤ) ≤ tmapDim_768_3
  h_tmapDim_768_3_hi : tmapDim_768_3 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_24_lo : (0 : ℤ) ≤ p_24
  h_p_24_hi : p_24 < (4294967296 : ℤ)
  h_p_28_lo : (0 : ℤ) ≤ p_28
  h_p_28_hi : p_28 < (4294967296 : ℤ)
  h_p_12_lo : (0 : ℤ) ≤ p_12
  h_p_12_hi : p_12 < (4294967296 : ℤ)
  h_p_4_lo : (0 : ℤ) ≤ p_4
  h_p_4_hi : p_4 < (4294967296 : ℤ)
  h_p_36_lo : (0 : ℤ) ≤ p_36
  h_p_36_hi : p_36 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_guard_0 : ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) ≠ (0 : ℤ))
  h_guard_1 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) > (3 : ℤ))
  h_guard_2 : (((Int.tdiv (tid) ((128 : ℤ))) % (4294967296 : ℤ)) = (1 : ℤ))
  h_guard_3 : (((tid) % (32 : ℤ)) ≠ (0 : ℤ))
  h_guard_4 : (¬ ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) ≠ (4 : ℤ)))
  h_guard_5 : ((((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ)) < tmapDim_768_0)
  h_guard_6 : ((((((ctaidX) / (16777216 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (0 : ℤ))
  h_guard_7 : ((((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ)) < tmapDim_768_1)
  h_guard_8 : ((toSigned .w32 (ctaidY)) ≥ (0 : ℤ))
  h_guard_9 : (ctaidY < tmapDim_768_2)
  h_guard_10 : ((toSigned .w32 (ctaidZ)) ≥ (0 : ℤ))
  h_guard_11 : (ctaidZ < tmapDim_768_3)
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_Hk)
  h_inView_6 : ((0 : ℤ) ≤ (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_Dv)
  h_pre_0 : (¬ (given_input_toBatchAttn_window_size_left = 1))
  h_pre_1 : (¬ (given_input_toBatchAttn_window_size_right = 1))
  h_pre_2 : ((0 : ℤ) = given_input_toBatchAttn_score_mod)
  h_pre_3 : ((0 : ℤ) = given_input_toBatchAttn_mask_mod)
  h_pre_4 : ((0 : ℤ) = given_input_toBatchAttn_blocksparse_tensors)
  h_pre_5 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (given_input_toBatchAttn_softmax_scale = (1 : ℤ)))
  h_pre_6 : ((¬ (given_state_mdK = (1 : ℤ))) ∨ ((1 : ℤ) < e_sz_G))
  h_pre_7 : ((¬ ((1 : ℤ) < e_sz_G)) ∨ (given_state_mdK = (1 : ℤ)))
  h_pre_8 : ((¬ (given_state_mdV = (1 : ℤ))) ∨ ((1 : ℤ) < e_sz_G))
  h_pre_9 : ((¬ ((1 : ℤ) < e_sz_G)) ∨ (given_state_mdV = (1 : ℤ)))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((toSigned .w32 ((p_0) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))
  h_pre_11 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (e_sz_seqlen_k [j_0])))
  h_pre_12 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (toSigned .w32 ((p_24) % (4294967296 : ℤ))))
  h_pre_13 : ((0 : ℤ) < (toSigned .w32 ((p_0) % (4294967296 : ℤ))))
  h_pre_14 : ((0 : ℤ) < (toSigned .w32 ((p_16) % (4294967296 : ℤ))))
  h_pre_15 : ((toSigned .w32 ((p_28) % (4294967296 : ℤ))) = (toSigned .w32 ((p_12) % (4294967296 : ℤ))))
  h_pre_16 : ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) = (128 : ℤ))
  h_pre_17 : ((toSigned .w32 ((p_36) % (4294967296 : ℤ))) = (128 : ℤ))
  h_pre_18 : ((toSigned .w32 ((p_12) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_19 : ((toSigned .w32 ((p_24) % (4294967296 : ℤ))) = e_sz_Hk)
  h_pre_20 : (¬ ((toSigned .w32 ((p_24) % (4294967296 : ℤ))) = (0 : ℤ)))
  h_pre_21 : (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) / (toSigned .w32 ((p_24) % (4294967296 : ℤ)))) = e_sz_G)
  h_pre_22 : ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_23 : ((toSigned .w32 ((p_36) % (4294967296 : ℤ))) = e_sz_Dv)
  h_pre_24 : (e_sz_NQB = (0 : ℤ))
  h_pre_25 : (e_sz_NKB = (0 : ℤ))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_16) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_28) % (4294967296 : ℤ)))))))
  h_pre_27 : (ntidX = (384 : ℤ))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {p_0 ctaidZ ctaidY boxElem ctaidX tid tmapDim_768_0 tmapDim_768_1 tmapDim_768_2 tmapDim_768_3 p_16 given_input_toBatchAttn_window_size_left given_input_toBatchAttn_window_size_right given_input_toBatchAttn_blocksparse_tensors given_input_toBatchAttn_mask_mod given_input_toBatchAttn_score_mod given_input_toBatchAttn_softmax_scale given_state_mdK given_state_mdV p_8 p_24 p_28 p_12 p_4 p_36 nctaidX nctaidY nctaidZ ntidX : ℤ}
  {e_input_mdO : List ℤ → ℝ}
  {e_sz_G : ℤ}
  {e_input_toBatchAttn_softmax_scale_log2 : ℝ}
  {e_input_toBatchAttn_mQ : List ℤ → ℝ}
  {e_input_toBatchAttn_mK : List ℤ → ℝ}
  {e_input_mLSE : List ℤ → ℝ}
  {e_sz_D : ℤ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_k : List ℤ → ℤ}
  {e_sz_Hk : ℤ}
  {e_sz_Dv : ℤ}
  {e_input_toBatchAttn_window_size_left : ℤ}
  {e_input_toBatchAttn_window_size_right : ℤ}
  {e_input_toBatchAttn_blocksparse_tensors_blockQ : ℤ}
  {e_input_toBatchAttn_blocksparse_tensors_blockK : ℤ}
  {e_sz_NQB : ℤ}
  {e_sz_NKB : ℤ}
  {e_input_toBatchAttn_blocksparse_tensors_fullBlock : List ℤ → ℤ}
  {e_input_toBatchAttn_blocksparse_tensors_maskBlock : List ℤ → ℤ}
  {e_input_toBatchAttn_mask_mod : List ℤ → ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  (H : CertHyps p_0 ctaidZ ctaidY boxElem ctaidX tid tmapDim_768_0 tmapDim_768_1 tmapDim_768_2 tmapDim_768_3 p_16 given_input_toBatchAttn_window_size_left given_input_toBatchAttn_window_size_right given_input_toBatchAttn_blocksparse_tensors given_input_toBatchAttn_mask_mod given_input_toBatchAttn_score_mod given_input_toBatchAttn_softmax_scale given_state_mdK given_state_mdV p_8 p_24 p_28 p_12 p_4 p_36 nctaidX nctaidY nctaidZ ntidX e_input_mdO e_sz_G e_input_toBatchAttn_softmax_scale_log2 e_input_toBatchAttn_mQ e_input_toBatchAttn_mK e_input_mLSE e_sz_D e_sz_B e_sz_seqlen_k e_sz_Hk e_sz_Dv e_input_toBatchAttn_window_size_left e_input_toBatchAttn_window_size_right e_input_toBatchAttn_blocksparse_tensors_blockQ e_input_toBatchAttn_blocksparse_tensors_blockK e_sz_NQB e_sz_NKB e_input_toBatchAttn_blocksparse_tensors_fullBlock e_input_toBatchAttn_blocksparse_tensors_maskBlock e_input_toBatchAttn_mask_mod e_sz_seqlen_q)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Decision (kernel): branch condition is false -/
private lemma obl_decide_5 :
    ¬ (e_sz_G ≤ (0 : ℤ)) := by
  have hG : e_sz_G = 1 := by rw [← H.h_pre_21, H.h_pre_12, Int.ediv_self H.h_pre_20]
  omega

/-- Decision (kernel): branch condition is false -/
private lemma obl_decide_6 :
    ¬ ((toSigned .w32 ((p_0) % (4294967296 : ℤ))) ≤ (0 : ℤ)) := by
  recon_cert_int

/-- Decision (kernel): branch condition is false -/
private lemma obl_decide_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (hp_0 : ((0 : ℤ) ≤ j_0)) (hp_1 : (j_0 < e_sz_G)) :
    ¬ ((toSigned .w32 ((p_0) % (4294967296 : ℤ))) ≤ (0 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) :
    (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_0) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) :
    (((((boxElem) % (64 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ)) = (((boxElem) % (64 : ℤ)) + (64 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer of the launch the case fixes, its value" [the value the bounds of the parameters give, Int.le_antisymm (lo ≤ x ≤ hi, lo = hi)] -/
private lemma obl_rule_16 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) :
    (e_sz_D = (128 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "a reduction over one key the facts fix, its body at the key" [Finset.sum_singleton, Finset.sup_singleton, Finset.inf_singleton, Finset.prod_singleton: hi = lo + 1] -/
private lemma obl_rule_17 :
    (e_sz_G = (1 : ℤ)) := by
  rw [← H.h_pre_21, H.h_pre_12, Int.ediv_self H.h_pre_20]

/-- Decision (kernel): branch condition is false -/
private lemma obl_decide_18 :
    ¬ (p_0 ≤ (0 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) :
    ((((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ)) = (((boxElem) % (64 : ℤ)) + (64 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_20 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_21 :
    ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) = (ctaidY * e_sz_G)) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) / e_sz_G) = ((ctaidY * e_sz_G) / e_sz_G)) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_0) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) :
    (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_0) := by
  recon_rule_step [obl_rule_14 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) (j_2 : ℤ) (h_j_2_lo : (0 : ℤ) ≤ j_2) (h_j_2_hi : j_2 < e_sz_D) :
    ((e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) = (e_input_toBatchAttn_mK [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) :
    (((((boxElem) % (64 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ)) = (((boxElem) % (64 : ℤ)) + (64 : ℤ))) := by
  recon_rule_step [obl_rule_15 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an integer of the launch the case fixes, its value" [the value the bounds of the parameters give, Int.le_antisymm (lo ≤ x ≤ hi, lo = hi)] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) :
    (e_sz_D = (128 : ℤ)) := by
  recon_rule_step [obl_rule_16 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) (j_2 : ℤ) (h_j_2_lo : (0 : ℤ) ≤ j_2) (h_j_2_hi : j_2 < (128 : ℤ)) :
    ((e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) = (e_input_toBatchAttn_mK [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])) := by
  recon_rule_step

/-- CondRule (kernel): "a reduction over one key the facts fix, its body at the key" [Finset.sum_singleton, Finset.sup_singleton, Finset.inf_singleton, Finset.prod_singleton: hi = lo + 1] -/
private lemma rule_step_5 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))))) * (e_input_mdO [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), (((boxElem) % (64 : ℤ)) + (64 : ℤ))])) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]))))))) = (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, ((ctaidY * e_sz_G) + (0 : ℤ)), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), (((0 : ℤ) + (ctaidY * e_sz_G)) / e_sz_G), j_1])))))) * (e_input_mdO [ctaidZ, j_0, ((ctaidY * e_sz_G) + (0 : ℤ)), (((boxElem) % (64 : ℤ)) + (64 : ℤ))])) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, ((ctaidY * e_sz_G) + (0 : ℤ)), j_0]))))))) := by
  recon_rule_step [obl_rule_17 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) :
    ((e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]) = (e_input_toBatchAttn_mK [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) :
    ((((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ)) = (((boxElem) % (64 : ℤ)) + (64 : ℤ))) := by
  recon_rule_step [obl_rule_19 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) :
    ((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((boxElem) % (64 : ℤ)) + (64 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "a reduction over one key the facts fix, its body at the key" [Finset.sum_singleton, Finset.sup_singleton, Finset.inf_singleton, Finset.prod_singleton: hi = lo + 1] -/
private lemma rule_step_9 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]))))))) = (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)), j_1]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)), j_0]))))))) := by
  recon_rule_step [obl_rule_17 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < ((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) :
    ((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_toBatchAttn_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))) - ((e_input_mLSE [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * (e_input_mdO [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((((boxElem) % (64 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))))) * (e_input_mdO [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((((boxElem) % (64 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))])) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))))) * (e_input_mdO [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((((boxElem) % (64 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))])) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))))) * (e_input_mdO [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), (((boxElem) % (64 : ℤ)) + (64 : ℤ))])) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))))) * (e_input_mdO [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), (((boxElem) % (64 : ℤ)) + (64 : ℤ))])) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))))) * (e_input_mdO [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), (((boxElem) % (64 : ℤ)) + (64 : ℤ))])) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))))) * (e_input_mdO [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), (((boxElem) % (64 : ℤ)) + (64 : ℤ))])) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, ((ctaidY * e_sz_G) + (0 : ℤ)), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), (((0 : ℤ) + (ctaidY * e_sz_G)) / e_sz_G), j_1])))))) * (e_input_mdO [ctaidZ, j_0, ((ctaidY * e_sz_G) + (0 : ℤ)), (((boxElem) % (64 : ℤ)) + (64 : ℤ))])) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, ((ctaidY * e_sz_G) + (0 : ℤ)), j_0])))))) := by
  rw [show e_sz_D = 128 from by rw [← H.h_pre_22, H.h_pre_16],
      add_comm (ctaidX * (128 : ℤ))]
  exact rule_step_5 H

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, ((ctaidY * e_sz_G) + (0 : ℤ)), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), (((0 : ℤ) + (ctaidY * e_sz_G)) / e_sz_G), j_1])))))) * (e_input_mdO [ctaidZ, j_0, ((ctaidY * e_sz_G) + (0 : ℤ)), (((boxElem) % (64 : ℤ)) + (64 : ℤ))])) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, ((ctaidY * e_sz_G) + (0 : ℤ)), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) := by
  recon_stage_normal

/-- Kernel stage 5: `norm.r0.a.rules1` -/
private lemma stage_k_5 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) := by
  recon_apply_rules [rule_step_6 H]

/-- Kernel stage 6: `norm.r0.a.normal1` -/
private lemma stage_k_6 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) := by
  recon_stage_normal

/-- Kernel stage 7: `decideInCase.normal` -/
private lemma stage_k_7 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) := by
  recon_apply_decides [obl_decide_18 H]

/-- Kernel stage 8: `norm.r0.a.rules_cf` -/
private lemma stage_k_8 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) := by
  recon_apply_rules [rule_step_7 H]

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_toBatchAttn_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))) - ((e_input_mLSE [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * (e_input_mdO [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((((boxElem) % (64 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans ((stage_k_6 H).trans ((stage_k_7 H).trans (stage_k_8 H))))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) := by
  rfl

/-- Spec stage 0: `specPrep` -/
private lemma stage_s_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_toBatchAttn_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2])))) - ((e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * (e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_toBatchAttn_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2])))) - ((e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * (e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))])))) := by
  recon_stage_normal

/-- Spec stage 1: `spec.initNorm` -/
private lemma stage_s_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_toBatchAttn_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2])))) - ((e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * (e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]))))))) := by
  recon_stage_normal

/-- Spec stage 2: `spec.decide` -/
private lemma stage_s_2 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]))))))) := by
  recon_apply_decides [obl_decide_5 H, obl_decide_6 H, obl_decide_11 H]

/-- Spec stage 3: `norm.r0.a.rules_cf` -/
private lemma stage_s_3 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]))))))) := by
  recon_apply_rules [rule_step_8 H]

/-- Spec stage 4: `norm.r0.a.rules0` -/
private lemma stage_s_4 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)), j_1]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)), j_0])))))) := by
  recon_apply_rules [rule_step_9 H]

/-- Spec stage 5: `norm.r0.a.normal0` -/
private lemma stage_s_5 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)), j_1]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + (0 : ℤ)), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_0])))))) := by
  recon_stage_normal

/-- Spec stage 6: `spec.decideNormal` -/
private lemma stage_s_6 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_0])))))) := by
  recon_apply_decides [obl_decide_6 H]

/-- Spec stage 7: `norm.r0.a.rules_cf` -/
private lemma stage_s_7 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_0])))))) := by
  recon_apply_rules [rule_step_10 H]

/-- Spec stage 8: `align` -/
private lemma stage_s_8 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0, (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) := by
  recon_apply_align [obl_align_20 H, obl_align_21 H, obl_align_22 H, obl_align_23 H]

/-- Spec stage 9: `align` -/
private lemma stage_s_9 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) := by
  recon_apply_align [obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((e_input_mdO [ctaidZ, j_0, (ctaidY * e_sz_G), (((boxElem) % (64 : ℤ)) + (64 : ℤ))]) * (Real.exp (((e_input_toBatchAttn_softmax_scale_log2 * (Real.log ((((2 : ℤ)) : ℝ)))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_toBatchAttn_mQ [ctaidZ, j_0, (ctaidY * e_sz_G), j_1]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((ctaidY * e_sz_G) / e_sz_G), j_1]))))))) / (Real.exp (((Real.log ((((2 : ℤ)) : ℝ))) * (e_input_mLSE [ctaidZ, (ctaidY * e_sz_G), j_0])))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_toBatchAttn_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2])))) - ((e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * (e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))])))) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans ((stage_s_5 H).trans ((stage_s_6 H).trans ((stage_s_7 H).trans ((stage_s_8 H).trans (stage_s_9 H)))))))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_toBatchAttn_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_toBatchAttn_mK [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))) - ((e_input_mLSE [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * (e_input_mdO [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((((boxElem) % (64 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_toBatchAttn_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_toBatchAttn_mQ [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_toBatchAttn_mK [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2])))) - ((e_input_mLSE [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * (e_input_mdO [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), (((64 : ℤ) + ((boxElem) % (64 : ℤ))) % (18446744073709551616 : ℤ))])))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w32))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n5 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n4 n5
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n8 : SymTerm := SymTerm.const (63)
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n7 n8
  let n10 : SymTerm := SymTerm.const (64)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n9 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n0
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n3 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n14
  let n16 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mdO" (PtxSem.Symbolic.SpecElemTy.real)) n15
  let n17 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.toBatchAttn.softmax_scale_log2" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n18 : SymTerm := SymTerm.const (2)
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n18
  let n20 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n17 n20
  let n22 : SymTerm := SymTerm.const (128)
  let n23 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n3 n0
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n24
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n23 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n26
  let n28 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.toBatchAttn.mQ" (PtxSem.Symbolic.SpecElemTy.real)) n27
  let n29 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n29 n22
  let n31 : SymTerm := SymTerm.const (6)
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n7 n31
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n30 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n6 n5
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n34 n24
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n33 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n36
  let n38 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.toBatchAttn.mK" (PtxSem.Symbolic.SpecElemTy.real)) n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n28 n38
  let n40 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n22 n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n21 n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n16 n42
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n25
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mLSE" (PtxSem.Symbolic.SpecElemTy.real)) n44
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n20 n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n43 n47
  let n49 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n48
  n49

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w32))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n5 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n4 n5
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n8 : SymTerm := SymTerm.const (63)
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n7 n8
  let n10 : SymTerm := SymTerm.const (64)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n9 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n0
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n3 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n14
  let n16 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mdO" (PtxSem.Symbolic.SpecElemTy.real)) n15
  let n17 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.toBatchAttn.softmax_scale_log2" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n18 : SymTerm := SymTerm.const (2)
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n18
  let n20 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n17 n20
  let n22 : SymTerm := SymTerm.const (128)
  let n23 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n3 n0
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n24
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n23 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n26
  let n28 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.toBatchAttn.mQ" (PtxSem.Symbolic.SpecElemTy.real)) n27
  let n29 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n29 n22
  let n31 : SymTerm := SymTerm.const (6)
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n7 n31
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n30 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n6 n5
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n34 n24
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n33 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n36
  let n38 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.toBatchAttn.mK" (PtxSem.Symbolic.SpecElemTy.real)) n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n28 n38
  let n40 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n22 n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n21 n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n16 n42
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n25
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mLSE" (PtxSem.Symbolic.SpecElemTy.real)) n44
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n20 n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n43 n47
  let n49 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n48
  n49

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_sm.c5dd280e2d.Functional.Write7_Site1252
