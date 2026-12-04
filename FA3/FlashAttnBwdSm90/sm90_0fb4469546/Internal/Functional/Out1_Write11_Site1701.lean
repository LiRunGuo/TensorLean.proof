import Reconstruct.CertTactic
set_option autoImplicit true

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 1 write 11 (site 1701): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 9, lifted cells: 0
- Kernel steps: 81, Spec steps: 26, Join steps: 16
- Replay plan: 11 obligations, 3 condRules, 5 kernel stages, 3 spec stages -/

namespace FA_3.FlashAttnBwdSm90.«0fb4469546».Functional.Out1_Write11_Site1701
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_0 ctaidZ ctaidX boxElem ctaidY p_16 tmapDim_1216_0 tmapDim_1216_1 tmapDim_1216_2 tmapDim_1216_3 given_state_dk_accum given_state_dv_accum given_state_dk given_state_dv p_968 p_972 p_1000 p_12 p_24 p_992 p_104 p_4 p_36 p_8 p_1096 p_1100 p_1104 p_1108 nctaidX nctaidY nctaidZ : ℤ)
    (e_input_softcap_val : ℝ)
    (e_sz_G : ℤ)
    (e_sz_Dv : ℤ)
    (e_input_v : List ℤ → ℝ)
    (e_input_dout : List ℤ → ℝ)
    (e_sz_D : ℤ)
    (e_input_k : List ℤ → ℝ)
    (e_input_q : List ℤ → ℝ)
    (e_input_softmax_scale_log2 : ℝ)
    (e_input_softmax_scale : ℝ)
    (e_input_softmax_lse_log2 : List ℤ → ℝ)
    (e_input_dsoftmax_sum : List ℤ → ℝ)
    (e_input_window_size_left : ℤ)
    (e_input_window_size_right : ℤ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_k : List ℤ → ℤ)
    (e_sz_Hk : ℤ)
    (e_sz_NM : ℤ)
    (e_sz_NN : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ) : Prop where
  h_e_sz_G_nonneg : (0 : ℤ) ≤ e_sz_G
  h_e_sz_Dv_nonneg : (0 : ℤ) ≤ e_sz_Dv
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_k xs
  h_e_sz_Hk_nonneg : (0 : ℤ) ≤ e_sz_Hk
  h_e_sz_NM_nonneg : (0 : ℤ) ≤ e_sz_NM
  h_e_sz_NN_nonneg : (0 : ℤ) ≤ e_sz_NN
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  h_boxElem_lo : (0 : ℤ) ≤ boxElem
  h_boxElem_hi : boxElem < 8192
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (4294967296 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_tmapDim_1216_0_lo : (0 : ℤ) ≤ tmapDim_1216_0
  h_tmapDim_1216_0_hi : tmapDim_1216_0 < (18446744073709551616 : ℤ)
  h_tmapDim_1216_1_lo : (0 : ℤ) ≤ tmapDim_1216_1
  h_tmapDim_1216_1_hi : tmapDim_1216_1 < (18446744073709551616 : ℤ)
  h_tmapDim_1216_2_lo : (0 : ℤ) ≤ tmapDim_1216_2
  h_tmapDim_1216_2_hi : tmapDim_1216_2 < (18446744073709551616 : ℤ)
  h_tmapDim_1216_3_lo : (0 : ℤ) ≤ tmapDim_1216_3
  h_tmapDim_1216_3_hi : tmapDim_1216_3 < (18446744073709551616 : ℤ)
  h_p_968_lo : (0 : ℤ) ≤ p_968
  h_p_968_hi : p_968 < (4294967296 : ℤ)
  h_p_972_lo : (0 : ℤ) ≤ p_972
  h_p_972_hi : p_972 < (4294967296 : ℤ)
  h_p_1000_lo : (0 : ℤ) ≤ p_1000
  h_p_1000_hi : p_1000 < (18446744073709551616 : ℤ)
  h_p_12_lo : (0 : ℤ) ≤ p_12
  h_p_12_hi : p_12 < (4294967296 : ℤ)
  h_p_24_lo : (0 : ℤ) ≤ p_24
  h_p_24_hi : p_24 < (4294967296 : ℤ)
  h_p_992_lo : (0 : ℤ) ≤ p_992
  h_p_992_hi : p_992 < (4294967296 : ℤ)
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (4294967296 : ℤ)
  h_p_4_lo : (0 : ℤ) ≤ p_4
  h_p_4_hi : p_4 < (4294967296 : ℤ)
  h_p_36_lo : (0 : ℤ) ≤ p_36
  h_p_36_hi : p_36 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_1096_lo : (0 : ℤ) ≤ p_1096
  h_p_1096_hi : p_1096 < (4294967296 : ℤ)
  h_p_1100_lo : (0 : ℤ) ≤ p_1100
  h_p_1100_hi : p_1100 < (4294967296 : ℤ)
  h_p_1104_lo : (0 : ℤ) ≤ p_1104
  h_p_1104_hi : p_1104 < (4294967296 : ℤ)
  h_p_1108_lo : (0 : ℤ) ≤ p_1108
  h_p_1108_hi : p_1108 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_guard_0 : (¬ ((toSigned .w32 (ctaidZ)) < (0 : ℤ)))
  h_guard_1 : (((boxElem) % (64 : ℤ)) < tmapDim_1216_0)
  h_guard_2 : ((((((ctaidX) / (16777216 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (0 : ℤ))
  h_guard_3 : ((((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ)) < tmapDim_1216_1)
  h_guard_4 : ((toSigned .w32 (ctaidY)) ≥ (0 : ℤ))
  h_guard_5 : (ctaidY < tmapDim_1216_2)
  h_guard_6 : ((toSigned .w32 (ctaidZ)) ≥ (0 : ℤ))
  h_guard_7 : (ctaidZ < tmapDim_1216_3)
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_Hk)
  h_inView_6 : ((0 : ℤ) ≤ ((boxElem) % (64 : ℤ)))
  h_inView_7 : (((boxElem) % (64 : ℤ)) < e_sz_D)
  h_pre_0 : (¬ (e_input_softmax_scale = (((0 : ℤ)) : ℝ)))
  h_pre_1 : ((¬ (given_state_dk_accum = (1 : ℤ))) ∨ ((1 : ℤ) < e_sz_G))
  h_pre_2 : ((¬ ((1 : ℤ) < e_sz_G)) ∨ (given_state_dk_accum = (1 : ℤ)))
  h_pre_3 : ((¬ (given_state_dv_accum = (1 : ℤ))) ∨ ((1 : ℤ) < e_sz_G))
  h_pre_4 : ((¬ ((1 : ℤ) < e_sz_G)) ∨ (given_state_dv_accum = (1 : ℤ)))
  h_pre_5 : ((¬ (given_state_dk = (1 : ℤ))) ∨ (¬ ((1 : ℤ) < e_sz_G)))
  h_pre_6 : (((1 : ℤ) < e_sz_G) ∨ (given_state_dk = (1 : ℤ)))
  h_pre_7 : ((¬ (given_state_dv = (1 : ℤ))) ∨ (¬ ((1 : ℤ) < e_sz_G)))
  h_pre_8 : (((1 : ℤ) < e_sz_G) ∨ (given_state_dv = (1 : ℤ)))
  h_pre_9 : ((e_sz_D % (8 : ℤ)) = (0 : ℤ))
  h_pre_10 : ((e_sz_Dv % (8 : ℤ)) = (0 : ℤ))
  h_pre_11 : (((e_sz_NM * e_sz_B) * (e_sz_Hk * e_sz_G)) ≤ (2147483648 : ℤ))
  h_pre_12 : (((e_sz_NN * e_sz_B) * e_sz_Hk) ≤ (2147483648 : ℤ))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (e_sz_seqlen_q [j_0])) ∧ ((e_sz_seqlen_q [j_0]) ≤ (1048576 : ℤ))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((0 : ℤ) ≤ (e_sz_seqlen_k [j_0])) ∧ ((e_sz_seqlen_k [j_0]) ≤ (1048576 : ℤ))))
  h_pre_15 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((toSigned .w32 ((p_0) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))
  h_pre_16 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (e_sz_seqlen_k [j_0])))
  h_pre_17 : ((toSigned .w32 ((p_968) % (4294967296 : ℤ))) = e_input_window_size_left)
  h_pre_18 : ((toSigned .w32 ((p_972) % (4294967296 : ℤ))) = e_input_window_size_right)
  h_pre_19 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (((e_sz_NM * e_sz_B) * (e_sz_Hk * e_sz_G))), ((¬ ((p_1000 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_1000 + (j_0 * (4 : ℤ)))))) = (0 : ℤ))))
  h_pre_20 : ((0 : ℤ) < (toSigned .w32 ((p_0) % (4294967296 : ℤ))))
  h_pre_21 : ((0 : ℤ) < (toSigned .w32 ((p_12) % (4294967296 : ℤ))))
  h_pre_22 : ((0 : ℤ) < (toSigned .w32 ((p_16) % (4294967296 : ℤ))))
  h_pre_23 : ((0 : ℤ) < (toSigned .w32 ((p_24) % (4294967296 : ℤ))))
  h_pre_24 : ((toSigned .w32 ((p_968) % (4294967296 : ℤ))) < (0 : ℤ))
  h_pre_25 : ((toSigned .w32 ((p_972) % (4294967296 : ℤ))) < (0 : ℤ))
  h_pre_26 : ((toSigned .w32 ((p_992) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_27 : ((toSigned .w32 ((p_24) % (4294967296 : ℤ))) = e_sz_Hk)
  h_pre_28 : ((toSigned .w32 ((p_104) % (4294967296 : ℤ))) = e_sz_G)
  h_pre_29 : ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_30 : ((toSigned .w32 ((p_36) % (4294967296 : ℤ))) = e_sz_Dv)
  h_pre_31 : (((((toSigned .w32 ((p_0) % (4294967296 : ℤ))) + (80 : ℤ)) - (1 : ℤ)) / (80 : ℤ)) = e_sz_NM)
  h_pre_32 : (((((toSigned .w32 ((p_16) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)) = e_sz_NN)
  h_pre_33 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = ((toSigned .w32 ((p_24) % (4294967296 : ℤ))) * (toSigned .w32 ((p_104) % (4294967296 : ℤ)))))
  h_pre_34 : ((toSigned .w32 ((p_12) % (4294967296 : ℤ))) = (toSigned .w32 ((p_992) % (4294967296 : ℤ))))
  h_pre_35 : (¬ ((toSigned .w32 ((p_24) % (4294967296 : ℤ))) = (0 : ℤ)))
  h_pre_36 : ((toSigned .w32 ((p_104) % (4294967296 : ℤ))) = (Int.tdiv ((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + (toSigned .w32 ((p_24) % (4294967296 : ℤ)))) - (1 : ℤ))) ((toSigned .w32 ((p_24) % (4294967296 : ℤ))))))
  h_pre_37 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (toSigned .w32 ((p_24) % (4294967296 : ℤ))))
  h_pre_38 : ((toSigned .w32 ((p_1096) % (4294967296 : ℤ))) = (toSigned .w32 ((p_16) % (4294967296 : ℤ))))
  h_pre_39 : ((toSigned .w32 ((p_1100) % (4294967296 : ℤ))) = (toSigned .w32 ((p_4) % (4294967296 : ℤ))))
  h_pre_40 : ((toSigned .w32 ((p_1104) % (4294967296 : ℤ))) = (toSigned .w32 ((p_8) % (4294967296 : ℤ))))
  h_pre_41 : ((toSigned .w32 ((p_1108) % (4294967296 : ℤ))) = (toSigned .w32 ((p_992) % (4294967296 : ℤ))))
  h_pre_42 : (tmapDim_1216_0 = (toSigned .w32 ((p_1100) % (4294967296 : ℤ))))
  h_pre_43 : (tmapDim_1216_1 = (toSigned .w32 ((p_1096) % (4294967296 : ℤ))))
  h_pre_44 : (tmapDim_1216_2 = (toSigned .w32 ((p_1104) % (4294967296 : ℤ))))
  h_pre_45 : (tmapDim_1216_3 = (toSigned .w32 ((p_1108) % (4294967296 : ℤ))))
  h_pre_46 : ((toSigned .w32 ((p_4) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_47 : ((toSigned .w32 ((p_36) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_48 : (e_input_softcap_val = (((0 : ℤ)) : ℝ))
  h_pre_49 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_16) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_992) % (4294967296 : ℤ)))))))
  h_pre_50 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (((e_sz_NM * e_sz_B) * (e_sz_Hk * e_sz_G))), (((0 : ℤ) ≤ (p_1000 + (j_0 * (4 : ℤ)))) ∧ (((p_1000 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_51 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (((e_sz_NM * e_sz_B) * (e_sz_Hk * e_sz_G))), (((0 : ℤ) ≤ (p_1000 + (j_0 * (4 : ℤ)))) ∧ (((p_1000 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {p_0 ctaidZ ctaidX boxElem ctaidY p_16 tmapDim_1216_0 tmapDim_1216_1 tmapDim_1216_2 tmapDim_1216_3 given_state_dk_accum given_state_dv_accum given_state_dk given_state_dv p_968 p_972 p_1000 p_12 p_24 p_992 p_104 p_4 p_36 p_8 p_1096 p_1100 p_1104 p_1108 nctaidX nctaidY nctaidZ : ℤ}
  {e_input_softcap_val : ℝ}
  {e_sz_G : ℤ}
  {e_sz_Dv : ℤ}
  {e_input_v : List ℤ → ℝ}
  {e_input_dout : List ℤ → ℝ}
  {e_sz_D : ℤ}
  {e_input_k : List ℤ → ℝ}
  {e_input_q : List ℤ → ℝ}
  {e_input_softmax_scale_log2 : ℝ}
  {e_input_softmax_scale : ℝ}
  {e_input_softmax_lse_log2 : List ℤ → ℝ}
  {e_input_dsoftmax_sum : List ℤ → ℝ}
  {e_input_window_size_left : ℤ}
  {e_input_window_size_right : ℤ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_k : List ℤ → ℤ}
  {e_sz_Hk : ℤ}
  {e_sz_NM : ℤ}
  {e_sz_NN : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  (H : CertHyps p_0 ctaidZ ctaidX boxElem ctaidY p_16 tmapDim_1216_0 tmapDim_1216_1 tmapDim_1216_2 tmapDim_1216_3 given_state_dk_accum given_state_dv_accum given_state_dk given_state_dv p_968 p_972 p_1000 p_12 p_24 p_992 p_104 p_4 p_36 p_8 p_1096 p_1100 p_1104 p_1108 nctaidX nctaidY nctaidZ e_input_softcap_val e_sz_G e_sz_Dv e_input_v e_input_dout e_sz_D e_input_k e_input_q e_input_softmax_scale_log2 e_input_softmax_scale e_input_softmax_lse_log2 e_input_dsoftmax_sum e_input_window_size_left e_input_window_size_right e_sz_B e_sz_seqlen_k e_sz_Hk e_sz_NM e_sz_NN e_sz_seqlen_q mem_32 memReal_32)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) :
    (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_0) := by
  recon_cert_int

/-- Decision (spec): branch condition is true -/
private lemma obl_decide_23 :
    (e_input_window_size_left < (0 : ℤ)) := by
  recon_cert_int

/-- Decision (spec): branch condition is true -/
private lemma obl_decide_24 (hp_0 : ((e_input_window_size_left < (0 : ℤ)) ∨ ((((b_0 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) - e_input_window_size_left) ≤ ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))))) :
    (e_input_window_size_right < (0 : ℤ)) := by
  recon_cert_int

/-- Decision (spec): branch condition is true -/
private lemma obl_decide_25 (hp_0 : ((0 : ℤ) ≤ b_0)) (hp_1 : (b_0 < ((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) :
    (((e_input_window_size_left < (0 : ℤ)) ∨ ((((b_0 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) - e_input_window_size_left) ≤ ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) ≤ (((b_0 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) + e_input_window_size_right)))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_26 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_27 :
    (((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- equalBy intEq () -/
private lemma obl_join_28 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) (j_2 : ℤ) (h_j_2_lo : (0 : ℤ) ≤ j_2) (h_j_2_hi : j_2 < e_sz_Dv) :
    (((j_0 + (ctaidY * e_sz_G)) / e_sz_G) = (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G)) := by
  recon_cert_int

/-- equalBy intEq () -/
private lemma obl_join_29 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) (j_2 : ℤ) (h_j_2_lo : (0 : ℤ) ≤ j_2) (h_j_2_hi : j_2 < e_sz_Dv) :
    (((ctaidY * e_sz_G) + j_0) = ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0)) := by
  recon_cert_int

/-- equalBy intEq () -/
private lemma obl_join_30 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) (j_2 : ℤ) (h_j_2_lo : (0 : ℤ) ≤ j_2) (h_j_2_hi : j_2 < e_sz_D) :
    (((j_0 + (ctaidY * e_sz_G)) / e_sz_G) = (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G)) := by
  recon_cert_int

/-- equalBy intEq () -/
private lemma obl_join_31 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) (j_2 : ℤ) (h_j_2_lo : (0 : ℤ) ≤ j_2) (h_j_2_hi : j_2 < e_sz_D) :
    (((ctaidY * e_sz_G) + j_0) = ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0)) := by
  recon_cert_int

/-- equalBy intEq () -/
private lemma obl_join_32 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) :
    (((ctaidY * e_sz_G) + j_0) = ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0)) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) :
    (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_0) := by
  recon_rule_step [obl_rule_18 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) (j_2 : ℤ) (h_j_2_lo : (0 : ℤ) ≤ j_2) (h_j_2_hi : j_2 < e_sz_Dv) :
    ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) = (e_input_v [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < e_sz_G) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < p_0) (j_2 : ℤ) (h_j_2_lo : (0 : ℤ) ≤ j_2) (h_j_2_hi : j_2 < e_sz_D) :
    ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) = (e_input_k [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))) - ((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * ((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_dout [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]))) - (e_input_dsoftmax_sum [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))])))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_softmax_scale_log2) * (Real.tanh ((((0 : ℤ)) : ℝ)))) - ((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * ((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_dout [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]))) - (e_input_dsoftmax_sum [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]))) * (e_input_softmax_scale * ((((1 : ℤ)) : ℝ) - (((Real.tanh ((((0 : ℤ)) : ℝ)))) ^ 2)))) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))]))))) =
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - ((((e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - ((((e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))))))) =
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - ((((e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (128 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - ((((e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))))))) =
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - ((((e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `decideInCase.normal` -/
private lemma stage_k_3 :
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - ((((e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))))))) =
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - ((((e_input_dsoftmax_sum [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))))))) := by
  recon_stage_normal

/-- Kernel stage 4: `norm.r0.init` -/
private lemma stage_k_4 :
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - ((((e_input_dsoftmax_sum [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))))))) =
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - ((((e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))) - ((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * ((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_dout [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]))) - (e_input_dsoftmax_sum [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))])))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_softmax_scale_log2) * (Real.tanh ((((0 : ℤ)) : ℝ)))) - ((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * ((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_dout [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]))) - (e_input_dsoftmax_sum [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]))) * (e_input_softmax_scale * ((((1 : ℤ)) : ℝ) - (((Real.tanh ((((0 : ℤ)) : ℝ)))) ^ 2)))) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))]))))) =
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - ((((e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (p_0), (((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - ((((e_input_dsoftmax_sum [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((ctaidY * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((ctaidY * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((j_1 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) - e_input_window_size_left) ≤ ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) ≤ (((j_1 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) + e_input_window_size_right))))) then (((0 : ℤ)) : ℝ) else (Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2])))) - ((e_input_softmax_lse_log2 [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))) * ((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_dout [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_v [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]))) - (e_input_dsoftmax_sum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]))) * e_input_softmax_scale) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (if (((e_input_window_size_left < (0 : ℤ)) ∨ ((((j_1 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) - e_input_window_size_left) ≤ ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) ≤ (((j_1 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) + e_input_window_size_right)))) then ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_dout [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))) else (((0 : ℤ)) : ℝ)))) := by
  recon_stage_normal

/-- Spec stage 1: `spec.decide` -/
private lemma stage_s_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (if (((e_input_window_size_left < (0 : ℤ)) ∨ ((((j_1 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) - e_input_window_size_left) ≤ ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) ≤ (((j_1 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) + e_input_window_size_right)))) then ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_dout [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))) else (((0 : ℤ)) : ℝ)))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_dout [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) := by
  recon_apply_decides [obl_decide_23 H, obl_decide_24 H, obl_decide_25 H]

/-- Spec stage 2: `align` -/
private lemma stage_s_2 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_dout [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) := by
  recon_apply_align [obl_align_26 H, obl_align_27 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_dout [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * (Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ))))))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) - (((((Real.exp ((((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]))) * e_input_softmax_scale_log2) * (Real.log ((((2 : ℤ)) : ℝ)))))) * (e_input_dsoftmax_sum [ctaidZ, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1])) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])) / (Real.exp (((e_input_softmax_lse_log2 [ctaidZ, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((j_1 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) - e_input_window_size_left) ≤ ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) ≤ (((j_1 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) + e_input_window_size_right))))) then (((0 : ℤ)) : ℝ) else (Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2])))) - ((e_input_softmax_lse_log2 [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))) * ((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_dout [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_v [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]))) - (e_input_dsoftmax_sum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]))) * e_input_softmax_scale) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])))) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans (stage_s_2 H))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if (e_input_softcap_val = (((0 : ℤ)) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_k [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2])))) - ((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * ((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_dout [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]))) - (e_input_dsoftmax_sum [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]))) * e_input_softmax_scale) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))])))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_softmax_scale_log2) * (Real.tanh ((((0 : ℤ)) : ℝ)))) - ((e_input_softmax_lse_log2 [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]) * (Real.log ((((2 : ℤ)) : ℝ))))))) * ((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_dout [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), j_2]) * (e_input_v [ctaidZ, ((ctaidX * (128 : ℤ)) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))), ((j_0 + (ctaidY * e_sz_G)) / e_sz_G), j_2]))) - (e_input_dsoftmax_sum [ctaidZ, (j_0 + (ctaidY * e_sz_G)), j_1]))) * (e_input_softmax_scale * ((((1 : ℤ)) : ℝ) - (((Real.tanh ((((0 : ℤ)) : ℝ)))) ^ 2)))) * (e_input_q [ctaidZ, j_1, (j_0 + (ctaidY * e_sz_G)), ((boxElem) % (64 : ℤ))]))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_G), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_0) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((j_1 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) - e_input_window_size_left) ≤ ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) ≤ (((j_1 + (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) - (toSigned .w32 ((p_0) % (4294967296 : ℤ)))) + e_input_window_size_right))))) then (((0 : ℤ)) : ℝ) else (Real.exp (((((Real.log ((((2 : ℤ)) : ℝ))) * e_input_softmax_scale_log2) * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_k [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2])))) - ((e_input_softmax_lse_log2 [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]) * (Real.log ((((2 : ℤ)) : ℝ)))))))) * ((∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_dout [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_2]) * (e_input_v [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0) / e_sz_G), j_2]))) - (e_input_dsoftmax_sum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), j_1]))) * e_input_softmax_scale) * (e_input_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1, ((((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * e_sz_G) + j_0), ((boxElem) % (64 : ℤ))])))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softcap_val" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n1 n2
  let n4 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w32))
  let n6 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.Dv" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n8 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n9 : SymTerm := SymTerm.const (128)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n8 n9
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n12 : SymTerm := SymTerm.const (6)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n10 n13
  let n15 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 2)
  let n16 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n16 n4
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n18 n4
  let n20 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n0
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n19 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.v" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n15
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n27 n21
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n26 n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n29
  let n31 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dout" (PtxSem.Symbolic.SpecElemTy.real)) n30
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n31
  let n33 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n32
  let n34 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n35 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.k" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n36 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n30
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n35 n36
  let n38 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n34 n37
  let n39 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale_log2" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n38 n39
  let n41 : SymTerm := SymTerm.const (2)
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n41
  let n43 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n42
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n40 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n44
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n33 n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n46 n47
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n26
  let n50 : SymTerm := SymTerm.const (63)
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n11 n50
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n51 n0
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n49 n52
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n53
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n54
  let n56 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n55
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n48 n56
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n49 n21
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n58
  let n60 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_lse_log2" (PtxSem.Symbolic.SpecElemTy.real)) n59
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n60 n43
  let n62 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n61
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n57 n62
  let n64 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dsoftmax_sum" (PtxSem.Symbolic.SpecElemTy.real)) n59
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n45 n64
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n65 n47
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n66 n56
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n67 n62
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.sub)) n63 n68
  let n70 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n5 n69
  let n71 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n4 n70
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n33 n47
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n72 n56
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n73 n62
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n64 n47
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n75 n56
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n76 n62
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.sub)) n74 n77
  let n79 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n5 n78
  let n80 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n4 n79
  let n81 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n3 n71 n80
  n81

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w32))
  let n3 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n2
  let n4 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.Dv" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n7 : SymTerm := SymTerm.const (128)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n10 : SymTerm := SymTerm.const (6)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n11
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n14 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n14 n1
  let n16 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 2)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n17 n1
  let n19 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n19 n0
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n18 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n5 n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.v" (PtxSem.Symbolic.SpecElemTy.real)) n23
  let n25 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n20
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n25 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n5 n27
  let n29 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dout" (PtxSem.Symbolic.SpecElemTy.real)) n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n24 n29
  let n31 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n4 n30
  let n32 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n33 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.k" (PtxSem.Symbolic.SpecElemTy.real)) n23
  let n34 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n28
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n33 n34
  let n36 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n32 n35
  let n37 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale_log2" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n36 n37
  let n39 : SymTerm := SymTerm.const (2)
  let n40 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n39
  let n41 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n38 n41
  let n43 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n42
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n31 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n44 n45
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n25
  let n48 : SymTerm := SymTerm.const (63)
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n48
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n49 n0
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n47 n50
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n19 n51
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n5 n52
  let n54 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n53
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n46 n54
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n47 n20
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n5 n56
  let n58 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_lse_log2" (PtxSem.Symbolic.SpecElemTy.real)) n57
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n58 n41
  let n60 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n59
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n55 n60
  let n62 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dsoftmax_sum" (PtxSem.Symbolic.SpecElemTy.real)) n57
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n43 n62
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n63 n45
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n64 n54
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n65 n60
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.sub)) n61 n66
  let n68 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n3 n67
  let n69 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n68
  n69

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end FA_3.FlashAttnBwdSm90.«0fb4469546».Functional.Out1_Write11_Site1701
