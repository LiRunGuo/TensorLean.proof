import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 0 (site 83): by rewriting, its loops' values closed` (element 0)
- Outcome: `realQuery`, CTA bits: 8, lifted cells: 3
- Kernel steps: 46, Spec steps: 1, Join steps: 0
- Replay plan: 5 obligations, 9 condRules, 7 kernel stages, 1 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.Functional.Write0_Site83
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_8 ctaidX tid p_16 p_0 p_48 p_24 p_40 p_56 p_32 nctaidX nctaidY nctaidZ ntidX p_64 : ℤ)
    (e_input_dpsum : List ℤ → ℝ)
    (e_input_lse : List ℤ → ℝ)
    (e_input_sink : List ℤ → ℝ)
    (e_sz_R : ℤ)
    (e_sz_H : ℤ) : Prop where
  h_e_sz_R_nonneg : (0 : ℤ) ≤ e_sz_R
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : tid % (256 : ℤ) = (0 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (18446744073709551616 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (18446744073709551616 : ℤ)
  h_p_24_lo : (0 : ℤ) ≤ p_24
  h_p_24_hi : p_24 < (18446744073709551616 : ℤ)
  h_p_40_lo : (0 : ℤ) ≤ p_40
  h_p_40_hi : p_40 < (18446744073709551616 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
  h_p_32_lo : (0 : ℤ) ≤ p_32
  h_p_32_hi : p_32 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_p_64_lo : (0 : ℤ) ≤ p_64
  h_p_64_hi : p_64 < (18446744073709551616 : ℤ)
  h_guard_0 : (¬ (tid ≠ (0 : ℤ)))
  h_guard_1 : (¬ ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) ≠ (0 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ ctaidX)
  h_inView_1 : (ctaidX < e_sz_H)
  h_pre_0 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_1 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = e_sz_R)
  h_pre_2 : ((toSigned .w32 ((p_32) % (4294967296 : ℤ))) = (toSigned .w32 ((p_8) % (4294967296 : ℤ))))
  h_pre_3 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (toSigned .w32 ((p_56) % (4294967296 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_4 : (ntidX = (256 : ℤ))
  h_pre_5 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_H), (((0 : ℤ) ≤ (p_48 + ((j_0 * (1 : ℤ)) * (2 : ℤ)))) ∧ (((p_48 + ((j_0 * (1 : ℤ)) * (2 : ℤ))) + (2 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_6 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_H), (((0 : ℤ) ≤ (p_64 + ((j_0 * (1 : ℤ)) * (2 : ℤ)))) ∧ (((p_64 + ((j_0 * (1 : ℤ)) * (2 : ℤ))) + (2 : ℤ)) ≤ (18446744073709551616 : ℤ))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {p_8 ctaidX tid p_16 p_0 p_48 p_24 p_40 p_56 p_32 nctaidX nctaidY nctaidZ ntidX p_64 : ℤ}
  {e_input_dpsum : List ℤ → ℝ}
  {e_input_lse : List ℤ → ℝ}
  {e_input_sink : List ℤ → ℝ}
  {e_sz_R : ℤ}
  {e_sz_H : ℤ}
  (H : CertHyps p_8 ctaidX tid p_16 p_0 p_48 p_24 p_40 p_56 p_32 nctaidX nctaidY nctaidZ ntidX p_64 e_input_dpsum e_input_lse e_input_sink e_sz_R e_sz_H)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- LiftedCell #0: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + ((-1 : ℤ) - j_0)) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) (hg_0 : ¬ ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0)))) :
    ((((((p_16 * (toSigned .w32 (((j_1 * (256 : ℤ)) + j_0) % (4294967296 : ℤ)))) + ((ctaidX) % (4294967296 : ℤ))) * (4 : ℤ)) + p_0)) % (18446744073709551616 : ℤ)) = ((((p_0 + (((j_0 + (j_1 * (256 : ℤ))) * p_16) * (4 : ℤ))) + (ctaidX * (4 : ℤ)))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #2: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + ((-1 : ℤ) - j_0)) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) (hg_0 : ¬ ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0)))) :
    (((p_24 + (((p_40 * (toSigned .w32 (((j_1 * (256 : ℤ)) + j_0) % (4294967296 : ℤ)))) + ((ctaidX) % (4294967296 : ℤ))) * (4 : ℤ)))) % (18446744073709551616 : ℤ)) = ((((p_24 + (((j_0 + (j_1 * (256 : ℤ))) * p_40) * (4 : ℤ))) + (ctaidX * (4 : ℤ)))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_8) := by
  recon_cert_int

/-- Rule (kernel): "a sum of choices at bounds, each split at its bound" [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_Ico_consecutive: Σ_{j ∈ [lo, hi)} (P j ? f j : h ] -/
private lemma obl_rule_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    (((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0))) ↔ (j_0 ≥ p_8)) := by
  recon_cert_int

/-- Rule (kernel): "an integer max or min whose arguments' order the ranges show, that argument" [max_eq_left, max_eq_right, min_eq_left, min_eq_right] -/
private lemma obl_rule_4 :
    ((0 : ℤ) ≤ p_8) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_8) := by
  recon_rule_step [obl_rule_2 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) :
    ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) = (e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) :
    ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) = (e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) (hg_0 : ¬ ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0)))) :
    ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) = (e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) (hg_0 : ¬ ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0)))) :
    ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) = (e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "a sum of choices at bounds, each split at its bound" [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_Ico_consecutive: Σ_{j ∈ [lo, hi)} (P j ? f j : h ] -/
private lemma rule_step_5 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (if ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0))) then (((0 : ℤ)) : ℝ) else (-(((Real.exp ((e_input_sink [ctaidX]))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]) / (Real.exp ((e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])))))))))) = (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((256 : ℤ)) ((max ((0 : ℤ)) (p_8))))), (-(((Real.exp ((e_input_sink [ctaidX]))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]) / (Real.exp ((e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])))))))))) := by
  have hsub : Finset.Ico (0 : ℤ) (min 256 (max 0 p_8)) ⊆ Finset.Ico 0 256 :=
    Finset.Ico_subset_Ico le_rfl (min_le_left _ _)
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro j_0 hj
    simp only [Finset.mem_Ico] at hj
    have hcond := obl_rule_3 H j_0 hj.1 (lt_of_lt_of_le hj.2 (min_le_left _ _))
    have hlt : j_0 < p_8 := by
      have := lt_of_lt_of_le hj.2 (min_le_right _ _)
      omega
    rw [if_neg (fun h => by have := hcond.mp h; omega)]
  · intro j_0 hj hnot
    simp only [Finset.mem_Ico] at hj hnot
    have hcond := obl_rule_3 H j_0 hj.1 hj.2
    have hge : j_0 ≥ p_8 := by omega
    rw [if_pos (hcond.mpr hge)]
    simp

/-- CondRule (kernel): "an integer max or min whose arguments' order the ranges show, that argument" [max_eq_left, max_eq_right, min_eq_left, min_eq_right] -/
private lemma rule_step_6 :
    ((max ((0 : ℤ)) (p_8)) = p_8) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (min ((256 : ℤ)) (p_8))) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) :
    ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) = (e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (min ((256 : ℤ)) (p_8))) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) :
    ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) = (e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (if ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0))) then (((0 : ℤ)) : ℝ) else (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 (((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), (-(((e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]) * (Real.exp (((e_input_sink [ctaidX]) - (e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (if ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0))) then (((0 : ℤ)) : ℝ) else (-(((Real.exp ((e_input_sink [ctaidX]))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 (((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) / (Real.exp ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)])))))))))) := by
  apply Finset.sum_congr rfl
  intro j_0 _
  split_ifs
  · rfl
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j_1 _
    rw [add_comm j_0 (j_1 * 256), Real.exp_sub]
    ring

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (if ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0))) then (((0 : ℤ)) : ℝ) else (-(((Real.exp ((e_input_sink [ctaidX]))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 (((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) / (Real.exp ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)])))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (if ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0))) then (((0 : ℤ)) : ℝ) else (-(((Real.exp ((e_input_sink [ctaidX]))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]) / (Real.exp ((e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])))))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (if ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0))) then (((0 : ℤ)) : ℝ) else (-(((Real.exp ((e_input_sink [ctaidX]))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]) / (Real.exp ((e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (if ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0))) then (((0 : ℤ)) : ℝ) else (-(((Real.exp ((e_input_sink [ctaidX]))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) / (Real.exp ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)])))))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (if ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0))) then (((0 : ℤ)) : ℝ) else (-(((Real.exp ((e_input_sink [ctaidX]))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) / (Real.exp ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)])))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((256 : ℤ)) ((max ((0 : ℤ)) (p_8))))), (-(((Real.exp ((e_input_sink [ctaidX]))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]) / (Real.exp ((e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]))))))))) := by
  have hcomm : ∀ j_0 j_1 : ℤ, j_1 * (256 : ℤ) + j_0 = j_0 + j_1 * (256 : ℤ) := fun _ _ => add_comm _ _
  simp_rw [hcomm]
  exact rule_step_5 H

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((256 : ℤ)) ((max ((0 : ℤ)) (p_8))))), (-(((Real.exp ((e_input_sink [ctaidX]))) * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]) / (Real.exp ((e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]))))))))) =
    (-(((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((256 : ℤ)) ((max ((0 : ℤ)) (p_8))))), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) / (Real.exp ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)])))))) * (Real.exp ((e_input_sink [ctaidX])))))) := by
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_comm (Real.exp _)]
  congr 1; congr 1
  apply Finset.sum_congr rfl; intro j_0 _
  apply Finset.sum_congr rfl; intro j_1 _
  rw [add_comm j_0 (j_1 * 256)]

/-- Kernel stage 5: `norm.r0.a.rules1` -/
private lemma stage_k_5 :
    (-(((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((256 : ℤ)) ((max ((0 : ℤ)) (p_8))))), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) / (Real.exp ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)])))))) * (Real.exp ((e_input_sink [ctaidX])))))) =
    (-(((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((256 : ℤ)) (p_8))), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]) / (Real.exp ((e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])))))) * (Real.exp ((e_input_sink [ctaidX])))))) := by
  recon_apply_rules [rule_step_6 H, rule_step_7 H, rule_step_8 H]

/-- Kernel stage 6: `norm.r0.a.normal1` -/
private lemma stage_k_6 :
    (-(((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((256 : ℤ)) (p_8))), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]) / (Real.exp ((e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])))))) * (Real.exp ((e_input_sink [ctaidX])))))) =
    (-(((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((256 : ℤ)) (p_8))), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) / (Real.exp ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)])))))) * (Real.exp ((e_input_sink [ctaidX])))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (if ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0))) then (((0 : ℤ)) : ℝ) else (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 (((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), (-(((e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]) * (Real.exp (((e_input_sink [ctaidX]) - (e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])))))))))) =
    (-(((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((256 : ℤ)) (p_8))), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) / (Real.exp ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)])))))) * (Real.exp ((e_input_sink [ctaidX])))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (-(((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((256 : ℤ)) (p_8))), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) / (Real.exp ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)])))))) * (Real.exp ((e_input_sink [ctaidX])))))) =
    (-(((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_R), ((e_input_dpsum [ctaidX, j_0]) / (Real.exp ((e_input_lse [ctaidX, j_0]))))) * (Real.exp ((e_input_sink [ctaidX])))))) := by
  have hp8_eq : p_8 = e_sz_R := by
    have h1 := H.h_pre_1; have hlo := H.h_p_8_lo; have hhi := H.h_p_8_hi; have hR := H.h_e_sz_R_nonneg
    rw [Int.emod_eq_of_lt hlo hhi] at h1
    simp only [toSigned_w32] at h1; split_ifs at h1 <;> omega
  have hp8_lt : p_8 < 2147483648 := by
    have h1 := H.h_pre_1; have hlo := H.h_p_8_lo; have hhi := H.h_p_8_hi; have hR := H.h_e_sz_R_nonneg
    rw [Int.emod_eq_of_lt hlo hhi] at h1
    simp only [toSigned_w32] at h1; split_ifs at h1 <;> omega
  congr 1; congr 1
  rw [← hp8_eq]
  have hbound : ∀ j_0 ∈ Finset.Ico (0 : ℤ) (min 256 p_8),
      (((((max (0 : ℤ) (toSigned .w64 ((Int.tdiv (toSigned .w64 (((p_8 - 1) - j_0) % 18446744073709551616)) 256) % 18446744073709551616))) % 18446744073709551616) + 1) % 18446744073709551616)) =
      ((p_8 - 1 - j_0) / 256 + 1) := by
    intro j_0 hj
    simp only [Finset.mem_Ico] at hj
    have hlt_p8 : j_0 < p_8 := lt_of_lt_of_le hj.2 (min_le_right _ _)
    have hd_lo : 0 ≤ (p_8 - 1) - j_0 := by omega
    have hd_hi : (p_8 - 1) - j_0 < 9223372036854775808 := by omega
    rw [Int.emod_eq_of_lt hd_lo (by omega : (p_8 - 1) - j_0 < 18446744073709551616),
        toSigned_w64_of_bounds hd_lo hd_hi,
        int_tdiv_eq_ediv_of_nonneg hd_lo (by decide : (0 : ℤ) ≤ 256)]
    have hq_lo : 0 ≤ (p_8 - 1 - j_0) / 256 := by omega
    have hq_hi : (p_8 - 1 - j_0) / 256 < 9223372036854775808 := by omega
    rw [Int.emod_eq_of_lt hq_lo (by omega : (p_8 - 1 - j_0) / 256 < 18446744073709551616),
        toSigned_w64_of_bounds hq_lo hq_hi,
        max_eq_right hq_lo,
        Int.emod_eq_of_lt hq_lo (by omega : (p_8 - 1 - j_0) / 256 < 18446744073709551616),
        Int.emod_eq_of_lt (by omega) (by omega : (p_8 - 1 - j_0) / 256 + 1 < 18446744073709551616)]
  have hrewrite :
      (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((256 : ℤ)) (p_8))), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((p_8 - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), ((e_input_dpsum [ctaidX, ((j_1 * (256 : ℤ)) + j_0)]) / (Real.exp ((e_input_lse [ctaidX, ((j_1 * (256 : ℤ)) + j_0)])))))) =
      (∑ j_0 ∈ Finset.Ico (0 : ℤ) (min 256 p_8), ∑ j_1 ∈ Finset.Ico (0 : ℤ) ((p_8 - 1 - j_0) / 256 + 1),
        (e_input_dpsum [ctaidX, j_1 * 256 + j_0] / Real.exp (e_input_lse [ctaidX, j_1 * 256 + j_0]))) := by
    apply Finset.sum_congr rfl
    intro j_0 hj
    rw [hbound j_0 hj]
  rw [hrewrite]
  rw [show (∑ j_0 ∈ Finset.Ico (0 : ℤ) (min 256 p_8),
        ∑ j_1 ∈ Finset.Ico (0 : ℤ) ((p_8 - 1 - j_0) / 256 + 1),
          (e_input_dpsum [ctaidX, j_1 * 256 + j_0] / Real.exp (e_input_lse [ctaidX, j_1 * 256 + j_0]))) =
      ∑ p ∈ (Finset.Ico (0 : ℤ) (min 256 p_8)).sigma (fun j_0 => Finset.Ico (0 : ℤ) ((p_8 - 1 - j_0) / 256 + 1)),
        (e_input_dpsum [ctaidX, p.2 * 256 + p.1] / Real.exp (e_input_lse [ctaidX, p.2 * 256 + p.1])) from
    (Finset.sum_sigma' _ _ _)]
  refine Finset.sum_bij (fun (p : Σ _ : ℤ, ℤ) _ => p.2 * 256 + p.1) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Ico] at hp ⊢
    omega
  · intro p hp q hq heq
    simp only [Finset.mem_sigma, Finset.mem_Ico] at hp hq
    have h1 : p.1 = q.1 := by omega
    have h2 : p.2 = q.2 := by omega
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    refine ⟨⟨k % 256, k / 256⟩, ?_, by dsimp; omega⟩
    simp only [Finset.mem_sigma, Finset.mem_Ico]
    omega
  · intro _ _; rfl

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (-((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_R), ((Real.exp (((e_input_sink [ctaidX]) - (e_input_lse [ctaidX, j_0])))) * (e_input_dpsum [ctaidX, j_0]))))) =
    (-(((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_R), ((e_input_dpsum [ctaidX, j_0]) / (Real.exp ((e_input_lse [ctaidX, j_0]))))) * (Real.exp ((e_input_sink [ctaidX])))))) := by
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j_0 _
  rw [Real.exp_sub]
  ring

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (-(((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_R), ((e_input_dpsum [ctaidX, j_0]) / (Real.exp ((e_input_lse [ctaidX, j_0]))))) * (Real.exp ((e_input_sink [ctaidX])))))) =
    (-((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_R), ((Real.exp (((e_input_sink [ctaidX]) - (e_input_lse [ctaidX, j_0])))) * (e_input_dpsum [ctaidX, j_0]))))) :=
  (stage_s_0 H).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (if ((toSigned .w32 (p_8)) ≤ (toSigned .w32 (j_0))) then (((0 : ℤ)) : ℝ) else (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 (((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ)) - j_0) % (18446744073709551616 : ℤ))))) ((256 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))), (-(((e_input_dpsum [ctaidX, (j_0 + (j_1 * (256 : ℤ)))]) * (Real.exp (((e_input_sink [ctaidX]) - (e_input_lse [ctaidX, (j_0 + (j_1 * (256 : ℤ)))])))))))))) =
    (-((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_R), ((Real.exp (((e_input_sink [ctaidX]) - (e_input_lse [ctaidX, j_0])))) * (e_input_dpsum [ctaidX, j_0]))))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (256)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n1 n2
  let n4 : SymTerm := SymTerm.const (0)
  let n5 : SymTerm := SymTerm.const (1)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n2 n5
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.div)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n8 n1
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.max)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n4 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n10 n5
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n7 n1
  let n14 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n15 n0
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n16
  let n18 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dpsum" (PtxSem.Symbolic.SpecElemTy.real)) n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.lse" (PtxSem.Symbolic.SpecElemTy.real)) n17
  let n20 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n18 n20
  let n22 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n11 n21
  let n23 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n3 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n0
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sink" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n26
  let n28 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.neg)) n27
  n28

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.R" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n3 n0
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n4
  let n6 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dpsum" (PtxSem.Symbolic.SpecElemTy.real)) n5
  let n7 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.lse" (PtxSem.Symbolic.SpecElemTy.real)) n5
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n6 n8
  let n10 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n0
  let n12 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sink" (PtxSem.Symbolic.SpecElemTy.real)) n11
  let n13 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n10 n13
  let n15 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.neg)) n14
  n15

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_458f0253a8.Functional.Write0_Site83
