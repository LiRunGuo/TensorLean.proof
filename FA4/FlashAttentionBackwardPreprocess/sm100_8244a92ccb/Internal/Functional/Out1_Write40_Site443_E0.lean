import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 1 write 40 (site 443): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 1
- Kernel steps: 14, Spec steps: 6, Join steps: 0
- Replay plan: 4 obligations, 3 condRules, 3 kernel stages, 4 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.Functional.Out1_Write40_Site443_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidZ ctaidY tid ctaidX p_8 p_168 p_160 p_136 p_20 p_16 nctaidX nctaidY nctaidZ p_104 p_224 ntidX : ℤ)
    (e_input_mLSE : List ℤ → ExtReal ℝ)
    (e_sz_B : ℤ)
    (e_sz_H : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ) : Prop where
  h_e_input_mLSE_ne_top : ∀ xs, e_input_mLSE xs ≠ (⊤ : ExtReal ℝ)
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_168_lo : (0 : ℤ) ≤ p_168
  h_p_168_hi : p_168 < (18446744073709551616 : ℤ)
  h_p_160_lo : (0 : ℤ) ≤ p_160
  h_p_160_hi : p_160 < (18446744073709551616 : ℤ)
  h_p_136_lo : (0 : ℤ) ≤ p_136
  h_p_136_hi : p_136 < (18446744073709551616 : ℤ)
  h_p_20_lo : (0 : ℤ) ≤ p_20
  h_p_20_hi : p_20 < (4294967296 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (4294967296 : ℤ)
  h_p_224_lo : (0 : ℤ) ≤ p_224
  h_p_224_hi : p_224 < (4294967296 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_guard_0 : (¬ ((toSigned .w32 (((((((((p_8 + ((((((toSigned .w32 (((p_8 + (127 : ℤ)) % (4294967296 : ℤ))))) / (2147483648 : ℤ)) % (4294967296 : ℤ))) / (33554432 : ℤ))) + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (128 : ℤ)) - (ctaidX * (128 : ℤ))) % (4294967296 : ℤ)))) ≤ (toSigned .w32 (tid))))
  h_inView_0 : ((0 : ℤ) ≤ ctaidZ)
  h_inView_1 : (ctaidZ < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ctaidY)
  h_inView_3 : (ctaidY < e_sz_H)
  h_inView_4 : ((0 : ℤ) ≤ (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ)))
  h_inView_5 : ((((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [ctaidZ]))
  h_pre_0 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))
  h_pre_1 : ((toSigned .w32 ((p_20) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_2 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_3 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_20) % (4294967296 : ℤ)))))))
  h_pre_4 : ((toSigned .w32 ((p_104) % (4294967296 : ℤ))) = (((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)) * (128 : ℤ)))
  h_pre_5 : ((toSigned .w32 ((p_224) % (4294967296 : ℤ))) = ((((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)) * (128 : ℤ)) * (128 : ℤ)))
  h_pre_6 : (ntidX = (256 : ℤ))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidZ ctaidY tid ctaidX p_8 p_168 p_160 p_136 p_20 p_16 nctaidX nctaidY nctaidZ p_104 p_224 ntidX : ℤ}
  {e_input_mLSE : List ℤ → ExtReal ℝ}
  {e_sz_B : ℤ}
  {e_sz_H : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  (H : CertHyps ctaidZ ctaidY tid ctaidX p_8 p_168 p_160 p_136 p_20 p_16 nctaidX nctaidY nctaidZ p_104 p_224 ntidX e_input_mLSE e_sz_B e_sz_H e_sz_seqlen_q)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- LiftedCell #0: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_0 :
    ((((((p_168 * ((ctaidZ) % (4294967296 : ℤ))) + ((p_160 * ((ctaidY) % (4294967296 : ℤ))) + (((ctaidX * (128 : ℤ)) % (4294967296 : ℤ)) + tid))) * (4 : ℤ)) + p_136)) % (18446744073709551616 : ℤ)) = ((((((p_136 + (ctaidX * (512 : ℤ))) + (tid * (4 : ℤ))) + ((ctaidY * p_160) * (4 : ℤ))) + ((ctaidZ * p_168) * (4 : ℤ)))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_2 :
    (((0 : ℤ) ≤ tid) ∧ (tid < (256 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_4 (hg_0 : ¬ ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (256 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_5 :
    ((((ctaidX * (128 : ℤ)) + ((tid) % (256 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_0 :
    ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]) = (e_input_mLSE [ctaidZ, ctaidY, (tid + (ctaidX * (128 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_1 :
    (((tid) % (256 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_2 H]

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_3 (hg_0 : ¬ ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ))) :
    (((tid) % (256 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_4 H hg_0]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((e_input_mLSE [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + tid)]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + tid)]))) * ((((1 : ℤ)) : ℝ) / (Real.log ((((2 : ℤ)) : ℝ)))))) =
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) =
    (if ((e_input_mLSE [ctaidZ, ctaidY, (tid + (ctaidX * (128 : ℤ)))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (tid + (ctaidX * (128 : ℤ)))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) := by
  recon_apply_rules [rule_step_0 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if ((e_input_mLSE [ctaidZ, ctaidY, (tid + (ctaidX * (128 : ℤ)))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (tid + (ctaidX * (128 : ℤ)))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) =
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((e_input_mLSE [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + tid)]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + tid)]))) * ((((1 : ℤ)) : ℝ) / (Real.log ((((2 : ℤ)) : ℝ)))))) =
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans (stage_k_2 H))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) =
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) := by
  rfl

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    ((if ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else (SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))])))) / (Real.log ((((2 : ℤ)) : ℝ)))) =
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + ((tid) % (256 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + ((tid) % (256 : ℤ))) % (18446744073709551616 : ℤ))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules0` -/
private lemma stage_s_1 :
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + ((tid) % (256 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + ((tid) % (256 : ℤ))) % (18446744073709551616 : ℤ))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) =
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) := by
  recon_apply_rules [rule_step_1 H, rule_step_3 H]

/-- Spec stage 2: `norm.r0.a.normal0` -/
private lemma stage_s_2 :
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) =
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + ((tid) % (256 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + ((tid) % (256 : ℤ))) % (18446744073709551616 : ℤ))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) := by
  recon_stage_normal

/-- Spec stage 3: `align` -/
private lemma stage_s_3 :
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + ((tid) % (256 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + ((tid) % (256 : ℤ))) % (18446744073709551616 : ℤ))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) =
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) := by
  recon_apply_align [obl_align_5 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (if ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((tid) % (256 : ℤ)) + (ctaidX * (128 : ℤ)))]))) / (Real.log ((((2 : ℤ)) : ℝ))))) =
    ((if ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else (SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))])))) / (Real.log ((((2 : ℤ)) : ℝ)))) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans (stage_s_3 H)))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((e_input_mLSE [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + tid)]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else ((SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + tid)]))) * ((((1 : ℤ)) : ℝ) / (Real.log ((((2 : ℤ)) : ℝ)))))) =
    ((if ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (((0 : ℤ)) : ℝ) else (SymValue.realOf ((e_input_mLSE [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + tid) % (18446744073709551616 : ℤ))])))) / (Real.log ((((2 : ℤ)) : ℝ)))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n3 : SymTerm := SymTerm.const (255)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n2 n3
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n6 : SymTerm := SymTerm.const (128)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n5 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n7
  let n9 : SymTerm := SymTerm.const (0)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n11
  let n13 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mLSE" (PtxSem.Symbolic.SpecElemTy.extReal)) n12
  let n14 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.negInf)) n9
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n13 n14
  let n16 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n9
  let n17 : SymTerm := SymTerm.const (2)
  let n18 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n13 n19
  let n21 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n15 n16 n20
  n21

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n3 : SymTerm := SymTerm.const (255)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n2 n3
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n6 : SymTerm := SymTerm.const (128)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n5 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n7
  let n9 : SymTerm := SymTerm.const (0)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n11
  let n13 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mLSE" (PtxSem.Symbolic.SpecElemTy.extReal)) n12
  let n14 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.negInf)) n9
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n13 n14
  let n16 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n9
  let n17 : SymTerm := SymTerm.const (2)
  let n18 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n13 n19
  let n21 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n15 n16 n20
  n21

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.Functional.Out1_Write40_Site443_E0
