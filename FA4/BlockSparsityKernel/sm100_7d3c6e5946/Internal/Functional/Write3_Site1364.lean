import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 1 write 3 (site 1364): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 7, lifted cells: 0
- Kernel steps: 10, Spec steps: 18, Join steps: 0
- Replay plan: 4 obligations, 4 condRules, 2 kernel stages, 1 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Functional.Write3_Site1364
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_180 p_176 ctaidX ctaidZ ctaidY tid p_48 p_52 p_56 p_60 nctaidX nctaidY nctaidZ ntidX : ℤ)
    (e_sz_Lk : ℤ)
    (e_sz_tileN : ℤ)
    (e_sz_Lq : ℤ)
    (e_sz_tileM : ℤ)
    (e_sz_B : ℤ)
    (e_sz_H : ℤ)
    (cut_1364 : ℤ → ℤ → ℤ) : Prop where
  h_e_sz_Lk_nonneg : (0 : ℤ) ≤ e_sz_Lk
  h_e_sz_tileN_nonneg : (0 : ℤ) ≤ e_sz_tileN
  h_e_sz_Lq_nonneg : (0 : ℤ) ≤ e_sz_Lq
  h_e_sz_tileM_nonneg : (0 : ℤ) ≤ e_sz_tileM
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (128 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : tid % (128 : ℤ) = (0 : ℤ)
  h_p_180_lo : (0 : ℤ) ≤ p_180
  h_p_180_hi : p_180 < (4294967296 : ℤ)
  h_p_176_lo : (0 : ℤ) ≤ p_176
  h_p_176_hi : p_176 < (4294967296 : ℤ)
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_guard_0 : (¬ (tid ≠ (0 : ℤ)))
  h_guard_1 : (¬ ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) ≠ (0 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ ctaidZ)
  h_inView_1 : (ctaidZ < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ctaidY)
  h_inView_3 : (ctaidY < e_sz_H)
  h_inView_4 : ((0 : ℤ) ≤ ctaidX)
  h_inView_5 : (ctaidX < ((max (0 : ℤ) ((e_sz_Lq + e_sz_tileM) - (1 : ℤ))) / e_sz_tileM))
  h_assert_0 : ((0 : ℤ) ≤ (cut_1364 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))))
  h_assert_1 : ((cut_1364 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) < (4294967296 : ℤ))
  /-- Assert cut `:331` (`full_block_cnt = kindCount blocks.2`) from `Asserts/CuTe/.../compute_block_sparsity.lean` -/
  h_assert_2 : ((toSigned .w32 (cut_1364 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) = (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((max (0 : ℤ) ((e_sz_Lk + e_sz_tileN) - (1 : ℤ))) / e_sz_tileN)), (if ((∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lq), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lk), (((j_1 / e_sz_tileM) = ctaidX) ∧ (((j_2 / e_sz_tileN) = j_0) ∧ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ))))))) ∧ (¬ (∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lq), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lk), (((j_1 / e_sz_tileM) = ctaidX) ∧ (((j_2 / e_sz_tileN) = j_0) ∧ (¬ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ)))))))))) then (1 : ℤ) else 0)))
  h_pre_0 : ((0 : ℤ) < e_sz_tileM)
  h_pre_1 : ((0 : ℤ) < e_sz_tileN)
  h_pre_2 : ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_3 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_4 : ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) = e_sz_Lq)
  h_pre_5 : ((toSigned .w32 ((p_180) % (4294967296 : ℤ))) = e_sz_Lk)
  h_pre_6 : ((128 : ℤ) = e_sz_tileM)
  h_pre_7 : ((128 : ℤ) = e_sz_tileN)
  h_pre_8 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_176) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)))
  h_pre_9 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)))
  h_pre_10 : (nctaidX = (toSigned .w32 ((p_56) % (4294967296 : ℤ))))
  h_pre_11 : (nctaidY = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_12 : (nctaidZ = (toSigned .w32 ((p_48) % (4294967296 : ℤ))))
  h_pre_13 : (ntidX = (128 : ℤ))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (toSigned .w32 ((p_56) % (4294967296 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_52) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {p_180 p_176 ctaidX ctaidZ ctaidY tid p_48 p_52 p_56 p_60 nctaidX nctaidY nctaidZ ntidX : ℤ}
  {e_sz_Lk : ℤ}
  {e_sz_tileN : ℤ}
  {e_sz_Lq : ℤ}
  {e_sz_tileM : ℤ}
  {e_sz_B : ℤ}
  {e_sz_H : ℤ}
  {cut_1364 : ℤ → ℤ → ℤ}
  (H : CertHyps p_180 p_176 ctaidX ctaidZ ctaidY tid p_48 p_52 p_56 p_60 nctaidX nctaidY nctaidZ ntidX e_sz_Lk e_sz_tileN e_sz_Lq e_sz_tileM e_sz_B e_sz_H cut_1364)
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

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.a.rules_cf` -/
private lemma stage_k_0 :
    (((-4294967296 : ℤ) + (cut_1364 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) + (if ((2147483648 : ℤ) ≤ (cut_1364 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ))) =
    (((-4294967296 : ℤ) + (cut_1364 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((0 : ℤ)))) + (if ((2147483648 : ℤ) ≤ (cut_1364 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

/-- Spec stage 0: `spec.pre` -/
private lemma stage_s_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((max (0 : ℤ) ((e_sz_Lk + e_sz_tileN) - (1 : ℤ))) / e_sz_tileN)), (if ((∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lq), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lk), (((j_1 / e_sz_tileM) = ctaidX) ∧ (((j_2 / e_sz_tileN) = j_0) ∧ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ))))))) ∧ (¬ (∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lq), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lk), (((j_1 / e_sz_tileM) = ctaidX) ∧ (((j_2 / e_sz_tileN) = j_0) ∧ (¬ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ)))))))))) then (1 : ℤ) else 0)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((max (0 : ℤ) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))), (if ((∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ))))))) ∧ (¬ (∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ (¬ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ)))))))))) then (1 : ℤ) else 0)) := by
  have hLq_mod : (toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ) =
      toSigned .w32 ((p_176) % (4294967296 : ℤ)) := by
    have h0 : 0 ≤ toSigned .w32 ((p_176) % (4294967296 : ℤ)) := by rw [H.h_pre_4]; exact H.h_e_sz_Lq_nonneg
    have hlt : toSigned .w32 ((p_176) % (4294967296 : ℤ)) < 2 ^ 31 := by
      have hp_lt : p_176 % (4294967296 : ℤ) < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
      unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    exact Int.emod_eq_of_lt h0 (by omega)
  have hLk_mod : (toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ) =
      toSigned .w32 ((p_180) % (4294967296 : ℤ)) := by
    have h0 : 0 ≤ toSigned .w32 ((p_180) % (4294967296 : ℤ)) := by rw [H.h_pre_5]; exact H.h_e_sz_Lk_nonneg
    have hlt : toSigned .w32 ((p_180) % (4294967296 : ℤ)) < 2 ^ 31 := by
      have hp_lt : p_180 % (4294967296 : ℤ) < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
      unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    exact Int.emod_eq_of_lt h0 (by omega)
  rw [hLq_mod, hLk_mod, H.h_pre_4, H.h_pre_5, ← H.h_pre_6, ← H.h_pre_7]

/-- Kernel stage 1: `substituteDefinitions` (from `:329`/`:331` assert cut `h_assert_2`) -/
private lemma stage_k_1 :
    (((-4294967296 : ℤ) + (cut_1364 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((0 : ℤ)))) + (if ((2147483648 : ℤ) ≤ (cut_1364 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((max (0 : ℤ) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))), (if ((∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ))))))) ∧ (¬ (∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ (¬ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ)))))))))) then (1 : ℤ) else 0)) := by
  have hts : ∀ v : ℤ,
      (((-4294967296 : ℤ) + v) + (if ((2147483648 : ℤ) ≤ v) then (0 : ℤ) else (4294967296 : ℤ))) = toSigned .w32 v := by
    intro v; unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  rw [hts, ← obl_rule_3 H, H.h_assert_2]
  exact stage_s_0 H

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (((-4294967296 : ℤ) + (cut_1364 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) + (if ((2147483648 : ℤ) ≤ (cut_1364 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((max (0 : ℤ) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))), (if ((∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ))))))) ∧ (¬ (∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ (¬ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ)))))))))) then (1 : ℤ) else 0)) :=
  (stage_k_0 H).trans (stage_k_1 H)

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((max (0 : ℤ) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))), (if ((∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ))))))) ∧ (¬ (∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ (¬ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ)))))))))) then (1 : ℤ) else 0)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((max (0 : ℤ) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))), (if ((∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ))))))) ∧ (¬ (∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ (¬ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ)))))))))) then (1 : ℤ) else 0)) := by
  rfl

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((max (0 : ℤ) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ))) / (128 : ℤ))), (if ((∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ))))))) ∧ (¬ (∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((j_1 / (128 : ℤ)) = ctaidX) ∧ (((j_2 / (128 : ℤ)) = j_0) ∧ (¬ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ)))))))))) then (1 : ℤ) else 0)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((max (0 : ℤ) ((e_sz_Lk + e_sz_tileN) - (1 : ℤ))) / e_sz_tileN)), (if ((∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lq), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lk), (((j_1 / e_sz_tileM) = ctaidX) ∧ (((j_2 / e_sz_tileN) = j_0) ∧ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ))))))) ∧ (¬ (∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lq), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lk), (((j_1 / e_sz_tileM) = ctaidX) ∧ (((j_2 / e_sz_tileN) = j_0) ∧ (¬ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ)))))))))) then (1 : ℤ) else 0)) :=
  (stage_s_0 H).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (((-4294967296 : ℤ) + (cut_1364 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) + (if ((2147483648 : ℤ) ≤ (cut_1364 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((max (0 : ℤ) ((e_sz_Lk + e_sz_tileN) - (1 : ℤ))) / e_sz_tileN)), (if ((∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lq), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lk), (((j_1 / e_sz_tileM) = ctaidX) ∧ (((j_2 / e_sz_tileN) = j_0) ∧ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ))))))) ∧ (¬ (∃ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lq), (∃ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Lk), (((j_1 / e_sz_tileM) = ctaidX) ∧ (((j_2 / e_sz_tileN) = j_0) ∧ (¬ ((j_2 % (128 : ℤ)) ≤ (j_1 % (128 : ℤ)))))))))) then (1 : ℤ) else 0)) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 180 (PtxSem.Semantics.Width.w32))
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n1
  let n3 : SymTerm := SymTerm.const (128)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n2 n3
  let n5 : SymTerm := SymTerm.const (1)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n4 n5
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n6 n3
  let n8 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 176 (PtxSem.Semantics.Width.w32))
  let n9 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n10 n3
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n11 n12
  let n14 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n14 n3
  let n16 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 2)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.nat)) n14 n3
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.nat)) n10 n3
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n18 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n17 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n13 n21
  let n23 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.or) 0) n0 n2 n22
  let n24 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.or) 0) n0 n9 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n20
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n17 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n13 n26
  let n28 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.or) 0) n0 n2 n27
  let n29 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.or) 0) n0 n9 n28
  let n30 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n24 n30
  let n32 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n0 n7 n31
  n32

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 180 (PtxSem.Semantics.Width.w32))
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n1
  let n3 : SymTerm := SymTerm.const (128)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.nat)) n2 n3
  let n5 : SymTerm := SymTerm.const (1)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.nat)) n4 n5
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n6 n3
  let n8 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 176 (PtxSem.Semantics.Width.w32))
  let n9 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n10 n3
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n11 n12
  let n14 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n14 n3
  let n16 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 2)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.eq)) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.nat)) n14 n3
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.nat)) n10 n3
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n18 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n17 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n13 n21
  let n23 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.or) 0) n0 n2 n22
  let n24 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.or) 0) n0 n9 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n20
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n17 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n13 n26
  let n28 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.or) 0) n0 n2 n27
  let n29 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.or) 0) n0 n9 n28
  let n30 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n24 n30
  let n32 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n0 n7 n31
  n32

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Functional.Write3_Site1364
