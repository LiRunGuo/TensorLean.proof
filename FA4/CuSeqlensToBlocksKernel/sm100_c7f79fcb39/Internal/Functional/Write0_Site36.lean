import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 0 (site 36): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 7, lifted cells: 0
- Kernel steps: 14, Spec steps: 4, Join steps: 2
- Replay plan: 6 obligations, 5 condRules, 5 kernel stages, 0 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_c7f79fcb39.Functional.Write0_Site36
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_8 p_0 tid ctaidX ctaidZ ctaidY p_24 nctaidX nctaidY nctaidZ ntidX p_16 : ℤ)
    (e_sz_B : ℤ)
    (e_input_mCuTotalBlocks : List ℤ → ℤ)
    (e_sz_N : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_36 : ℤ → ℤ → ℤ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_input_mCuTotalBlocks_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_mCuTotalBlocks xs
  h_e_sz_N_nonneg : (0 : ℤ) ≤ e_sz_N
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (128 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (18446744073709551616 : ℤ)
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_p_24_lo : (0 : ℤ) ≤ p_24
  h_p_24_hi : p_24 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (18446744073709551616 : ℤ)
  h_guard_0 : (¬ ((toSigned .w32 (p_24)) ≤ (toSigned .w32 (((((BitVec.ofNat 32 ((((ctaidX * (128 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))))))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((((BitVec.ofNat 32 ((((ctaidX * (128 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((((BitVec.ofNat 32 ((((ctaidX * (128 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_N)
  h_assert_0 : ((0 : ℤ) ≤ (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))
  h_assert_1 : ((cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) < (4294967296 : ℤ))
  h_assert_2 : (((toSigned .w32 (p_24)) ≤ (toSigned .w32 (((((BitVec.ofNat 32 ((((ctaidX * (128 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))))) ∨ ((cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) = ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (e_input_mCuTotalBlocks [(j_0 + (1 : ℤ))]) ≤ ((ctaidX * (128 : ℤ)) + tid) then (1 : ℤ) else 0)) % (4294967296 : ℤ))))
  h_assert_3 : ((if ((2147483648 : ℤ) ≤ (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) then ((cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) - (4294967296 : ℤ)) else (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) = (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (e_input_mCuTotalBlocks [(j_0 + (1 : ℤ))]) ≤ ((ctaidX * (128 : ℤ)) + tid) then (1 : ℤ) else 0)))
  h_assert_4 : (((toSigned .w32 (p_24)) ≤ (toSigned .w32 ((((ctaidX * (128 : ℤ)) + ((tid) % (128 : ℤ))) % (4294967296 : ℤ))))) ∨ ((cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (128 : ℤ)))) = ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (e_input_mCuTotalBlocks [(j_0 + (1 : ℤ))]) ≤ ((ctaidX * (128 : ℤ)) + ((tid) % (128 : ℤ))) then (1 : ℤ) else 0)) % (4294967296 : ℤ))))
  h_assert_5 : ((((cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (128 : ℤ)))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (128 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) = (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (e_input_mCuTotalBlocks [(j_0 + (1 : ℤ))]) ≤ ((ctaidX * (128 : ℤ)) + ((tid) % (128 : ℤ))) then (1 : ℤ) else 0)))
  h_pre_0 : (((2 : ℤ) * e_sz_B) ≤ (2147483648 : ℤ))
  h_pre_1 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_B + (1 : ℤ))), ((¬ ((p_0 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_0 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))))) = (e_input_mCuTotalBlocks [j_0]))))
  h_pre_2 : (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ)) = e_sz_B)
  h_pre_3 : ((toSigned .w32 ((p_24) % (4294967296 : ℤ))) = e_sz_N)
  h_pre_4 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_24) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_5 : (ntidX = (128 : ℤ))
  h_pre_6 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_B + (1 : ℤ))), (((0 : ℤ) ≤ (p_0 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_0 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_7 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_N), (((0 : ℤ) ≤ (p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))

private lemma nat_mul_two_pow_or (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have h0 : a * 2 ^ k = 2 ^ k * a + 0 := by rw [Nat.mul_comm, Nat.add_zero]
  have h1 : a * 2 ^ k + b = 2 ^ k * a + b := by rw [Nat.mul_comm]
  have hlt0 : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
  rw [h1, Nat.testBit_two_pow_mul_add _ hb, h0, Nat.testBit_two_pow_mul_add _ hlt0]
  by_cases hi : i < k
  · simp [hi]
  · simp [hi, Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))]

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {p_8 p_0 tid ctaidX ctaidZ ctaidY p_24 nctaidX nctaidY nctaidZ ntidX p_16 : ℤ}
  {e_sz_B : ℤ}
  {e_input_mCuTotalBlocks : List ℤ → ℤ}
  {e_sz_N : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_36 : ℤ → ℤ → ℤ}
  (H : CertHyps p_8 p_0 tid ctaidX ctaidZ ctaidY p_24 nctaidX nctaidY nctaidZ ntidX p_16 e_sz_B e_input_mCuTotalBlocks e_sz_N mem_32 memReal_32 cut_36)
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
private lemma obl_rule_4 :
    (((0 : ℤ) ≤ tid) ∧ (tid < (128 : ℤ))) := by
  recon_cert_int

/-- equalBy intEq () -/
private lemma obl_join_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ))) :
    (((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_0)))) ≤ (((tid) % (128 : ℤ)) + (ctaidX * (128 : ℤ)))) ↔ ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_0)))) ≤ ((toSigned .w32 (((ctaidX * (128 : ℤ)) + ((tid) % (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) := by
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

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_4 :
    (((tid) % (128 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_4 H]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) =
    (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (128 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (128 : ℤ))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (128 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (128 : ℤ))))) =
    (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (128 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (128 : ℤ))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

/-- Kernel stage 2: `norm.r0.a.rules0` -/
private lemma stage_k_2 :
    (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (128 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (128 : ℤ))))) =
    (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) := by
  recon_apply_rules [rule_step_4 H]

/-- Kernel stage 3: `norm.r0.a.normal0` -/
private lemma stage_k_3 :
    (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (tid))) =
    (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (128 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (128 : ℤ))))) := by
  recon_stage_normal

/-- Kernel stage 4: `substituteDefinitions` -/
private lemma stage_k_4 :
    (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (128 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (128 : ℤ))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ))), (if ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_0)))) % (18446744073709551616 : ℤ)) ≤ (((tid) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) then (1 : ℤ) else 0)) := by
  have ha5 := H.h_assert_5
  rw [rule_step_3 H] at ha5
  have hL :
      (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (128 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) (((tid) % (128 : ℤ))))) =
      (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (e_input_mCuTotalBlocks [(j_0 + (1 : ℤ))]) ≤ ((ctaidX * (128 : ℤ)) + ((tid) % (128 : ℤ))) then (1 : ℤ) else 0)) := by
    omega
  rw [hL, H.h_pre_2]
  apply Finset.sum_congr rfl
  intro j_0 hj
  simp only [Finset.mem_Ico] at hj
  have hp1 := (H.h_pre_1 (j_0 + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2
  have haddr : (4 : ℤ) + j_0 * 4 + p_0 = p_0 + (j_0 + 1) * 1 * 4 := by ring
  rw [haddr, hp1]
  have hnn := H.h_e_input_mCuTotalBlocks_nonneg [j_0 + 1]
  have hmem := H.h_mem_32_range (p_0 + (j_0 + 1) * 1 * 4)
  have hlt : e_input_mCuTotalBlocks [j_0 + 1] < 2147483648 := by
    rw [← hp1]; simp only [toSigned_w32]; split_ifs <;> omega
  rw [Int.emod_eq_of_lt hnn (by omega : e_input_mCuTotalBlocks [j_0 + 1] < 18446744073709551616),
      add_comm (ctaidX * 128) (tid % 128)]

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ))), (if ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_0)))) % (18446744073709551616 : ℤ)) ≤ (((tid) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) then (1 : ℤ) else 0)) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ))), (if ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_0)))) % (18446744073709551616 : ℤ)) ≤ (((tid) % (128 : ℤ)) + (ctaidX * (128 : ℤ))) then (1 : ℤ) else 0)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ))), (if ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_0)))) % (18446744073709551616 : ℤ)) ≤ ((toSigned .w32 (((ctaidX * (128 : ℤ)) + ((tid) % (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) then (1 : ℤ) else 0)) := by
  have hnx := H.h_pre_4 0 (by decide)
  simp only [ite_true] at hnx
  have hp24 : toSigned .w32 (p_24 % 4294967296) < 2147483648 := by
    have := H.h_p_24_lo; have := H.h_p_24_hi
    simp only [toSigned_w32]; split_ifs <;> omega
  have hge : (0 : ℤ) ≤ ctaidX * 128 + tid % 128 := by
    have := H.h_ctaidX_lo; have := H.htid_lo; omega
  have hlt : ctaidX * 128 + tid % 128 < 2147483648 := by
    have := H.h_ctaidX_lt_nctaidX; have := H.htid_lo; have := H.htid_hi; omega
  rw [toSigned_w32_emod_w64_of_bounds hge hlt, add_comm (tid % 128) (ctaidX * 128)]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ))), (if ((toSigned .w32 (mem_32 ((((4 : ℤ) + (j_0 * (4 : ℤ))) + p_0)))) % (18446744073709551616 : ℤ)) ≤ ((toSigned .w32 (((ctaidX * (128 : ℤ)) + ((tid) % (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) then (1 : ℤ) else 0)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (e_input_mCuTotalBlocks [(j_0 + (1 : ℤ))]) ≤ ((toSigned .w32 ((((BitVec.ofNat 32 ((((ctaidX * (128 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)) then (1 : ℤ) else 0)) := by
  have hnx := H.h_pre_4 0 (by decide)
  simp only [ite_true] at hnx
  have hp24 : toSigned .w32 (p_24 % 4294967296) < 2147483648 := by
    have := H.h_p_24_lo; have := H.h_p_24_hi
    simp only [toSigned_w32]; split_ifs <;> omega
  have hcx_lo := H.h_ctaidX_lo
  have hcx_lt := H.h_ctaidX_lt_nctaidX
  have htid_lo := H.htid_lo
  have htid_hi := H.htid_hi
  have hcx128_lt : ctaidX * 128 < 2147483648 := by omega
  have hmod1 : (ctaidX * (128 : ℤ)) % 4294967296 = ctaidX * 128 := Int.emod_eq_of_lt (by omega) (by omega)
  have hmod2 : tid % (4294967296 : ℤ) = tid := Int.emod_eq_of_lt (by omega) (by omega)
  have htid128 : tid % (128 : ℤ) = tid := Int.emod_eq_of_lt htid_lo htid_hi
  have hbv :
      (((BitVec.ofNat 32 ((((ctaidX * (128 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) |||
        (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ) =
      ((ctaidX * (128 : ℤ)) + ((tid) % (128 : ℤ))) % (4294967296 : ℤ) := by
    rw [hmod1, hmod1, hmod2, htid128, Int.emod_eq_of_lt (by omega) (by omega)]
    simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
    have hltA : (ctaidX * 128).toNat < 2 ^ 32 := by omega
    have hltB : tid.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB]
    have hmul : (ctaidX * 128).toNat = ctaidX.toNat * 2 ^ 7 := by omega
    rw [hmul, nat_mul_two_pow_or ctaidX.toNat tid.toNat 7 (by omega)]
    omega
  rw [hbv, H.h_pre_2]
  apply Finset.sum_congr rfl
  intro j_0 hj
  simp only [Finset.mem_Ico] at hj
  have hp1 := (H.h_pre_1 (j_0 + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2
  have haddr : (4 : ℤ) + j_0 * 4 + p_0 = p_0 + (j_0 + 1) * 1 * 4 := by ring
  rw [haddr, hp1]
  have hnn := H.h_e_input_mCuTotalBlocks_nonneg [j_0 + 1]
  have hmem := H.h_mem_32_range (p_0 + (j_0 + 1) * 1 * 4)
  have hlt : e_input_mCuTotalBlocks [j_0 + 1] < 2147483648 := by
    rw [← hp1]; simp only [toSigned_w32]; split_ifs <;> omega
  rw [Int.emod_eq_of_lt hnn (by omega : e_input_mCuTotalBlocks [j_0 + 1] < 18446744073709551616)]

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (((-4294967296 : ℤ) + (if ((2147483648 : ℤ) ≤ (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) then (0 : ℤ) else (4294967296 : ℤ))) + (cut_36 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (e_input_mCuTotalBlocks [(j_0 + (1 : ℤ))]) ≤ ((toSigned .w32 ((((BitVec.ofNat 32 ((((ctaidX * (128 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)) then (1 : ℤ) else 0)) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n1
  let n3 : SymTerm := SymTerm.const (1)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (4)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n5
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n5 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w64))
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n9
  let n11 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n10
  let n12 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n11
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n14 : SymTerm := SymTerm.const (127)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n17 : SymTerm := SymTerm.const (128)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n12 n19
  let n21 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n0 n4 n20
  n21

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n1
  let n3 : SymTerm := SymTerm.const (1)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (4)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n5
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n5 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w64))
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n9
  let n11 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n10
  let n12 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n11
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n14 : SymTerm := SymTerm.const (7)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n13 n14
  let n16 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n17 : SymTerm := SymTerm.const (127)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n15 n18
  let n20 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n12 n20
  let n22 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.iadd) 0) n0 n4 n21
  n22

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_c7f79fcb39.Functional.Write0_Site36
