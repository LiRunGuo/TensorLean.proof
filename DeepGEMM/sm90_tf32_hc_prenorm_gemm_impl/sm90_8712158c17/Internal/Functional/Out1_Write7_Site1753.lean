import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 1 write 7 (site 1753): by rewriting, its loops' values closed` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 57, Spec steps: 3, Join steps: 0
- Replay plan: 17 obligations, 21 condRules, 8 kernel stages, 3 spec stages -/

namespace DeepGEMM.sm90_tf32_hc_prenorm_gemm_impl.«8712158c17».Functional.Out1_Write7_Site1753
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidX tid p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_input_a : List ℤ → ℝ)
    (e_sz_S : ℤ)
    (e_sz_M : ℤ)
    (e_sz_K : ℤ)
    (e_input_kSplit_cu : List ℤ → ℤ) : Prop where
  h_e_sz_S_nonneg : (0 : ℤ) ≤ e_sz_S
  h_e_sz_M_nonneg : (0 : ℤ) ≤ e_sz_M
  h_e_sz_K_nonneg : (0 : ℤ) ≤ e_sz_K
  h_e_input_kSplit_cu_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_kSplit_cu xs
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : ((BitVec.ofNat 64 tid.toNat &&& BitVec.ofNat 64 195).toNat : ℤ) = 64
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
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
  h_guard_0 : (¬ ((toSigned .w32 (((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (4 : ℤ)))) ≠ (0 : ℤ)))
  h_guard_1 : (¬ ((((ctaidX * (64 : ℤ)) + (((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ)) ≥ p_0))
  h_guard_2 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (0 : ℤ))
  h_guard_3 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (1 : ℤ))
  h_guard_4 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (4 : ℤ))
  h_guard_5 : (¬ ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) > (3 : ℤ)))
  h_inView_0 : ((0 : ℤ) < e_sz_S)
  h_inView_1 : ((0 : ℤ) ≤ (((ctaidX * (64 : ℤ)) + (((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_2 : ((((ctaidX * (64 : ℤ)) + (((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)) < e_sz_M)
  h_pre_0 : ((0 : ℤ) < e_sz_S)
  h_pre_1 : (p_0 = e_sz_M)
  h_pre_2 : ((4096 : ℤ) = e_sz_K)
  h_pre_3 : ((1 : ℤ) = e_sz_S)
  h_pre_4 : (nctaidX = ((1 : ℤ) * (((p_0 + (64 : ℤ)) - (1 : ℤ)) / (64 : ℤ))))
  h_pre_5 : (nctaidY = (1 : ℤ))
  h_pre_6 : (nctaidZ = (1 : ℤ))
  h_pre_7 : (ntidX = (256 : ℤ))
  h_pre_8 : (ntidY = (1 : ℤ))
  h_pre_9 : (ntidZ = (1 : ℤ))
  h_pre_10 : ((e_input_kSplit_cu [((0 : ℤ) % (e_sz_S + (1 : ℤ)))]) = (0 : ℤ))
  h_pre_11 : ((e_input_kSplit_cu [e_sz_S]) = e_sz_K)
  h_pre_12 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_S + (1 : ℤ))), ((if ((((j_0 * (64 : ℤ)) + (if (j_0 < (0 : ℤ)) then j_0 else (0 : ℤ))) * (64 : ℤ)) < (4096 : ℤ)) then (((j_0 * (64 : ℤ)) + (if (j_0 < (0 : ℤ)) then j_0 else (0 : ℤ))) * (64 : ℤ)) else (4096 : ℤ)) = (e_input_kSplit_cu [j_0])))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((1 : ℤ) * (((p_0 + (64 : ℤ)) - (1 : ℤ)) / (64 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidX tid p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_input_a : List ℤ → ℝ}
  {e_sz_S : ℤ}
  {e_sz_M : ℤ}
  {e_sz_K : ℤ}
  {e_input_kSplit_cu : List ℤ → ℤ}
  (H : CertHyps ctaidX tid p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_input_a e_sz_S e_sz_M e_sz_K e_input_kSplit_cu)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) + (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) + (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "two sums over adjacent ranges, one sum" (termEq) [Finset.sum_range_add, mul_add: Σ_{j < a + b} f j = Σ_{j < a} f j + Σ_{j < b} f (a + j); add_comm, ad] -/
private lemma obl_rule_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    (((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), (j_0 + (3840 : ℤ))]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), (j_0 + (3840 : ℤ))])) = ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), ((3840 : ℤ) + j_0)]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), ((3840 : ℤ) + j_0)]))) := by
  recon_cert_real

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (40 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_21 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_22 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (40 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (40 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    ((((ctaidX * (64 : ℤ)) + (((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_4 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) + (8 : ℤ))) := by
  recon_rule_step [obl_rule_5 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    ((e_input_a [((ctaidX * (64 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) + (8 : ℤ))), j_0]) = (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ))) := by
  recon_rule_step [obl_rule_6 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_7 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) + (8 : ℤ))) := by
  recon_rule_step [obl_rule_8 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    ((e_input_a [((ctaidX * (64 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) + (8 : ℤ))), (j_0 + (3840 : ℤ))]) = (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), (j_0 + (3840 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_9 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ))) := by
  recon_rule_step [obl_rule_11 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (3840 : ℤ)) :
    ((e_input_a [((ctaidX * (64 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ))), j_0]) = (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_12 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_13 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ))) := by
  recon_rule_step [obl_rule_14 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (256 : ℤ)) :
    ((e_input_a [((ctaidX * (64 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ))), (j_0 + (3840 : ℤ))]) = (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), (j_0 + (3840 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "two sums over adjacent ranges, one sum" [Finset.sum_range_add, mul_add: Σ_{j < a + b} f j = Σ_{j < a} f j + Σ_{j < b} f (a + j); add_comm, ad] -/
private lemma rule_step_16 :
    (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3840 : ℤ)), ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]))) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), (j_0 + (3840 : ℤ))]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), (j_0 + (3840 : ℤ))])))) = (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0])))) := by
  recon_rule_step [obl_rule_15 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_22 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (40 : ℤ))) := by
  recon_rule_step [obl_rule_20 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_23 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_21 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_24 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (40 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (40 : ℤ))) := by
  recon_rule_step [obl_rule_22 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_25 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((e_input_a [((ctaidX * (64 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (40 : ℤ))), j_0]) = (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (40 : ℤ)) + (ctaidX * (64 : ℤ))), j_0])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3840 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), j_0]))) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))])))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3840 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))])))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3840 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))])))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3840 : ℤ)), ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]))) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), (j_0 + (3840 : ℤ))]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), (j_0 + (3840 : ℤ))])))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3840 : ℤ)), ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]))) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), (j_0 + (3840 : ℤ))]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), (j_0 + (3840 : ℤ))])))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3840 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))])))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3840 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]))) := by
  recon_apply_rules [rule_step_0 H, rule_step_8 H, rule_step_9 H, rule_step_10 H, rule_step_11 H, rule_step_4 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((8 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.a.rules_cf` -/
private lemma stage_k_6 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (40 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (40 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]))) := by
  recon_apply_rules [rule_step_22 H, rule_step_23 H, rule_step_24 H, rule_step_25 H]

/-- Kernel stage 7: `norm.r0.a.normal_cf` -/
private lemma stage_k_7 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (40 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (40 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3840 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), j_0]))) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans ((stage_k_6 H).trans (stage_k_7 H)))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) := by
  rfl

/-- Spec stage 0: `spec.pre` -/
private lemma stage_s_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (((e_input_a [(((ctaidX * (64 : ℤ)) + (((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)])) ^ 2)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (((e_input_a [(((ctaidX * (64 : ℤ)) + (((40 : ℤ) + ((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294967100)).toNat : ℤ)) + (64 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (8 : ℤ))) + (((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294967100)).toNat : ℤ)) + (64 : ℤ)) % (4294967296 : ℤ))) / (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)])) ^ 2)) := by
  recon_stage_normal

/-- Spec stage 1: `spec.initNorm` -/
private lemma stage_s_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (((e_input_a [(((ctaidX * (64 : ℤ)) + (((40 : ℤ) + ((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294967100)).toNat : ℤ)) + (64 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (8 : ℤ))) + (((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294967100)).toNat : ℤ)) + (64 : ℤ)) % (4294967296 : ℤ))) / (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)])) ^ 2)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [(((ctaidX * (64 : ℤ)) + (((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_a [(((ctaidX * (64 : ℤ)) + (((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)), j_0]))) := by
  recon_stage_normal

/-- Spec stage 2: `align` -/
private lemma stage_s_2 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [(((ctaidX * (64 : ℤ)) + (((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_a [(((ctaidX * (64 : ℤ)) + (((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) := by
  recon_apply_align [obl_align_23 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (((e_input_a [(((ctaidX * (64 : ℤ)) + (((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)])) ^ 2)) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans (stage_s_2 H))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3840 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), j_0]))) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))]) * (e_input_a [((ctaidX * (64 : ℤ)) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (8 : ℤ)) % (18446744073709551616 : ℤ))), (j_0 + (3840 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (((e_input_a [(((ctaidX * (64 : ℤ)) + (((40 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)])) ^ 2)) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (4096)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (64)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (40)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (2)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (7)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.const (5)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n12
  let n14 : SymTerm := SymTerm.const (1)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.const (16)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n18
  let n20 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n0
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n19 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n23
  let n25 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n24
  n25

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (4096)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (64)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (40)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (2)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (7)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.const (5)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n12
  let n14 : SymTerm := SymTerm.const (1)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.const (16)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n18
  let n20 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n0
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n19 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n23
  let n25 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n24
  n25

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end DeepGEMM.sm90_tf32_hc_prenorm_gemm_impl.«8712158c17».Functional.Out1_Write7_Site1753
