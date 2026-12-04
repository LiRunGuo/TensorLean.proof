import Reconstruct.CertTactic

import DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Internal.Functional.Common

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 2 staging 4 writes of site 721 group 5 (site 721): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 218, Spec steps: 23, Join steps: 1
- Replay plan: 32 obligations, 36 condRules, 9 kernel stages, 0 spec stages -/

namespace DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Functional.GemmD.Site721_G5
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical
open DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Functional.Common

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidX tid copy_700000_0 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_M : ℤ)
    (e_input_a : List ℤ → ℝ)
    (e_input_b : List ℤ → ℝ)
    (e_sz_S : ℤ)
    (e_sz_N : ℤ)
    (e_input_kSplit_cu : List ℤ → ℤ)
    (e_sz_K : ℤ) : Prop where
  h_e_sz_M_nonneg : (0 : ℤ) ≤ e_sz_M
  h_e_sz_S_nonneg : (0 : ℤ) ≤ e_sz_S
  h_e_sz_N_nonneg : (0 : ℤ) ≤ e_sz_N
  h_e_input_kSplit_cu_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_kSplit_cu xs
  h_e_sz_K_nonneg : (0 : ℤ) ≤ e_sz_K
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : (tid / (16 : ℤ)) % (16 : ℤ) = (6 : ℤ)
  h_copy_700000_0_lo : (0 : ℤ) ≤ copy_700000_0
  h_copy_700000_0_hi : copy_700000_0 < 4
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
  h_guard_0 : (¬ (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) > (15 : ℤ)))
  h_guard_1 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (2 : ℤ)))
  h_guard_2 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (1 : ℤ)))
  h_guard_3 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (0 : ℤ))
  h_guard_4 : (¬ ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) > (3 : ℤ)))
  h_guard_5 : (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ)) < (2048 : ℤ))
  h_inView_0 : ((0 : ℤ) < e_sz_S)
  h_inView_1 : ((0 : ℤ) ≤ ((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_2 : (((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_M)
  h_inView_3 : ((0 : ℤ) ≤ ((toSigned .w32 ((Int.tmod (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_4 : (((toSigned .w32 ((Int.tmod (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_N)
  h_pre_0 : ((0 : ℤ) < e_sz_S)
  h_pre_1 : ((e_input_kSplit_cu [((0 : ℤ) % (e_sz_S + (1 : ℤ)))]) = (0 : ℤ))
  h_pre_2 : ((e_input_kSplit_cu [e_sz_S]) = e_sz_K)
  h_pre_3 : (e_sz_N ≤ (128 : ℤ))
  h_pre_4 : ((e_sz_N % (8 : ℤ)) = (0 : ℤ))
  h_pre_5 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_S + (1 : ℤ))), ((if ((((j_0 * (64 : ℤ)) + (if (j_0 < (0 : ℤ)) then j_0 else (0 : ℤ))) * (64 : ℤ)) < (4096 : ℤ)) then (((j_0 * (64 : ℤ)) + (if (j_0 < (0 : ℤ)) then j_0 else (0 : ℤ))) * (64 : ℤ)) else (4096 : ℤ)) = (e_input_kSplit_cu [j_0])))
  h_pre_6 : (p_0 = e_sz_M)
  h_pre_7 : ((24 : ℤ) = e_sz_N)
  h_pre_8 : ((1 : ℤ) = e_sz_S)
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((1 : ℤ) * (((p_0 + (64 : ℤ)) - (1 : ℤ)) / (64 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_11 : (ntidX = (256 : ℤ))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidX tid copy_700000_0 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_M : ℤ}
  {e_input_a : List ℤ → ℝ}
  {e_input_b : List ℤ → ℝ}
  {e_sz_S : ℤ}
  {e_sz_N : ℤ}
  {e_input_kSplit_cu : List ℤ → ℤ}
  {e_sz_K : ℤ}
  (H : CertHyps ctaidX tid copy_700000_0 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_M e_input_a e_input_b e_sz_S e_sz_N e_input_kSplit_cu e_sz_K)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_46 :
    (((0 : ℤ) ≤ tid) ∧ (tid < (256 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_47 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (256 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer max or min whose arguments' order the ranges show, that argument" [max_eq_left, max_eq_right, min_eq_left, min_eq_right] -/
private lemma obl_rule_48 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((0 : ℤ) ≤ ((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_49 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) = ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma obl_rule_50 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((0 : ℤ) ≤ (((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_51 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_52 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_53 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((Int.tmod ((toSigned .w64 (((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma obl_rule_54 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((0 : ℤ) ≤ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_55 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0)) % (18446744073709551616 : ℤ)) = (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_56 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0)) % (18446744073709551616 : ℤ)) = (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_57 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0)) % (18446744073709551616 : ℤ)) = (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_58 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0)) % (18446744073709551616 : ℤ)) = (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_59 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0)) % (18446744073709551616 : ℤ)) = (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_60 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_61 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_62 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_63 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_64 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_65 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_66 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_67 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_68 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_69 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma obl_rule_70 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    ((_s16 + (if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then ((1 : ℤ) - _s16) else (0 : ℤ))) = (((2 : ℤ) * _s0) + (1 : ℤ)))) := by
  exact hc_obl_table_2s0 j_0 h_j_0_lo h_j_0_hi

/-- Rule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma obl_rule_71 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((2 : ℤ) * _s0) + (1 : ℤ)) - (_s16 * (2 : ℤ))) - (if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then (_s16 * (-2 : ℤ)) else (0 : ℤ))) else (0 : ℤ)) = (((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)))) := by
  exact hc_obl_table_parity j_0 h_j_0_lo h_j_0_hi

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_72 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((16 : ℤ) + copy_700000_0) % (18446744073709551616 : ℤ)) = (copy_700000_0 + (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a reduction over a permutation of its range, over the range" [Finset.sum_nbij', Finset.fold over a bijection: ⨁_{x ∈ box} f (π x) = ⨁_{d < N} f d, π a bijection o] -/
private lemma obl_rule_73 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    (((((((if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then (_s16 * (-2 : ℤ)) else (0 : ℤ)) * (64 : ℤ)) + (_s16 * (128 : ℤ))) + (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) * (768 : ℤ))) + ((j_0) % (64 : ℤ))) + ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) = j_0)) := by
  exact hc_obl_perm_64 j_0 h_j_0_lo h_j_0_hi

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_74 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M)) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (256 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_75 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M)) :
    ((((16 : ℤ) + copy_700000_0) % (18446744073709551616 : ℤ)) = (copy_700000_0 + (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_76 :
    ((((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_77 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_0 :
    (((tid) % (256 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_46 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((tid) % (256 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_47 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an integer max or min whose arguments' order the ranges show, that argument" [max_eq_left, max_eq_right, min_eq_left, min_eq_right] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((max (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ)))) ((0 : ℤ))) = ((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_48 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) = ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))) := by
  recon_rule_step [obl_rule_49 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma rule_step_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) = ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))) := by
  recon_rule_step [obl_rule_50 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_51 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)))) := by
  recon_rule_step [obl_rule_52 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((Int.tmod ((toSigned .w64 (((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step [obl_rule_53 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma rule_step_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (6 : ℤ)) = (((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step [obl_rule_54 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (6 : ℤ)) = ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0)) % (18446744073709551616 : ℤ)) = (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0))) := by
  recon_rule_step [obl_rule_55 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0)) % (18446744073709551616 : ℤ)) = (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0))) := by
  recon_rule_step [obl_rule_56 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0)) % (18446744073709551616 : ℤ)) = (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0))) := by
  recon_rule_step [obl_rule_57 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0)) % (18446744073709551616 : ℤ)) = (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0))) := by
  recon_rule_step [obl_rule_58 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0)) % (18446744073709551616 : ℤ)) = (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0))) := by
  recon_rule_step [obl_rule_59 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ))) := by
  recon_rule_step [obl_rule_60 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_16 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ))) := by
  recon_rule_step [obl_rule_61 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ))) := by
  recon_rule_step [obl_rule_62 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ))) := by
  recon_rule_step [obl_rule_63 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (6 : ℤ))) := by
  recon_rule_step [obl_rule_64 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_20 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (0 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ))) := by
  recon_rule_step [obl_rule_65 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_21 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (1 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ))) := by
  recon_rule_step [obl_rule_66 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_22 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (2 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ))) := by
  recon_rule_step [obl_rule_67 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_23 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (3 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ))) := by
  recon_rule_step [obl_rule_68 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_24 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (4 : ℤ) < (toSigned .w64 (((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ)))) then (1 : ℤ) else 0) * (12 : ℤ))) := by
  recon_rule_step [obl_rule_69 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma rule_step_25 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    ((_s16 + (if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then ((1 : ℤ) - _s16) else (0 : ℤ))) = (((2 : ℤ) * _s0) + (1 : ℤ)))) := by
  exact obl_rule_70 H j_0 h_j_0_lo h_j_0_hi

/-- CondRule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma rule_step_26 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((2 : ℤ) * _s0) + (1 : ℤ)) - (_s16 * (2 : ℤ))) - (if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then (_s16 * (-2 : ℤ)) else (0 : ℤ))) else (0 : ℤ)) = (((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)))) := by
  exact obl_rule_71 H j_0 h_j_0_lo h_j_0_hi

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_27 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((copy_700000_0) % (4 : ℤ)) = copy_700000_0) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_28 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((16 : ℤ) + copy_700000_0) % (18446744073709551616 : ℤ)) = (copy_700000_0 + (16 : ℤ))) := by
  recon_rule_step [obl_rule_72 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a reduction over a permutation of its range, over the range" [Finset.sum_nbij', Finset.fold over a bijection: ⨁_{x ∈ box} f (π x) = ⨁_{d < N} f d, π a bijection o] -/
private lemma rule_step_29 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    ((e_input_a [((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))), ((((((if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then (_s16 * (-2 : ℤ)) else (0 : ℤ)) * (64 : ℤ)) + (_s16 * (128 : ℤ))) + (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) * (768 : ℤ))) + ((j_0) % (64 : ℤ))) + ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0])))) = (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0])))) := by
  exact hc_sum_perm_64 (fun j_0 k => (e_input_a [((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))), k]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0]))

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_30 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M)) :
    (((tid) % (256 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_74 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_31 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M)) :
    (((copy_700000_0) % (4 : ℤ)) = copy_700000_0) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_32 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M)) :
    ((((16 : ℤ) + copy_700000_0) % (18446744073709551616 : ℤ)) = (copy_700000_0 + (16 : ℤ))) := by
  recon_rule_step [obl_rule_75 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_33 :
    ((((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_76 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_34 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_77 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_35 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((e_input_a [((ctaidX * (64 : ℤ)) + (((tid) % (16 : ℤ)) + (48 : ℤ))), j_0]) = (e_input_a [((((tid) % (16 : ℤ)) + (48 : ℤ)) + (ctaidX * (64 : ℤ))), j_0])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s20 : ℤ := (if _p16 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p17 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s21 : ℤ := (if _p16 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p17 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _p22 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _s23 : ℤ := (if _p22 then (_s20 * (-2 : ℤ)) else (0 : ℤ));
    ((e_input_a [(max (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ)))) ((0 : ℤ))), (((((_s20 * (128 : ℤ)) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s21 + (if _p22 then ((1 : ℤ) - _s21) else (0 : ℤ))) - (_s20 * (2 : ℤ))) - _s23) else (0 : ℤ)) * (64 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + (_s23 * (64 : ℤ))) + ((j_0) % (64 : ℤ)))]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0])))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (((0 : ℤ)) : ℝ))) =
    (if (((ctaidX * (64 : ℤ)) + ((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p20 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s21 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s22 : ℤ := (if _p16 then (_s21 * (-2 : ℤ)) else (0 : ℤ));
    let _s23 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    ((e_input_a [(max (((ctaidX * (64 : ℤ)) + ((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ)))) ((0 : ℤ))), (((((_s22 * (64 : ℤ)) + (_s21 * (128 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + ((j_0) % (64 : ℤ))) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s23 + (if _p16 then ((1 : ℤ) - _s23) else (0 : ℤ))) - (_s21 * (2 : ℤ))) - _s22) else (0 : ℤ)) * (64 : ℤ)))]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0])))) else (((0 : ℤ)) : ℝ)) := by
  refine ite_congr ?_ (fun _ => ?_) (fun _ => by simp)
  · congr 1; recon_cert_int
  refine Finset.sum_congr rfl fun j_0 hj => ?_
  have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
  rw [hc_g1345_body_lhs (fun k => (e_input_a [(max (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ)))) ((0 : ℤ))), k]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0])) j_0 hlo hhi,
      hc_g1345_body_rhs (fun k => (e_input_a [(max (((ctaidX * (64 : ℤ)) + ((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ)))) ((0 : ℤ))), k]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0])) j_0 hlo hhi]
  recon_eq_modulo_int

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if (((ctaidX * (64 : ℤ)) + ((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p20 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s21 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s22 : ℤ := (if _p16 then (_s21 * (-2 : ℤ)) else (0 : ℤ));
    let _s23 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    ((e_input_a [(max (((ctaidX * (64 : ℤ)) + ((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ)))) ((0 : ℤ))), (((((_s22 * (64 : ℤ)) + (_s21 * (128 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + ((j_0) % (64 : ℤ))) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s23 + (if _p16 then ((1 : ℤ) - _s23) else (0 : ℤ))) - (_s21 * (2 : ℤ))) - _s22) else (0 : ℤ)) * (64 : ℤ)))]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0])))) else (((0 : ℤ)) : ℝ)) =
    (if (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) := by
  refine ite_congr ?_ (fun _ => ?_) (fun _ => by simp)
  · congr 1; recon_cert_int
  refine Finset.sum_congr rfl fun j_0 hj => ?_
  have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
  rw [hc_g1345_body_rhs (fun k => (e_input_a [(max (((ctaidX * (64 : ℤ)) + ((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ)))) ((0 : ℤ))), k]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0])) j_0 hlo hhi]
  recon_eq_modulo_int

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) =
    (if (((ctaidX * (64 : ℤ)) + ((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [(((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if (((ctaidX * (64 : ℤ)) + ((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [(((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) =
    (if (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [(((tid - (48 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) := by
  recon_apply_rules [rule_step_0 H, rule_step_30 H, rule_step_31 H, rule_step_32 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [(((tid - (48 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) =
    (if (((ctaidX * (64 : ℤ)) + ((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [(((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if (((ctaidX * (64 : ℤ)) + ((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [(((((tid) % (256 : ℤ)) - (48 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) =
    (if (((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [((copy_700000_0 + (16 : ℤ)) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if (((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [((copy_700000_0 + (16 : ℤ)) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) =
    (if (((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Kernel stage 7: `norm.r0.a.rules_cf` -/
private lemma stage_k_7 :
    (if (((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) =
    (if (((ctaidX * (64 : ℤ)) + (((tid) % (16 : ℤ)) + (48 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((((tid) % (16 : ℤ)) + (48 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) := by
  recon_apply_rules [rule_step_33 H, rule_step_34 H, rule_step_35 H, rule_step_27 H, rule_step_28 H]

/-- Kernel stage 8: `norm.r0.a.normal_cf` -/
private lemma stage_k_8 :
    (if (((ctaidX * (64 : ℤ)) + (((tid) % (16 : ℤ)) + (48 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((((tid) % (16 : ℤ)) + (48 : ℤ)) + (ctaidX * (64 : ℤ))), j_0]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) =
    (if (((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s20 : ℤ := (if _p16 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p17 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s21 : ℤ := (if _p16 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p17 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _p22 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _s23 : ℤ := (if _p22 then (_s20 * (-2 : ℤ)) else (0 : ℤ));
    ((e_input_a [(max (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ)))) ((0 : ℤ))), (((((_s20 * (128 : ℤ)) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s21 + (if _p22 then ((1 : ℤ) - _s21) else (0 : ℤ))) - (_s20 * (2 : ℤ))) - _s23) else (0 : ℤ)) * (64 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + (_s23 * (64 : ℤ))) + ((j_0) % (64 : ℤ)))]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0])))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (((0 : ℤ)) : ℝ))) =
    (if (((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans ((stage_k_6 H).trans ((stage_k_7 H).trans (stage_k_8 H))))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if (((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) := by
  have h_nctaid : nctaidX = 1 * ((p_0 + 64 - 1) / 64) := by
    have := H.h_pre_9 0 (by decide); simpa using this
  have hrow := (hc_tma_row_grp ctaidX tid copy_700000_0 4 64 nctaidX p_0 e_sz_M H.h_ctaidX_lo H.h_ctaidX_lt_nctaidX h_nctaid H.h_p_0_hi H.h_pre_6 H.htid_lo (by have := H.htid_lo; have := H.htid_hi; have := H.htid_guard; omega) (by have := H.htid_lo; have := H.htid_hi; have := H.htid_guard; omega) H.h_copy_700000_0_lo H.h_copy_700000_0_hi (by decide) (by decide) (by decide) H.h_inView_2).2
  have hlt : (((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) < e_sz_M := by
    have := H.htid_lo; have := H.htid_hi; have := H.htid_guard
    have := H.h_ctaidX_lo; omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  try recon_eq_modulo_int

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((48 : ℤ) + ((tid) % (16 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [(((16 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)]) * (e_input_b [((toSigned .w32 ((Int.tmod (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)]))) := by
  have h_nctaid : nctaidX = 1 * ((p_0 + 64 - 1) / 64) := by
    have := H.h_pre_9 0 (by decide); simpa using this
  have hrow := (hc_tma_row_grp ctaidX tid copy_700000_0 4 64 nctaidX p_0 e_sz_M H.h_ctaidX_lo H.h_ctaidX_lt_nctaidX h_nctaid H.h_p_0_hi H.h_pre_6 H.htid_lo (by have := H.htid_lo; have := H.htid_hi; have := H.htid_guard; omega) (by have := H.htid_lo; have := H.htid_hi; have := H.htid_guard; omega) H.h_copy_700000_0_lo H.h_copy_700000_0_hi (by decide) (by decide) (by decide) H.h_inView_2).1
  have hcol := hc_tma_col_grp tid copy_700000_0 4 64 H.htid_lo H.htid_hi H.h_copy_700000_0_lo H.h_copy_700000_0_hi (by decide) (by decide) (by decide)
  rw [hrow, hcol]
  recon_eq_modulo_int

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s20 : ℤ := (if _p16 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p17 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s21 : ℤ := (if _p16 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p17 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _p22 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _s23 : ℤ := (if _p22 then (_s20 * (-2 : ℤ)) else (0 : ℤ));
    ((e_input_a [(max (((ctaidX * (64 : ℤ)) + ((tid - (48 : ℤ)) % (18446744073709551616 : ℤ)))) ((0 : ℤ))), (((((_s20 * (128 : ℤ)) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s21 + (if _p22 then ((1 : ℤ) - _s21) else (0 : ℤ))) - (_s20 * (2 : ℤ))) - _s23) else (0 : ℤ)) * (64 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + (_s23 * (64 : ℤ))) + ((j_0) % (64 : ℤ)))]) * (e_input_b [(copy_700000_0 + (16 : ℤ)), j_0])))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (((0 : ℤ)) : ℝ))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)]) * (e_input_b [((toSigned .w32 ((Int.tmod (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)]))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n1 : SymTerm := SymTerm.const (64)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n0 n1
  let n3 : SymTerm := SymTerm.const (48)
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n5 : SymTerm := SymTerm.const (15)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n4 n5
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n2 n7
  let n9 : SymTerm := SymTerm.const (0)
  let n10 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.M" (PtxSem.Symbolic.SpecElemTy.nat)) n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n8 n10
  let n12 : SymTerm := SymTerm.const (4096)
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n13 n9
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n8 n14
  let n16 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n15
  let n17 : SymTerm := SymTerm.const (16)
  let n18 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n19 : SymTerm := SymTerm.const (3)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n18 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n17 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n14
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.b" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n16 n23
  let n25 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n9 n12 n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n9
  let n27 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n11 n25 n26
  n27

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (4096)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (64)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (15)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n8
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n9
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n0
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n12
  let n14 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n13
  let n15 : SymTerm := SymTerm.const (16)
  let n16 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n17 : SymTerm := SymTerm.const (3)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n19 n12
  let n21 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.b" (PtxSem.Symbolic.SpecElemTy.real)) n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n14 n21
  let n23 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n22
  n23

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n1 : SymTerm := SymTerm.const (64)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n0 n1
  let n3 : SymTerm := SymTerm.const (48)
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n5 : SymTerm := SymTerm.const (15)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n4 n5
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n2 n7
  let n9 : SymTerm := SymTerm.const (0)
  let n10 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.M" (PtxSem.Symbolic.SpecElemTy.nat)) n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n8 n10
  n11

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Functional.GemmD.Site721_G5
