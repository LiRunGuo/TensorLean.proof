import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 1 write 0 (site 198): by rewriting` (element 0)
- Outcome: `realQuery`, CTA bits: 8, lifted cells: 0
- Kernel steps: 52, Spec steps: 24, Join steps: 0
- Replay plan: 18 obligations, 20 condRules, 7 kernel stages, 7 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_co.d99da0a181.Functional.Write0_Site198
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_68 ctaidZ tid ctaidX p_8 ctaidY p_20 p_16 nctaidX p_224 nctaidY nctaidZ p_228 p_64 p_12 p_72 p_204 p_220 p_192 p_208 ntidX : ℤ)
    (e_input_mLSE_partial : List ℤ → ExtReal ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_numSplits : List ℤ → ℤ)
    (cut_83 : ℤ → ℤ → ℤ)
    (cut_85 : ℤ → ℤ → ℤ)
    (cut_28 : ℤ → ℤ → ℤ) : Prop where
  h_e_input_mLSE_partial_ne_top : ∀ xs, e_input_mLSE_partial xs ≠ (⊤ : ExtReal ℝ)
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_numSplits_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_numSplits xs
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_p_68_lo : (0 : ℤ) ≤ p_68
  h_p_68_hi : p_68 < (4294967296 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_p_20_lo : (0 : ℤ) ≤ p_20
  h_p_20_hi : p_20 < (4294967296 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_p_224_lo : (0 : ℤ) ≤ p_224
  h_p_224_hi : p_224 < (4294967296 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_p_228_lo : (0 : ℤ) ≤ p_228
  h_p_228_hi : p_228 < (4294967296 : ℤ)
  h_p_64_lo : (0 : ℤ) ≤ p_64
  h_p_64_hi : p_64 < (4294967296 : ℤ)
  h_p_12_lo : (0 : ℤ) ≤ p_12
  h_p_12_hi : p_12 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (4294967296 : ℤ)
  h_p_204_lo : (0 : ℤ) ≤ p_204
  h_p_204_hi : p_204 < (4294967296 : ℤ)
  h_p_220_lo : (0 : ℤ) ≤ p_220
  h_p_220_hi : p_220 < (4294967296 : ℤ)
  h_p_192_lo : (0 : ℤ) ≤ p_192
  h_p_192_hi : p_192 < (4294967296 : ℤ)
  h_p_208_lo : (0 : ℤ) ≤ p_208
  h_p_208_hi : p_208 < (4294967296 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_guard_0 : (¬ ((((((BitVec.ofNat 32 ((((tid) % (32 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((ctaidY) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) ≠ (0 : ℤ)) ∨ ((toSigned .w32 ((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if (((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) then ((e_sz_seqlen_q [ctaidZ]) * e_sz_H) else (cut_28 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))))))))
  h_inView_0 : ((0 : ℤ) ≤ ctaidZ)
  h_inView_1 : (ctaidZ < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [ctaidZ]))
  h_assert_0 : ((0 : ℤ) ≤ (cut_28 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))))
  h_assert_1 : ((cut_28 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) < (4294967296 : ℤ))
  h_assert_2 : ((¬ (((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_28 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_28 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_28 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) = ((e_sz_seqlen_q [ctaidZ]) * e_sz_H)))
  h_assert_3 : ((0 : ℤ) ≤ (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))
  h_assert_4 : ((cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_5 : ((¬ (((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B))) ∨ ((¬ (((ctaidX * (8 : ℤ)) + ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) / (32 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) ∨ ((cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))) = (((ctaidX * (8 : ℤ)) + ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) / (32 : ℤ))) / (e_sz_seqlen_q [ctaidZ])))))
  h_assert_6 : ((0 : ℤ) ≤ (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))
  h_assert_7 : ((cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) < (4294967296 : ℤ))
  h_assert_8 : ((¬ (((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B))) ∨ ((¬ (((ctaidX * (8 : ℤ)) + (tid / (32 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) ∨ ((cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)) = (((ctaidX * (8 : ℤ)) + (tid / (32 : ℤ))) % (e_sz_seqlen_q [ctaidZ])))))
  h_pre_0 : ((toSigned .w32 ((p_20) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_1 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_2 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))
  h_pre_3 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((toSigned .w32 ((p_68) % (4294967296 : ℤ))) = (e_sz_numSplits [j_0])))
  h_pre_4 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (toSigned .w32 ((p_224) % (4294967296 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (toSigned .w32 ((p_228) % (4294967296 : ℤ)))))))
  h_pre_5 : ((toSigned .w32 ((p_224) % (4294967296 : ℤ))) = (((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) * (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) + (8 : ℤ)) - (1 : ℤ)) / (8 : ℤ)))
  h_pre_6 : ((toSigned .w32 ((p_228) % (4294967296 : ℤ))) = (toSigned .w32 ((p_20) % (4294967296 : ℤ))))
  h_pre_7 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (16 : ℤ))
  h_pre_8 : ((toSigned .w32 ((p_68) % (4294967296 : ℤ))) ≤ (32 : ℤ))
  h_pre_9 : ((toSigned .w32 ((p_64) % (4294967296 : ℤ))) = (toSigned .w32 ((p_8) % (4294967296 : ℤ))))
  h_pre_10 : ((toSigned .w32 ((p_68) % (4294967296 : ℤ))) = (toSigned .w32 ((p_12) % (4294967296 : ℤ))))
  h_pre_11 : ((toSigned .w32 ((p_72) % (4294967296 : ℤ))) = (toSigned .w32 ((p_16) % (4294967296 : ℤ))))
  h_pre_12 : ((toSigned .w32 ((p_204) % (4294967296 : ℤ))) = (toSigned .w32 ((p_8) % (4294967296 : ℤ))))
  h_pre_13 : ((toSigned .w32 ((p_220) % (4294967296 : ℤ))) = (toSigned .w32 ((p_16) % (4294967296 : ℤ))))
  h_pre_14 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) = (toSigned .w32 ((p_204) % (4294967296 : ℤ))))
  h_pre_15 : ((toSigned .w32 ((p_208) % (4294967296 : ℤ))) = (toSigned .w32 ((p_220) % (4294967296 : ℤ))))
  h_pre_16 : (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) * (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) < (2147483648 : ℤ))
  h_pre_17 : (ntidX = (256 : ℤ))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {p_68 ctaidZ tid ctaidX p_8 ctaidY p_20 p_16 nctaidX p_224 nctaidY nctaidZ p_228 p_64 p_12 p_72 p_204 p_220 p_192 p_208 ntidX : ℤ}
  {e_input_mLSE_partial : List ℤ → ExtReal ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_numSplits : List ℤ → ℤ}
  {cut_83 : ℤ → ℤ → ℤ}
  {cut_85 : ℤ → ℤ → ℤ}
  {cut_28 : ℤ → ℤ → ℤ}
  (H : CertHyps p_68 ctaidZ tid ctaidX p_8 ctaidY p_20 p_16 nctaidX p_224 nctaidY nctaidZ p_228 p_64 p_12 p_72 p_204 p_220 p_192 p_208 ntidX e_input_mLSE_partial e_sz_B e_sz_seqlen_q e_sz_H e_sz_numSplits cut_83 cut_85 cut_28)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (32 : ℤ)) :
    (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_68) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (32 : ℤ)) :
    (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_8) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_68) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (min ((32 : ℤ)) (p_68))) :
    (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_8) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (32 : ℤ)) (hg_0 : (j_0 < p_68)) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a masked reduction cut at its bound" [Finset.sum_filter, Finset.sup_filter: ⨁_{j ∈ s} (P j ? f j : e) = ⨁_{j ∈ s.filter P} f j] -/
private lemma obl_rule_7 :
    (p_68 ≤ (32 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (min ((32 : ℤ)) (p_68))) (hg_0 : (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_1 => (e_input_mLSE_partial [ctaidZ, j_1, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (min ((32 : ℤ)) (p_68))) (hg_0 : ¬ (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_1 => (e_input_mLSE_partial [ctaidZ, j_1, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (32 : ℤ)) (hg_0 : (j_0 < p_68)) (hg_1 : ¬ (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_1 => (e_input_mLSE_partial [ctaidZ, j_1, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a masked reduction cut at its bound" [Finset.sum_filter, Finset.sup_filter: ⨁_{j ∈ s} (P j ? f j : e) = ⨁_{j ∈ s.filter P} f j] -/
private lemma obl_rule_11 (hg_0 : ¬ (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    (p_68 ≤ (32 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_68) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_68) (hg_0 : (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_1 => (e_input_mLSE_partial [ctaidZ, j_1, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_68) (hg_0 : ¬ (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_1 => (e_input_mLSE_partial [ctaidZ, j_1, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (8 : ℤ))) := by
  recon_cert_int

/-- Decision (spec): branch condition is true -/
private lemma obl_decide_15 :
    ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) := by
  have hb0 := H.h_inView_0
  have hb1 := H.h_inView_1
  have hsq : toSigned .w32 (p_8 % 4294967296) = e_sz_seqlen_q [ctaidZ] :=
    H.h_pre_2 ctaidZ (Finset.mem_Ico.mpr ⟨hb0, hb1⟩)
  have hnx : nctaidX = toSigned .w32 (p_224 % 4294967296) := by
    have h := H.h_pre_4 0 (by simp)
    simpa using h
  have hp224 := H.h_pre_5
  have hp16 := H.h_pre_7
  have hcx := H.h_ctaidX_lt_nctaidX
  have ht0 := H.htid_lo
  have ht1 := H.htid_hi
  rw [hsq, hp16] at hp224
  exact ⟨⟨hb0, hb1⟩, by omega⟩

/-- Rule (spec): "a spec element pre ties to a term at every index of a range, at an index within it" [pre's fact ∀ b < hi, n[b] = e(b) at b = i: 0 ≤ i < hi → n[i] = e(i)] -/
private lemma obl_rule_16 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < ((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) :
    (((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_19 :
    (((toSigned .w32 (((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8)) := by
  have hlt := (obl_decide_15 H).2
  have hsq : toSigned .w32 (p_8 % 4294967296) = e_sz_seqlen_q [ctaidZ] :=
    H.h_pre_2 ctaidZ (Finset.mem_Ico.mpr ⟨H.h_inView_0, H.h_inView_1⟩)
  have hsq_nn := H.h_e_sz_seqlen_q_nonneg [ctaidZ]
  have hp8_eq : toSigned .w32 (p_8 % 4294967296) = p_8 := by
    have h0 := H.h_p_8_lo; have h1 := H.h_p_8_hi
    simp only [toSigned, Width.bits] at hsq ⊢; split_ifs at hsq ⊢ <;> omega
  rw [hp8_eq]
  have hsq_pos : 0 < p_8 := by
    have hcx0 := H.h_ctaidX_lo; have ht0 := H.htid_lo; have ht1 := H.htid_hi
    omega
  set num := tid / 32 % 18446744073709551616 % 8 + ctaidX * 8
  have hnum0 : 0 ≤ num := by have := H.h_ctaidX_lo; have := H.htid_lo; omega
  have hnum_lt : num < p_8 * 16 := by omega
  have hq0 : 0 ≤ num / p_8 := Int.ediv_nonneg hnum0 (le_of_lt hsq_pos)
  have hq16 : num / p_8 < 16 := (Int.ediv_lt_iff_lt_mul hsq_pos).mpr (by linarith)
  simp only [toSigned, Width.bits]
  rw [Int.emod_eq_of_lt hq0 (by omega)]
  split_ifs <;> omega

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_20 :
    (((toSigned .w32 (((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)) := by
  have hlt := (obl_decide_15 H).2
  have hsq : toSigned .w32 (p_8 % 4294967296) = e_sz_seqlen_q [ctaidZ] :=
    H.h_pre_2 ctaidZ (Finset.mem_Ico.mpr ⟨H.h_inView_0, H.h_inView_1⟩)
  have hsq_nn := H.h_e_sz_seqlen_q_nonneg [ctaidZ]
  have hp8_eq : toSigned .w32 (p_8 % 4294967296) = p_8 := by
    have h0 := H.h_p_8_lo; have h1 := H.h_p_8_hi
    simp only [toSigned, Width.bits] at hsq ⊢; split_ifs at hsq ⊢ <;> omega
  have hp8_lt : p_8 < 2147483648 := by
    have h16 := H.h_pre_16; rw [hp8_eq, H.h_pre_7] at h16; omega
  rw [hp8_eq]
  have hsq_pos : 0 < p_8 := by
    have hcx0 := H.h_ctaidX_lo; have ht0 := H.htid_lo; have ht1 := H.htid_hi
    omega
  set num := tid / 32 % 18446744073709551616 % 8 + ctaidX * 8
  have hr0 : 0 ≤ num % p_8 := Int.emod_nonneg _ (ne_of_gt hsq_pos)
  have hr1 : num % p_8 < p_8 := Int.emod_lt_of_pos _ hsq_pos
  simp only [toSigned, Width.bits]
  rw [Int.emod_eq_of_lt hr0 (by omega)]
  split_ifs <;> omega

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_21 :
    (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (min ((32 : ℤ)) (p_68))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (32 : ℤ)) :
    (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_68) := by
  recon_rule_step [obl_rule_2 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (32 : ℤ)) :
    (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_8) := by
  recon_rule_step [obl_rule_3 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (32 : ℤ)) :
    ((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / p_8) = (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8)) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (32 : ℤ)) :
    ((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % p_8) = (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_68) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (min ((32 : ℤ)) (p_68))) :
    (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = p_8) := by
  recon_rule_step [obl_rule_5 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (min ((32 : ℤ)) (p_68))) :
    ((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / p_8) = (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8)) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (min ((32 : ℤ)) (p_68))) :
    ((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % p_8) = (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (32 : ℤ)) (hg_0 : (j_0 < p_68)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_6 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a masked reduction cut at its bound" [Finset.sum_filter, Finset.sup_filter: ⨁_{j ∈ s} (P j ? f j : e) = ⨁_{j ∈ s.filter P} f j] -/
private lemma rule_step_9 :
    (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ))) = ((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))) := by
  have hle : p_68 ≤ 32 := obl_rule_7 H
  set g : ℤ → ExtReal ℝ := fun j_0 =>
    e_input_mLSE_partial [ctaidZ, j_0, (tid / 32 % 18446744073709551616 + ctaidX * 8) / p_8,
      (tid / 32 % 18446744073709551616 + ctaidX * 8) % p_8]
  apply le_antisymm
  · apply Finset.sup_le; intro j hj
    by_cases hlt : j < p_68
    · simp only [hlt, ↓reduceIte]
      exact Finset.le_sup (f := g) (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hlt⟩)
    · simp only [hlt, ↓reduceIte]; exact bot_le
  · apply Finset.sup_le; intro j hj
    have ⟨hj0, hj1⟩ := Finset.mem_Ico.mp hj
    have hmem : j ∈ Finset.Ico (0 : ℤ) 32 := Finset.mem_Ico.mpr ⟨hj0, lt_of_lt_of_le hj1 hle⟩
    have h := Finset.le_sup (f := fun j_0 => if j_0 < p_68 then g j_0 else ⊥) hmem
    simpa [hj1] using h

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (min ((32 : ℤ)) (p_68))) (hg_0 : (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_1 => (e_input_mLSE_partial [ctaidZ, j_1, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_8 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (min ((32 : ℤ)) (p_68))) (hg_0 : ¬ (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_1 => (e_input_mLSE_partial [ctaidZ, j_1, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_9 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (32 : ℤ)) (hg_0 : (j_0 < p_68)) (hg_1 : ¬ (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_1 => (e_input_mLSE_partial [ctaidZ, j_1, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_10 H j_0 h_j_0_lo h_j_0_hi hg_0 hg_1]

/-- CondRule (kernel): "a masked reduction cut at its bound" [Finset.sum_filter, Finset.sup_filter: ⨁_{j ∈ s} (P j ? f j : e) = ⨁_{j ∈ s.filter P} f j] -/
private lemma rule_step_13 (hg_0 : ¬ (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ))) = ((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))) :=
  rule_step_9 H

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_68) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_12 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_68) (hg_0 : (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_1 => (e_input_mLSE_partial [ctaidZ, j_1, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_68) (hg_0 : ¬ (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_1 => (e_input_mLSE_partial [ctaidZ, j_1, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_14 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (spec): "a spec element pre ties to a term at every index of a range, at an index within it" [pre's fact ∀ b < hi, n[b] = e(b) at b = i: 0 ≤ i < hi → n[i] = e(i)] -/
private lemma rule_step_19 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < ((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) :
    ((e_sz_seqlen_q [ctaidZ]) = ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_16 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < ((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) :
    ((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) = (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_21 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < ((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) :
    ((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ)))) = (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (extAdd ((SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((32 : ℤ)), (extExp ((extSub ((if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))) ((if (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_1 => (if (j_1 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_1, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal ((((0 : ℤ)) : ℝ))) else ((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_1 => (if (j_1 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_1, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ)))))))))))))) (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))))) =
    (extAdd (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ)))) ((SymValue.ofReal ((if (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))) = (⊥ : ExtReal ℝ)) then (Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) ((toSigned .w32 ((p_68) % (4294967296 : ℤ)))))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))])))))) else (Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) ((toSigned .w32 ((p_68) % (4294967296 : ℤ)))))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))])))) / (extExp (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))))))))))))) := by
  have htid8 : ((tid / 32) % 18446744073709551616) % 8 = (tid / 32) % 18446744073709551616 := by
    have := H.htid_lo; have := H.htid_hi; omega
  simp only [htid8]
  set p68s := toSigned .w32 (p_68 % 4294967296)
  set f : ℤ → ExtReal ℝ := fun j =>
    e_input_mLSE_partial [ctaidZ, j,
      (ctaidX * 8 + tid / 32 % 18446744073709551616) / toSigned .w32 (p_8 % 4294967296),
      (ctaidX * 8 + tid / 32 % 18446744073709551616) % toSigned .w32 (p_8 % 4294967296)]
  set M : ExtReal ℝ := (Finset.Ico 0 32).sup fun j => if j < p68s then f j else ⊥
  rw [extAdd_comm]
  have hsum_cut : ∀ g : ℤ → ℝ,
      (∑ j ∈ Finset.Ico (0 : ℤ) 32, if j < p68s then g j else 0) =
      ∑ j ∈ Finset.Ico (0 : ℤ) (min 32 p68s), g j := by
    intro g
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff]; tauto
  by_cases hbot : M = ⊥
  · simp only [hbot, extAdd_bot_left]
  · have hM_ne_top : M ≠ ⊤ := finset_sup_ne_top_of_forall _ _ fun j _ => by
      split_ifs
      · exact H.h_e_input_mLSE_partial_ne_top _
      · exact bot_ne_top
    rcases extReal_cases_ne_top hM_ne_top with h | ⟨m, hm⟩
    · exact absurd h hbot
    · simp only [hm, SymValue.ofReal_ne_bot, ↓reduceIte, extExp_ofReal]
      apply congrArg (extAdd (SymValue.ofReal m))
      apply congrArg SymValue.ofReal
      apply congrArg Real.log
      rw [Finset.sum_div, ← hsum_cut (fun j => extExp (f j) / Real.exp m)]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · exact extExp_extSub_ofReal (H.h_e_input_mLSE_partial_ne_top _) m
      · simp

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (extAdd (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ)))) ((SymValue.ofReal ((if (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))) = (⊥ : ExtReal ℝ)) then (Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) ((toSigned .w32 ((p_68) % (4294967296 : ℤ)))))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))])))))) else (Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) ((toSigned .w32 ((p_68) % (4294967296 : ℤ)))))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))])))) / (extExp (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))))))))))))) =
    (extAdd (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ)))) ((SymValue.ofReal ((if (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ))) = (⊥ : ExtReal ℝ)) then (Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))) else (Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ))))))))))))) := by
  have hp68 : toSigned .w32 (p_68 % 4294967296) = p_68 := by
    have hns := H.h_pre_3 ctaidZ (Finset.mem_Ico.mpr ⟨H.h_inView_0, H.h_inView_1⟩)
    have hnn := H.h_e_sz_numSplits_nonneg [ctaidZ]
    have h0 := H.h_p_68_lo; have h1 := H.h_p_68_hi
    simp only [toSigned, Width.bits] at hns ⊢; split_ifs at hns ⊢ <;> omega
  have hp8 : toSigned .w32 (p_8 % 4294967296) = p_8 := by
    have hsq := H.h_pre_2 ctaidZ (Finset.mem_Ico.mpr ⟨H.h_inView_0, H.h_inView_1⟩)
    have hnn := H.h_e_sz_seqlen_q_nonneg [ctaidZ]
    have h0 := H.h_p_8_lo; have h1 := H.h_p_8_hi
    simp only [toSigned, Width.bits] at hsq ⊢; split_ifs at hsq ⊢ <;> omega
  have htid8 : ((tid / 32) % 18446744073709551616) % 8 = (tid / 32) % 18446744073709551616 := by
    have := H.htid_lo; have := H.htid_hi; omega
  have hadd : ctaidX * 8 + tid / 32 % 18446744073709551616 = tid / 32 % 18446744073709551616 + ctaidX * 8 :=
    add_comm _ _
  simp only [hp68, hp8, htid8, hadd]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (extAdd (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ)))) ((SymValue.ofReal ((if (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ))) = (⊥ : ExtReal ℝ)) then (Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))) else (Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ))))))))))))) =
    (extAdd (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ)))) ((SymValue.ofReal ((if (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ))) = (⊥ : ExtReal ℝ)) then (Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))) else (Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ))))))))))))) := by
  have htid8 : ((tid / 32) % 18446744073709551616) % 8 = (tid / 32) % 18446744073709551616 := by
    have := H.htid_lo; have := H.htid_hi; omega
  simp only [htid8]

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (extAdd (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ)))) ((SymValue.ofReal ((if (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ))) = (⊥ : ExtReal ℝ)) then (Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))) else (Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < p_68) then (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) else (⊥ : ExtReal ℝ))))))))))))) =
    (extAdd (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))) ((SymValue.ofReal ((if (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ)) then (Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))) else (Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))))) := by
  have htid8 : ((tid / 32) % 18446744073709551616) % 8 = (tid / 32) % 18446744073709551616 := by
    have := H.htid_lo; have := H.htid_hi; omega
  simp only [htid8, rule_step_9 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (extAdd (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))) ((SymValue.ofReal ((if (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ)) then (Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))) else (Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))))) =
    (if (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ)) then (extAdd (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))) ((SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) else (extAdd ((SymValue.ofReal ((Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))))) := by
  have htid8 : ((tid / 32) % 18446744073709551616) % 8 = (tid / 32) % 18446744073709551616 := by
    have := H.htid_lo; have := H.htid_hi; omega
  simp only [htid8]
  split_ifs
  · rfl
  · exact extAdd_comm _ _

/-- Kernel stage 5: `norm.r0.a.rules1` -/
private lemma stage_k_5 :
    (if (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ)) then (extAdd (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))) ((SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) else (extAdd ((SymValue.ofReal ((Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))))) =
    (if (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ)) then (extAdd (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))) ((SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) else (extAdd ((SymValue.ofReal ((Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))))) := by
  have htid8 : ((tid / 32) % 18446744073709551616) % 8 = (tid / 32) % 18446744073709551616 := by
    have := H.htid_lo; have := H.htid_hi; omega
  simp only [htid8]

/-- Kernel stage 6: `norm.r0.a.normal1` -/
private lemma stage_k_6 :
    (if (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ)) then (extAdd (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))) ((SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) else (extAdd ((SymValue.ofReal ((Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))))) =
    (if (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ)) then (extAdd (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))) ((SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) else (extAdd ((SymValue.ofReal ((Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))))) := by
  have htid8 : ((tid / 32) % 18446744073709551616) % 8 = (tid / 32) % 18446744073709551616 := by
    have := H.htid_lo; have := H.htid_hi; omega
  simp only [htid8]

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (extAdd ((SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((32 : ℤ)), (extExp ((extSub ((if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))) ((if (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_1 => (if (j_1 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_1, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal ((((0 : ℤ)) : ℝ))) else ((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_1 => (if (j_1 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_1, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ)))))))))))))) (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))))) =
    (if (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ)) then (extAdd (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))) ((SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) else (extAdd ((SymValue.ofReal ((Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])) = (⊥ : ExtReal ℝ)) then (extAdd (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))) ((SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) else (extAdd ((SymValue.ofReal ((Real.log (((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))) / (extExp (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))))) (((Finset.Ico ((0 : ℤ)) (p_68)).sup fun j_0 => (e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]))))) =
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))) else (⊥ : ExtReal ℝ)) := by
  have hmin : min (32 : ℤ) p_68 = p_68 := min_eq_right (obl_rule_7 H)
  simp only [hmin]
  exact extLogSumExp_shift_eq _ fun _ _ => H.h_e_input_mLSE_partial_ne_top _

/-- Spec stage 0: `specPrep` -/
private lemma stage_s_0 :
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (if (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ))) then (extExp ((if ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal ((((0 : ℤ)) : ℝ))) else (e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))) else (((0 : ℤ)) : ℝ))))))) else (⊥ : ExtReal ℝ)) =
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (if (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ))) then (extExp ((if ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal ((((0 : ℤ)) : ℝ))) else (e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))) else (((0 : ℤ)) : ℝ))))))) else (⊥ : ExtReal ℝ)) := by
  have hH : e_sz_H = 16 := H.h_pre_1.symm.trans H.h_pre_7
  simp only [hH]

/-- Spec stage 1: `spec.initNorm` -/
private lemma stage_s_1 :
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (if (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ))) then (extExp ((if ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal ((((0 : ℤ)) : ℝ))) else (e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))) else (((0 : ℤ)) : ℝ))))))) else (⊥ : ExtReal ℝ)) =
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (256 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (256 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))))))) else (⊥ : ExtReal ℝ)) := by
  have htid256 : tid % 256 = tid := Int.emod_eq_of_lt H.htid_lo H.htid_hi
  have hterm : ∀ x : ExtReal ℝ,
      (if ¬ x = ⊥ then extExp (if x = ⊥ then SymValue.ofReal ((0 : ℤ) : ℝ) else x) else ((0 : ℤ) : ℝ)) = extExp x := by
    intro x; by_cases hx : x = ⊥ <;> simp [hx]
  simp only [htid256, hterm]

/-- Spec stage 2: `spec.decide` -/
private lemma stage_s_2 :
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (256 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * (16 : ℤ)))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (((tid) % (256 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))))))) else (⊥ : ExtReal ℝ)) =
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ]))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ]))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ]))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ]))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))))))) else (⊥ : ExtReal ℝ)) := by
  simp only [obl_decide_15 H, true_and, ↓reduceIte]

/-- Spec stage 3: `norm.r0.a.rules_cf` -/
private lemma stage_s_3 :
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ]))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ]))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ]))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ]))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))))))) else (⊥ : ExtReal ℝ)) =
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))))))) else (⊥ : ExtReal ℝ)) := by
  have hsq : e_sz_seqlen_q [ctaidZ] = toSigned .w32 (p_8 % 4294967296) :=
    (H.h_pre_2 ctaidZ (Finset.mem_Ico.mpr ⟨H.h_inView_0, H.h_inView_1⟩)).symm
  have htid8 : ((tid / 32) % 18446744073709551616) % 8 = (tid / 32) % 18446744073709551616 := by
    have := H.htid_lo; have := H.htid_hi; omega
  have hadd : ctaidX * 8 + tid / 32 % 18446744073709551616 = tid / 32 % 18446744073709551616 + ctaidX * 8 :=
    add_comm _ _
  simp only [hsq, htid8, hadd]

/-- Spec stage 4: `norm.r0.a.normal_cf` -/
private lemma stage_s_4 :
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (ctaidX * (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))))))) else (⊥ : ExtReal ℝ)) =
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))))))) else (⊥ : ExtReal ℝ)) := by
  have htid8 : ((tid / 32) % 18446744073709551616) % 8 = (tid / 32) % 18446744073709551616 := by
    have := H.htid_lo; have := H.htid_hi; omega
  simp only [htid8]

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))))))) else (⊥ : ExtReal ℝ)) =
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))) else (⊥ : ExtReal ℝ)) := by
  recon_apply_align [obl_align_19 H, obl_align_20 H]

/-- Spec stage 6: `align` -/
private lemma stage_s_6 :
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))) else (⊥ : ExtReal ℝ)) =
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))) else (⊥ : ExtReal ℝ)) := by
  recon_apply_align [obl_align_21 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((min ((32 : ℤ)) (p_68))), (extExp ((e_input_mLSE_partial [ctaidZ, j_0, (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) / p_8), (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + (ctaidX * (8 : ℤ))) % p_8)])))))))) else (⊥ : ExtReal ℝ)) =
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (if (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ))) then (extExp ((if ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal ((((0 : ℤ)) : ℝ))) else (e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))) else (((0 : ℤ)) : ℝ))))))) else (⊥ : ExtReal ℝ)) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans ((stage_s_5 H).trans (stage_s_6 H))))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (extAdd ((SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((32 : ℤ)), (extExp ((extSub ((if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))) ((if (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_1 => (if (j_1 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_1, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal ((((0 : ℤ)) : ℝ))) else ((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_1 => (if (j_1 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_1, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ)))))))))))))) (((Finset.Ico ((0 : ℤ)) ((32 : ℤ))).sup fun j_0 => (if (j_0 < (toSigned .w32 ((p_68) % (4294967296 : ℤ)))) then (e_input_mLSE_partial [ctaidZ, j_0, (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) / (toSigned .w32 ((p_8) % (4294967296 : ℤ)))), (((ctaidX * (8 : ℤ)) + (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (toSigned .w32 ((p_8) % (4294967296 : ℤ))))]) else (⊥ : ExtReal ℝ))))) =
    (if (∃ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)))) then (SymValue.ofReal ((Real.log ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w32 ((p_68) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (if (¬ ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ))) then (extExp ((if ((e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal ((((0 : ℤ)) : ℝ))) else (e_input_mLSE_partial [ctaidZ, j_0, ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) / (e_sz_seqlen_q [ctaidZ])) else (cut_83 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((if ((((0 : ℤ) ≤ ctaidZ) ∧ (ctaidZ < e_sz_B)) ∧ (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) < ((e_sz_seqlen_q [ctaidZ]) * e_sz_H))) then (((ctaidX * (8 : ℤ)) + (((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (e_sz_seqlen_q [ctaidZ])) else (cut_85 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) (tid)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))])))) else (((0 : ℤ)) : ℝ))))))) else (⊥ : ExtReal ℝ)) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 68 (PtxSem.Semantics.Width.w32))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n5 : SymTerm := SymTerm.const (5)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n4 n5
  let n7 : SymTerm := SymTerm.const (7)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n10 : SymTerm := SymTerm.const (8)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n9 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n11
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n15 n0
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n3 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n18
  let n20 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mLSE_partial" (PtxSem.Symbolic.SpecElemTy.extReal)) n19
  let n21 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.rmax) 0) n0 n1 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.negInf)) n0
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n21 n22
  let n24 : SymTerm := SymTerm.const (32)
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n24 n1
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n20
  let n27 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n25 n26
  let n28 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n27
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.add)) n21 n28
  let n30 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n21
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n27 n30
  let n32 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n31
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.add)) n32 n21
  let n34 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n23 n29 n33
  n34

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (32)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 68 (PtxSem.Semantics.Width.w32))
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n1 n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (5)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (7)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n12 : SymTerm := SymTerm.const (8)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n11 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n10 n13
  let n15 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n14 n15
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n0
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n16 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n5 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mLSE_partial" (PtxSem.Symbolic.SpecElemTy.extReal)) n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.negInf)) n0
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n22 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n24
  let n26 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.or) 0) n0 n3 n25
  let n27 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n22
  let n28 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n3 n27
  let n29 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n28
  let n30 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n26 n29 n23
  n30

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_co.d99da0a181.Functional.Write0_Site198
