import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 15 (site 204): by rewriting` (element 1)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 1
- Kernel steps: 24, Spec steps: 9, Join steps: 0
- Replay plan: 7 obligations, 8 condRules, 3 kernel stages, 6 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.«134fddfa6a».Functional.Write15_Site204_E1
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidZ ctaidY ctaidX tid p_52 p_60 p_32 p_24 p_0 p_16 given_input_sink_tensors p_48 p_56 nctaidX nctaidY nctaidZ ntidX : ℤ)
    (e_input_mdQaccum : List ℤ → ℝ)
    (e_input_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_D : ℤ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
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
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_32_lo : (0 : ℤ) ≤ p_32
  h_p_32_hi : p_32 < (18446744073709551616 : ℤ)
  h_p_24_lo : (0 : ℤ) ≤ p_24
  h_p_24_hi : p_24 < (18446744073709551616 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_guard_0 : (¬ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 ((((ctaidX * (-80 : ℤ)) + p_52) % (4294967296 : ℤ))))))
  h_guard_1 : (¬ ((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_60))))
  h_inView_0 : ((0 : ℤ) ≤ ctaidZ)
  h_inView_1 : (ctaidZ < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((((BitVec.ofNat 64 ((((ctaidX * (80 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((((BitVec.ofNat 64 ((((ctaidX * (80 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [ctaidZ]))
  h_inView_4 : ((0 : ℤ) ≤ ctaidY)
  h_inView_5 : (ctaidY < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_pre_0 : ((Int.tmod (e_sz_D) ((8 : ℤ))) = (0 : ℤ))
  h_pre_1 : (e_sz_D ≤ (128 : ℤ))
  h_pre_2 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = ((((((toSigned .w32 ((p_52) % (4294967296 : ℤ))) + (80 : ℤ)) - (1 : ℤ)) / (80 : ℤ)) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_3 : ((p_0 % (16 : ℤ)) = (0 : ℤ))
  h_pre_4 : (((toSigned .w64 ((p_24) % (18446744073709551616 : ℤ))) % (4 : ℤ)) = (0 : ℤ))
  h_pre_5 : (((toSigned .w64 ((p_32) % (18446744073709551616 : ℤ))) % (4 : ℤ)) = (0 : ℤ))
  h_pre_6 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))
  h_pre_7 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_H), (¬ (given_input_sink_tensors = 1)))
  h_pre_8 : ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_9 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_10 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_11 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_52) % (4294967296 : ℤ))) + (80 : ℤ)) - (1 : ℤ)) / (80 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_56) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_12 : (ntidX = (256 : ℤ))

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

private lemma bitvec64_or_mul80_mod16 {ctaidX tid : ℤ}
    (hc0 : 0 ≤ ctaidX) (hc1 : ctaidX < 2147483648) (ht0 : 0 ≤ tid) (ht1 : tid < 256) :
    (((BitVec.ofNat 64 ((((ctaidX * (80 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) |||
      (BitVec.ofNat 64 (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ) =
    (ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) := by
  have hm1 : (ctaidX * 80) % 18446744073709551616 = ctaidX * 80 := Int.emod_eq_of_lt (by omega) (by omega)
  have hm2 : (tid / 16) % 18446744073709551616 = tid / 16 := Int.emod_eq_of_lt (by omega) (by omega)
  have hm3 : (tid / 16) % 16 = tid / 16 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hm1, hm1, hm2, hm3, hm2]
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : (ctaidX * 80).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (tid / 16).toNat < 2 ^ 64)]
  have hmul : (ctaidX * 80).toNat = (ctaidX.toNat * 5) * 2 ^ 4 := by omega
  rw [hmul, nat_mul_two_pow_or (ctaidX.toNat * 5) (tid / 16).toNat 4 (by omega)]
  omega

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidZ ctaidY ctaidX tid p_52 p_60 p_32 p_24 p_0 p_16 given_input_sink_tensors p_48 p_56 nctaidX nctaidY nctaidZ ntidX : ℤ}
  {e_input_mdQaccum : List ℤ → ℝ}
  {e_input_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_D : ℤ}
  (H : CertHyps ctaidZ ctaidY ctaidX tid p_52 p_60 p_32 p_24 p_0 p_16 given_input_sink_tensors p_48 p_56 nctaidX nctaidY nctaidZ ntidX e_input_mdQaccum e_input_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_D)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- LiftedCell #0: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_0 :
    (((((((((((((ctaidX * (40960 : ℤ)) + (((4 : ℤ) * ctaidY) * p_32)) + (((4 : ℤ) * p_24) * ctaidZ)) + p_0) + (((tid) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (512 : ℤ))) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (20480 : ℤ))) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (2048 : ℤ))) + (12736 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((((((((p_0 + ((ctaidZ * p_24) * (4 : ℤ))) + ((ctaidY * p_32) * (4 : ℤ))) + (ctaidX * (40960 : ℤ))) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (20480 : ℤ))) + ((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (2048 : ℤ))) + ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (512 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + (((tid) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + (12736 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_1 :
    ((((((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_5 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_7 :
    (((((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    ((((((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_1 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_2 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_3 :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_4 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, (((((ctaidX * (80 : ℤ)) + ((((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ))) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (48 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) = (e_input_mdQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_5 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_8 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_9 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, (((((48 : ℤ) + (ctaidX * (80 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ))) + ((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))), ((((7 : ℤ) + ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + (((tid) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))])) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, (((((ctaidX * (80 : ℤ)) + (((((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (48 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, (((((ctaidX * (80 : ℤ)) + (((((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (48 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_scale) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, (((((48 : ℤ) + (ctaidX * (80 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ))) + ((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))), ((((7 : ℤ) + ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + (((tid) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))])) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans (stage_k_2 H))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  rfl

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (80 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ)), ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  rw [bitvec64_or_mul80_mod16 H.h_ctaidX_lo H.h_ctaidX_hi H.htid_lo H.htid_hi]
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_scale) := by
  recon_apply_rules [rule_step_8 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_scale) := by
  recon_apply_rules [rule_step_5 H, rule_step_9 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (48 : ℤ)) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  recon_apply_align [obl_align_7 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (80 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ)), ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, (((((48 : ℤ) + (ctaidX * (80 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ))) + ((((tid) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))), ((((7 : ℤ) + ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + (((tid) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))])) =
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (80 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ)), ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (7)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mdQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (7)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mdQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.«134fddfa6a».Functional.Write15_Site204_E1
