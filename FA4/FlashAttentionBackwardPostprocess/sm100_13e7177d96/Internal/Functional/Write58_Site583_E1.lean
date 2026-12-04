import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 58 (site 583): by rewriting` (element 1)
- Outcome: `equalBy`, CTA bits: 7, lifted cells: 1
- Kernel steps: 22, Spec steps: 9, Join steps: 0
- Replay plan: 5 obligations, 6 condRules, 3 kernel stages, 6 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_13e7177d96.Functional.Write58_Site583_E1
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidZ ctaidY ctaidX tid p_52 p_60 p_0 p_24 p_32 p_16 given_input_sink_tensors p_48 p_56 nctaidX nctaidY nctaidZ ntidX : ℤ)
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
  htid_hi : tid < (128 : ℤ)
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
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (18446744073709551616 : ℤ)
  h_p_24_lo : (0 : ℤ) ≤ p_24
  h_p_24_hi : p_24 < (18446744073709551616 : ℤ)
  h_p_32_lo : (0 : ℤ) ≤ p_32
  h_p_32_hi : p_32 < (18446744073709551616 : ℤ)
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
  h_guard_0 : (¬ ((toSigned .w32 ((((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((p_52 - (ctaidX * (128 : ℤ))) % (4294967296 : ℤ))))))
  h_guard_1 : (¬ ((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_60))))
  h_inView_0 : ((0 : ℤ) ≤ ctaidZ)
  h_inView_1 : (ctaidZ < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [ctaidZ]))
  h_inView_4 : ((0 : ℤ) ≤ ctaidY)
  h_inView_5 : (ctaidY < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_pre_0 : ((Int.tmod (e_sz_D) ((8 : ℤ))) = (0 : ℤ))
  h_pre_1 : (e_sz_D ≤ (128 : ℤ))
  h_pre_2 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = ((((((toSigned .w32 ((p_52) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)) * (128 : ℤ)) * (128 : ℤ)))
  h_pre_3 : ((p_0 % (16 : ℤ)) = (0 : ℤ))
  h_pre_4 : (((toSigned .w64 ((p_24) % (18446744073709551616 : ℤ))) % (4 : ℤ)) = (0 : ℤ))
  h_pre_5 : (((toSigned .w64 ((p_32) % (18446744073709551616 : ℤ))) % (4 : ℤ)) = (0 : ℤ))
  h_pre_6 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))
  h_pre_7 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_H), (¬ (given_input_sink_tensors = 1)))
  h_pre_8 : ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_9 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_10 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_11 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_52) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_56) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_12 : (ntidX = (128 : ℤ))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidZ ctaidY ctaidX tid p_52 p_60 p_0 p_24 p_32 p_16 given_input_sink_tensors p_48 p_56 nctaidX nctaidY nctaidZ ntidX : ℤ}
  {e_input_mdQaccum : List ℤ → ℝ}
  {e_input_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_D : ℤ}
  (H : CertHyps ctaidZ ctaidY ctaidX tid p_52 p_60 p_0 p_24 p_32 p_16 given_input_sink_tensors p_48 p_56 nctaidX nctaidY nctaidZ ntidX e_input_mdQaccum e_input_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_D)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- LiftedCell #0: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_0 :
    (((((((p_0 + (((p_24 * ((ctaidZ) % (4294967296 : ℤ))) + ((p_32 * ((ctaidY) % (4294967296 : ℤ))) + ((ctaidX * (16384 : ℤ)) % (4294967296 : ℤ)))) * (4 : ℤ))) + (((tid) % (8 : ℤ)) * (4096 : ℤ))) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (35588 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((((p_0 + ((ctaidZ * p_24) * (4 : ℤ))) + ((ctaidY * p_32) * (4 : ℤ))) + (ctaidX * (65536 : ℤ))) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + (((tid) % (8 : ℤ)) * (4096 : ℤ))) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + (35588 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_1 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_3 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (8 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_5 :
    (((((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)) = ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_1 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_rule_step [obl_rule_2 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_2 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) = (e_input_mdQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_3 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_6 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_7 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, (((112 : ℤ) + (ctaidX * (128 : ℤ))) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))])) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, (((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_scale) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, (((112 : ℤ) + (ctaidX * (128 : ℤ))) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))])) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans (stage_k_2 H))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  rfl

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_scale) := by
  recon_apply_rules [rule_step_6 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_scale) := by
  recon_apply_rules [rule_step_3 H, rule_step_7 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) := by
  recon_apply_align [obl_align_5 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_mdQaccum [ctaidZ, ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_scale) =
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, (((112 : ℤ) + (ctaidX * (128 : ℤ))) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))])) =
    (e_input_scale * (e_input_mdQaccum [ctaidZ, ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (128)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (112)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (7)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (5)
  let n14 : SymTerm := SymTerm.const (15)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n14
  let n16 : SymTerm := SymTerm.const (8)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n17
  let n19 : SymTerm := SymTerm.const (0)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n18 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mdQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale" (PtxSem.Symbolic.SpecElemTy.real)) n19
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n24 n25
  n26

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (128)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (112)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (7)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (5)
  let n14 : SymTerm := SymTerm.const (15)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n14
  let n16 : SymTerm := SymTerm.const (8)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n17
  let n19 : SymTerm := SymTerm.const (0)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n18 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mdQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale" (PtxSem.Symbolic.SpecElemTy.real)) n19
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n24 n25
  n26

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_13e7177d96.Functional.Write58_Site583_E1
