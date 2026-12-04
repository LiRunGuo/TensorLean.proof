import Reconstruct.CertTactic

import DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Internal.Functional.Common

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 2 staging 4 writes of site 747 group 5 (site 747): by rewriting` (element 0)
- Outcome: `realQuery`, CTA bits: 8, lifted cells: 0
- Kernel steps: 4, Spec steps: 22, Join steps: 0
- Replay plan: 0 obligations, 0 condRules, 1 kernel stages, 0 spec stages -/

namespace DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Functional.Padding.Site747_G5
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical
open DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Functional.Common

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidX tid copy_700000_0 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_input_a : List ℤ → ℝ)
    (e_input_b : List ℤ → ℝ)
    (e_sz_S : ℤ)
    (e_sz_M : ℤ)
    (e_sz_N : ℤ)
    (e_input_kSplit_cu : List ℤ → ℤ)
    (e_sz_K : ℤ) : Prop where
  h_e_sz_S_nonneg : (0 : ℤ) ≤ e_sz_S
  h_e_sz_M_nonneg : (0 : ℤ) ≤ e_sz_M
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
  h_guard_5 : (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ)) < (2048 : ℤ))
  h_inView_0 : ((0 : ℤ) < e_sz_S)
  h_inView_1 : ((0 : ℤ) ≤ ((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_2 : (((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_M)
  h_inView_3 : ((0 : ℤ) ≤ ((toSigned .w32 ((Int.tmod (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_4 : (((toSigned .w32 ((Int.tmod (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_N)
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
  {e_input_a : List ℤ → ℝ}
  {e_input_b : List ℤ → ℝ}
  {e_sz_S : ℤ}
  {e_sz_M : ℤ}
  {e_sz_N : ℤ}
  {e_input_kSplit_cu : List ℤ → ℤ}
  {e_sz_K : ℤ}
  (H : CertHyps ctaidX tid copy_700000_0 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_input_a e_input_b e_sz_S e_sz_M e_sz_N e_input_kSplit_cu e_sz_K)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (((0 : ℤ)) : ℝ)) =
    (((0 : ℤ)) : ℝ) := by
  simp

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (((0 : ℤ)) : ℝ)) =
    (((0 : ℤ)) : ℝ) :=
  stage_k_0 H

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (((0 : ℤ)) : ℝ) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((48 : ℤ) + ((tid) % (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [(((24 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) := by
  exfalso
  have h4 := H.h_inView_4
  rw [hc_tma_col_747 tid copy_700000_0 H.htid_lo H.htid_hi H.h_copy_700000_0_lo H.h_copy_700000_0_hi] at h4
  have hN := H.h_pre_7
  have hc0 := H.h_copy_700000_0_lo
  omega

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((48 : ℤ) + ((tid) % (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [(((24 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)]) * (e_input_b [((toSigned .w32 ((Int.tmod (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)]))) := by
  exfalso
  have h4 := H.h_inView_4
  rw [hc_tma_col_747 tid copy_700000_0 H.htid_lo H.htid_hi H.h_copy_700000_0_lo H.h_copy_700000_0_hi] at h4
  have hN := H.h_pre_7
  have hc0 := H.h_copy_700000_0_lo
  omega

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (((0 : ℤ)) : ℝ)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)]) * (e_input_b [((toSigned .w32 ((Int.tmod (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)]))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  n1

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (4096)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (6)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (15)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n8
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n4 n9
  let n11 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n10
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n0
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n13
  let n15 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n14
  let n16 : SymTerm := SymTerm.const (24)
  let n17 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n18 : SymTerm := SymTerm.const (3)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n16 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n13
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.b" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n15 n22
  let n24 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n23
  n24

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Functional.Padding.Site747_G5
