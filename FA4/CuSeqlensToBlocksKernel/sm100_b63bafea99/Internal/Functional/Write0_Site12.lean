import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 0 (site 12): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 10, lifted cells: 0
- Kernel steps: 1, Spec steps: 4, Join steps: 0
- Replay plan: 0 obligations, 0 condRules, 0 kernel stages, 0 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_b63bafea99.Functional.Write0_Site12
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (given_input_mVirtualBatchIdx tid p_8 p_16 given_input_mNumSplits ntidX p_0 : ℤ)
    (e_sz_B : ℤ)
    (e_sz_m : ℤ)
    (e_input_seqlen : List ℤ → ℤ)
    (e_input_mVirtualBatchIdx : List ℤ → ℤ)
    (e_sz_tile : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_m_nonneg : (0 : ℤ) ≤ e_sz_m
  h_e_input_seqlen_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_seqlen xs
  h_e_sz_tile_nonneg : (0 : ℤ) ≤ e_sz_tile
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (1024 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : tid % (1024 : ℤ) = (0 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (18446744073709551616 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (18446744073709551616 : ℤ)
  h_guard_0 : (¬ (tid ≠ (0 : ℤ)))
  h_inView_0 : ((0 : ℤ) < (e_sz_B + (1 : ℤ)))
  h_pre_0 : ((0 : ℤ) < e_sz_tile)
  h_pre_1 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (((e_sz_m * (e_input_seqlen [j_0])) + e_sz_tile) ≤ (2147483648 : ℤ)))
  h_pre_2 : ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((max (0 : ℤ) (((e_sz_m * (e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)])) + e_sz_tile) - (1 : ℤ))) / e_sz_tile)) < (2147483648 : ℤ))
  h_pre_3 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ ((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))))))) = (e_input_seqlen [j_0])))))
  h_pre_4 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (¬ (given_input_mNumSplits = 1)))
  h_pre_5 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (¬ (given_input_mVirtualBatchIdx = 1)))
  h_pre_6 : (((toSigned .w32 ((p_8) % (4294967296 : ℤ))) - (1 : ℤ)) = e_sz_B)
  h_pre_7 : ((1 : ℤ) = e_sz_m)
  h_pre_8 : ((128 : ℤ) = e_sz_tile)
  h_pre_9 : (ntidX = (1024 : ℤ))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_B + (1 : ℤ))), (((0 : ℤ) ≤ (p_0 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_0 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_11 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((((0 : ℤ) ≤ (p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + (((j_0 + (1 : ℤ)) * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_16 + ((j_0 * (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {given_input_mVirtualBatchIdx tid p_8 p_16 given_input_mNumSplits ntidX p_0 : ℤ}
  {e_sz_B : ℤ}
  {e_sz_m : ℤ}
  {e_input_seqlen : List ℤ → ℤ}
  {e_input_mVirtualBatchIdx : List ℤ → ℤ}
  {e_sz_tile : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  (H : CertHyps given_input_mVirtualBatchIdx tid p_8 p_16 given_input_mNumSplits ntidX p_0 e_sz_B e_sz_m e_input_seqlen e_input_mVirtualBatchIdx e_sz_tile mem_32 memReal_32)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`). -/
theorem milestone_kl_eq_normK :
    (0 : ℤ) =
    (0 : ℤ) := rfl

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (0 : ℤ) =
    (0 : ℤ) := by
  rfl

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    (0 : ℤ) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < (0 : ℤ)) then ((max (0 : ℤ) (((e_sz_m * (e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)])) + e_sz_tile) - (1 : ℤ))) / e_sz_tile) else (0 : ℤ))) := by
  symm
  apply Finset.sum_eq_zero
  intro j_0 hj
  simp only [Finset.mem_Ico] at hj
  rw [ite_eq_right (fun h => by omega)]

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (0 : ℤ) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (j_0 < (0 : ℤ)) then ((max (0 : ℤ) (((e_sz_m * (e_input_seqlen [(if (given_input_mVirtualBatchIdx = 1) then (e_input_mVirtualBatchIdx [j_0]) else j_0)])) + e_sz_tile) - (1 : ℤ))) / e_sz_tile) else (0 : ℤ))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  n0

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  n0

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_4.kernel_cutlass_kernel_flash_attncutecu_blocks_ke.sm100_b63bafea99.Functional.Write0_Site12
