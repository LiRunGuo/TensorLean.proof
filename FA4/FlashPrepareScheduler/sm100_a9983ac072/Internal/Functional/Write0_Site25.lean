import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 3 write 0 (site 25): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 10, lifted cells: 0
- Kernel steps: 1, Spec steps: 0, Join steps: 0
- Replay plan: 0 obligations, 0 condRules, 0 kernel stages, 0 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.sm100_a9983ac072.Functional.Write0_Site25
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ntidX : ℤ) : Prop where
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (1024 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : tid % (1024 : ℤ) = (0 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_guard_0 : (¬ (tid ≠ (0 : ℤ)))
  h_pre_0 : (ntidX = (1024 : ℤ))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ntidX : ℤ}
  (H : CertHyps tid ntidX)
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
    (0 : ℤ) := rfl

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (0 : ℤ) =
    (0 : ℤ) :=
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

end FA_4.kernel_cutlass_kernel_flash_attncuteprepare_sche.sm100_a9983ac072.Functional.Write0_Site25
