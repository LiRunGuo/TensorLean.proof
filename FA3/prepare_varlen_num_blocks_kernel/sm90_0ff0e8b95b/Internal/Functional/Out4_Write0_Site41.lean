import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 4 write 0 (site 41): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 5, lifted cells: 0
- Kernel steps: 1, Spec steps: 0, Join steps: 0
- Replay plan: 0 obligations, 0 condRules, 0 kernel stages, 0 spec stages -/

namespace FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.Out4_Write0_Site41
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_112 : ℤ) : Prop where
  h_p_112_lo : (0 : ℤ) ≤ p_112
  h_p_112_hi : p_112 < (18446744073709551616 : ℤ)
  h_guard_0 : (¬ ((toSigned .w64 (p_112)) = (0 : ℤ)))
  h_pre_0 : ((0 : ℤ) ≤ (p_112 + (0 : ℤ)))
  h_pre_1 : (((p_112 + (0 : ℤ)) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {p_112 : ℤ}
  (H : CertHyps p_112)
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

end FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.Out4_Write0_Site41
