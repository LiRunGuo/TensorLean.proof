import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 2 write 39 (site 422): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 2, Spec steps: 0, Join steps: 0
- Replay plan: 0 obligations, 0 condRules, 0 kernel stages, 0 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.Functional.Out2_Write39_Site422_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidZ ctaidY tid ctaidX p_8 p_20 p_16 nctaidX nctaidY nctaidZ p_104 p_224 ntidX : ℤ)
    (e_sz_B : ℤ)
    (e_sz_H : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_D : ℤ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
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
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_20_lo : (0 : ℤ) ≤ p_20
  h_p_20_hi : p_20 < (4294967296 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (4294967296 : ℤ)
  h_p_224_lo : (0 : ℤ) ≤ p_224
  h_p_224_hi : p_224 < (4294967296 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_inView_0 : ((0 : ℤ) ≤ ctaidZ)
  h_inView_1 : (ctaidZ < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ctaidY)
  h_inView_3 : (ctaidY < e_sz_H)
  h_inView_4 : ((0 : ℤ) ≤ ((((Int.tdiv ((toSigned .w64 (((((((BitVec.ofNat 32 ((((tid * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((((ctaidX * (16384 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ))))) ((128 : ℤ))) % (18446744073709551616 : ℤ)) + (120 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((((Int.tdiv ((toSigned .w64 (((((((BitVec.ofNat 32 ((((tid * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((((ctaidX * (16384 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ))))) ((128 : ℤ))) % (18446744073709551616 : ℤ)) + (120 : ℤ)) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [ctaidZ]))
  h_inView_6 : ((0 : ℤ) ≤ ((Int.tmod ((toSigned .w64 (((((((BitVec.ofNat 32 ((((tid * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((((ctaidX * (16384 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (15362 : ℤ)) % (18446744073709551616 : ℤ))))) ((128 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : (((Int.tmod ((toSigned .w64 (((((((BitVec.ofNat 32 ((((tid * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((((ctaidX * (16384 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (15362 : ℤ)) % (18446744073709551616 : ℤ))))) ((128 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_pre_0 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))
  h_pre_1 : ((toSigned .w32 ((p_20) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_2 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_3 : ((128 : ℤ) = e_sz_D)
  h_pre_4 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_20) % (4294967296 : ℤ)))))))
  h_pre_5 : ((toSigned .w32 ((p_104) % (4294967296 : ℤ))) = (((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)) * (128 : ℤ)))
  h_pre_6 : ((toSigned .w32 ((p_224) % (4294967296 : ℤ))) = ((((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)) * (128 : ℤ)) * (128 : ℤ)))
  h_pre_7 : (ntidX = (256 : ℤ))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidZ ctaidY tid ctaidX p_8 p_20 p_16 nctaidX nctaidY nctaidZ p_104 p_224 ntidX : ℤ}
  {e_sz_B : ℤ}
  {e_sz_H : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_D : ℤ}
  (H : CertHyps ctaidZ ctaidY tid ctaidX p_8 p_20 p_16 nctaidX nctaidY nctaidZ p_104 p_224 ntidX e_sz_B e_sz_H e_sz_seqlen_q e_sz_D)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`). -/
theorem milestone_kl_eq_normK :
    (((0 : ℤ)) : ℝ) =
    (((0 : ℤ)) : ℝ) := rfl

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (((0 : ℤ)) : ℝ) =
    (((0 : ℤ)) : ℝ) := by
  rfl

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    (((0 : ℤ)) : ℝ) =
    (((0 : ℤ)) : ℝ) := rfl

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (((0 : ℤ)) : ℝ) =
    (((0 : ℤ)) : ℝ) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  n1

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  n1

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.Functional.Out2_Write39_Site422_E0
