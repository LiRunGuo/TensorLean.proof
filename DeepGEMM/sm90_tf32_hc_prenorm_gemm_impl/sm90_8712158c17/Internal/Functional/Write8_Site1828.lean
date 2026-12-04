import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 8 (site 1828): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 19, Spec steps: 3, Join steps: 0
- Replay plan: 1 obligations, 0 condRules, 0 kernel stages, 3 spec stages -/

namespace DeepGEMM.sm90_tf32_hc_prenorm_gemm_impl.«8712158c17».Functional.Write8_Site1828
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidX boxElem tmapDim_320_0 tmapDim_320_1 p_0 nctaidX nctaidY nctaidZ var_PtxSem_Symbolic_Var_tmapBox_320_0 var_PtxSem_Symbolic_Var_tmapBox_320_1 var_PtxSem_Symbolic_Var_tmapSwizzle_320 : ℤ)
    (e_input_a : List ℤ → ℝ)
    (e_input_b : List ℤ → ℝ)
    (e_sz_S : ℤ)
    (e_sz_M : ℤ)
    (e_sz_N : ℤ)
    (e_sz_K : ℤ)
    (e_input_kSplit_cu : List ℤ → ℤ) : Prop where
  h_e_sz_S_nonneg : (0 : ℤ) ≤ e_sz_S
  h_e_sz_M_nonneg : (0 : ℤ) ≤ e_sz_M
  h_e_sz_N_nonneg : (0 : ℤ) ≤ e_sz_N
  h_e_sz_K_nonneg : (0 : ℤ) ≤ e_sz_K
  h_e_input_kSplit_cu_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_kSplit_cu xs
  h_boxElem_lo : (0 : ℤ) ≤ boxElem
  h_boxElem_hi : boxElem < 2048
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_tmapDim_320_0_lo : (1 : ℤ) ≤ tmapDim_320_0
  h_tmapDim_320_0_hi : tmapDim_320_0 ≤ (2147483648 : ℤ)
  h_tmapDim_320_1_lo : (1 : ℤ) ≤ tmapDim_320_1
  h_tmapDim_320_1_hi : tmapDim_320_1 ≤ (2147483648 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_var_PtxSem_Symbolic_Var_tmapBox_320_0_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_320_0
  h_var_PtxSem_Symbolic_Var_tmapBox_320_0_hi : var_PtxSem_Symbolic_Var_tmapBox_320_0 < (18446744073709551616 : ℤ)
  h_var_PtxSem_Symbolic_Var_tmapBox_320_1_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_320_1
  h_var_PtxSem_Symbolic_Var_tmapBox_320_1_hi : var_PtxSem_Symbolic_Var_tmapBox_320_1 < (18446744073709551616 : ℤ)
  h_guard_0 : (((boxElem) % (32 : ℤ)) < tmapDim_320_0)
  h_guard_1 : ((((((ctaidX) / (33554432 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (0 : ℤ))
  h_guard_2 : ((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (ctaidX * (64 : ℤ))) % (4294967296 : ℤ)) < tmapDim_320_1)
  h_inView_0 : ((0 : ℤ) < e_sz_S)
  h_inView_1 : ((0 : ℤ) ≤ ((toSigned .w32 (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (ctaidX * (64 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_2 : (((toSigned .w32 (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (ctaidX * (64 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_M)
  h_inView_3 : ((0 : ℤ) ≤ ((boxElem) % (32 : ℤ)))
  h_inView_4 : (((boxElem) % (32 : ℤ)) < e_sz_N)
  h_pre_0 : ((0 : ℤ) < e_sz_S)
  h_pre_1 : (e_sz_N ≤ (32 : ℤ))
  h_pre_2 : ((e_sz_N % (8 : ℤ)) = (0 : ℤ))
  h_pre_3 : (p_0 = e_sz_M)
  h_pre_4 : ((24 : ℤ) = e_sz_N)
  h_pre_5 : ((4096 : ℤ) = e_sz_K)
  h_pre_6 : ((1 : ℤ) = e_sz_S)
  h_pre_7 : (nctaidX = ((1 : ℤ) * (((p_0 + (64 : ℤ)) - (1 : ℤ)) / (64 : ℤ))))
  h_pre_8 : (nctaidY = (1 : ℤ))
  h_pre_9 : (nctaidZ = (1 : ℤ))
  h_pre_10 : (var_PtxSem_Symbolic_Var_tmapBox_320_0 = (32 : ℤ))
  h_pre_11 : (var_PtxSem_Symbolic_Var_tmapBox_320_1 = (64 : ℤ))
  h_pre_12 : ((if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ)))) = (128 : ℤ))
  h_pre_13 : ((e_sz_M ≤ (0 : ℤ)) ∨ ((32 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_320_0))
  h_pre_14 : ((e_sz_M ≤ (0 : ℤ)) ∨ ((64 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_320_1))
  h_pre_15 : ((e_sz_M ≤ (0 : ℤ)) ∨ ((128 : ℤ) = (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ))))))
  h_pre_16 : ((e_sz_M ≤ (0 : ℤ)) ∨ ((24 : ℤ) = tmapDim_320_0))
  h_pre_17 : ((e_sz_M ≤ (0 : ℤ)) ∨ (e_sz_M = tmapDim_320_1))
  h_pre_18 : ((e_input_kSplit_cu [((0 : ℤ) % (e_sz_S + (1 : ℤ)))]) = (0 : ℤ))
  h_pre_19 : ((e_input_kSplit_cu [e_sz_S]) = e_sz_K)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_S + (1 : ℤ))), ((if ((((j_0 * (64 : ℤ)) + (if (j_0 < (0 : ℤ)) then j_0 else (0 : ℤ))) * (64 : ℤ)) < (4096 : ℤ)) then (((j_0 * (64 : ℤ)) + (if (j_0 < (0 : ℤ)) then j_0 else (0 : ℤ))) * (64 : ℤ)) else (4096 : ℤ)) = (e_input_kSplit_cu [j_0])))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((1 : ℤ) * (((p_0 + (64 : ℤ)) - (1 : ℤ)) / (64 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_22 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((1 : ℤ)), (∀ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), (∀ j_2 ∈ Finset.Ico ((0 : ℤ)) ((24 : ℤ)), ((((32 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_320_0) ∧ ((64 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_320_1)) ∧ (((128 : ℤ) = (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ))))) ∧ (((24 : ℤ) = tmapDim_320_0) ∧ (e_sz_M = tmapDim_320_1)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidX boxElem tmapDim_320_0 tmapDim_320_1 p_0 nctaidX nctaidY nctaidZ var_PtxSem_Symbolic_Var_tmapBox_320_0 var_PtxSem_Symbolic_Var_tmapBox_320_1 var_PtxSem_Symbolic_Var_tmapSwizzle_320 : ℤ}
  {e_input_a : List ℤ → ℝ}
  {e_input_b : List ℤ → ℝ}
  {e_sz_S : ℤ}
  {e_sz_M : ℤ}
  {e_sz_N : ℤ}
  {e_sz_K : ℤ}
  {e_input_kSplit_cu : List ℤ → ℤ}
  (H : CertHyps ctaidX boxElem tmapDim_320_0 tmapDim_320_1 p_0 nctaidX nctaidY nctaidZ var_PtxSem_Symbolic_Var_tmapBox_320_0 var_PtxSem_Symbolic_Var_tmapBox_320_1 var_PtxSem_Symbolic_Var_tmapSwizzle_320 e_input_a e_input_b e_sz_S e_sz_M e_sz_N e_sz_K e_input_kSplit_cu)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_5 :
    (((toSigned .w32 (((ctaidX * (64 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ((ctaidX * (64 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`). -/
theorem milestone_kl_eq_normK :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [((boxElem) % (32 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [((boxElem) % (32 : ℤ)), j_0]))) := rfl

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [((boxElem) % (32 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [((boxElem) % (32 : ℤ)), j_0]))) := by
  rfl

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (ctaidX * (64 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)]) * (e_input_b [((boxElem) % (32 : ℤ)), ((0 : ℤ) + j_0)]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (ctaidX * (64 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((boxElem) % (32 : ℤ)), j_0]))) := by
  recon_stage_normal

/-- Spec stage 1: `spec.decide` -/
private lemma stage_s_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (ctaidX * (64 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((boxElem) % (32 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((ctaidX * (64 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((boxElem) % (32 : ℤ)), j_0]))) := by
  recon_stage_normal

/-- Spec stage 2: `align` -/
private lemma stage_s_2 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((ctaidX * (64 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((boxElem) % (32 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [((boxElem) % (32 : ℤ)), j_0]))) := by
  recon_apply_align [obl_align_5 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [((boxElem) % (32 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (ctaidX * (64 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)]) * (e_input_b [((boxElem) % (32 : ℤ)), ((0 : ℤ) + j_0)]))) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans (stage_s_2 H))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((ctaidX * (64 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_b [((boxElem) % (32 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (ctaidX * (64 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((0 : ℤ) + j_0)]) * (e_input_b [((boxElem) % (32 : ℤ)), ((0 : ℤ) + j_0)]))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (4096)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (64)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n6 : SymTerm := SymTerm.const (5)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n9 n0
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n8 n10
  let n12 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n11
  let n13 : SymTerm := SymTerm.const (31)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n5 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n10
  let n16 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.b" (PtxSem.Symbolic.SpecElemTy.real)) n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n12 n16
  let n18 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n17
  n18

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (4096)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (64)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n6 : SymTerm := SymTerm.const (5)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n9 n0
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n8 n10
  let n12 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n11
  let n13 : SymTerm := SymTerm.const (31)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n5 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n10
  let n16 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.b" (PtxSem.Symbolic.SpecElemTy.real)) n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n12 n16
  let n18 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n17
  n18

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end DeepGEMM.sm90_tf32_hc_prenorm_gemm_impl.«8712158c17».Functional.Write8_Site1828
