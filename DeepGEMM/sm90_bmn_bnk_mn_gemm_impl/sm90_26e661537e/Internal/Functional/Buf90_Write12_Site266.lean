import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 90 write 12 (site 266): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 9, lifted cells: 1
- Kernel steps: 102, Spec steps: 19, Join steps: 1
- Replay plan: 27 obligations, 40 condRules, 7 kernel stages, 5 spec stages -/

namespace DeepGEMM.sm90_bmn_bnk_mn_gemm_impl.«26e661537e».Functional.Buf90_Write12_Site266
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidX boxElem tmapDim_64_1 iter_0 p_0 tid tmapBase_64 tmapStride_64_1 tmapDim_64_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 : ℤ)
    (e_input_a : List ℤ → ℝ)
    (e_sz_S : ℤ) : Prop where
  h_e_sz_S_nonneg : (0 : ℤ) ≤ e_sz_S
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (512 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : (tid / (64 : ℤ)) % (8 : ℤ) = (1 : ℤ)
  h_boxElem_lo : (0 : ℤ) ≤ boxElem
  h_boxElem_hi : boxElem < 1024
  h_iter_0_lo : (0 : ℤ) ≤ iter_0
  h_iter_0_hi : iter_0 < 8
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_tmapDim_64_1_lo : (1 : ℤ) ≤ tmapDim_64_1
  h_tmapDim_64_1_hi : tmapDim_64_1 ≤ (2147483648 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (4294967296 : ℤ)
  h_tmapBase_64_lo : (0 : ℤ) ≤ tmapBase_64
  h_tmapBase_64_hi : tmapBase_64 < (18446744073709551616 : ℤ)
  h_tmapStride_64_1_lo : (0 : ℤ) ≤ tmapStride_64_1
  h_tmapStride_64_1_hi : tmapStride_64_1 < (18446744073709551616 : ℤ)
  h_tmapDim_64_0_lo : (1 : ℤ) ≤ tmapDim_64_0
  h_tmapDim_64_0_hi : tmapDim_64_0 ≤ (2147483648 : ℤ)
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
  h_var_PtxSem_Symbolic_Var_tmapBox_64_0_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_64_0
  h_var_PtxSem_Symbolic_Var_tmapBox_64_0_hi : var_PtxSem_Symbolic_Var_tmapBox_64_0 < (18446744073709551616 : ℤ)
  h_var_PtxSem_Symbolic_Var_tmapBox_64_1_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_64_1
  h_var_PtxSem_Symbolic_Var_tmapBox_64_1_hi : var_PtxSem_Symbolic_Var_tmapBox_64_1 < (18446744073709551616 : ℤ)
  h_guard_0 : (¬ ((toSigned .w32 ((((p_0 - (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)))) % (536870912 : ℤ)))) = (0 : ℤ)))
  h_guard_1 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (0 : ℤ))
  h_guard_2 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (1 : ℤ))
  h_guard_3 : (¬ ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) > (7 : ℤ)))
  h_guard_4 : (((Int.tdiv (tid) ((128 : ℤ))) % (4294967296 : ℤ)) = (0 : ℤ))
  h_guard_5 : ((0 : ℤ) ≤ iter_0)
  h_guard_6 : (iter_0 < (8 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ (((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_1 : ((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) < (32768 : ℤ))
  h_inView_2 : ((0 : ℤ) ≤ iter_0)
  h_inView_3 : (iter_0 < (68719476736 : ℤ))
  h_pre_0 : ((0 : ℤ) < e_sz_S)
  h_pre_1 : (p_0 = e_sz_S)
  h_pre_2 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((16 : ℤ) * ((((p_0 * (8 : ℤ)) + (8 : ℤ)) - (1 : ℤ)) / (8 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_3 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (384 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_4 : (ntidX = (384 : ℤ))
  h_pre_5 : (ntidY = (1 : ℤ))
  h_pre_6 : (ntidZ = (1 : ℤ))
  h_pre_7 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_S), (∀ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), (∀ j_2 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), ((((64 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_64_0) ∧ ((128 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_64_1)) ∧ (((128 : ℤ) = (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ))))) ∧ (((512 : ℤ) = tmapDim_64_0) ∧ ((e_sz_S * (512 : ℤ)) = tmapDim_64_1)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidX boxElem tmapDim_64_1 iter_0 p_0 tid tmapBase_64 tmapStride_64_1 tmapDim_64_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 : ℤ}
  {e_input_a : List ℤ → ℝ}
  {e_sz_S : ℤ}
  (H : CertHyps ctaidX boxElem tmapDim_64_1 iter_0 p_0 tid tmapBase_64 tmapStride_64_1 tmapDim_64_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 e_input_a e_sz_S)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- LiftedCell #0: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_0 (hg_0 : (((((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ)))) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ)))) % (4294967296 : ℤ)) < tmapDim_64_1))) :
    (let _s0 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := (((_s0 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p2 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 / (4 : ℤ)) + (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((0 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p1);
    let _p3 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((4 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p4 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (3 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((5 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p5 : Prop := (((_s0 + ((((((iter_0) % (4 : ℤ)) - (1 : ℤ))) % (262144 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p6 : Prop := (_p4 ∧ _p5);
    let _p7 : Prop := (¬ _p6);
    let _p8 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (2 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((6 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p9 : Prop := (((((_s0 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p10 : Prop := (_p8 ∧ _p9);
    let _p11 : Prop := (¬ _p10);
    let _p12 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (1 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((7 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p13 : Prop := (((_s0 + ((((((iter_0) % (4 : ℤ)) - (3 : ℤ))) % (262144 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p14 : Prop := (¬ (_p12 ∧ _p13));
    let _s15 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + tmapBase_64) + ((toSigned .w32 (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ))) * (((Int.tdiv (tmapStride_64_1) ((2 : ℤ))) % (18446744073709551616 : ℤ)) * (2 : ℤ)))) % (18446744073709551616 : ℤ));
    let _p16 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (3 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p17 : Prop := (_p16 ∧ _p5);
    let _p18 : Prop := (_p3 ∧ _p1);
    let _p19 : Prop := (¬ _p18);
    let _p20 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (2 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((2 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p9);
    let _p21 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (1 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((3 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p22 : Prop := (_p21 ∧ _p13);
    let _p23 : Prop := (¬ _p20);
    let _p24 : Prop := (¬ _p22);
    let _p25 : Prop := ((¬ _p2) ∨ _p2);
    let _s26 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p27 : Prop := (((Int.tdiv (((_s26 - (16384 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p28 : Prop := (_p16 ∧ _p27);
    let _p29 : Prop := (((Int.tdiv (((_s26 - (49152 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _s30 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p31 : Prop := (((_s30 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p32 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 / (4 : ℤ)) + (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((0 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p31);
    let _p33 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((4 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p34 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (3 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((5 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _s35 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p36 : Prop := (((Int.tdiv (((_s35 - (16384 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p37 : Prop := (_p34 ∧ _p36);
    let _p38 : Prop := (¬ _p37);
    let _p39 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (2 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((6 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p40 : Prop := (((((_s30 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p41 : Prop := (_p39 ∧ _p40);
    let _p42 : Prop := (¬ _p41);
    let _p43 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (1 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((7 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p44 : Prop := (((Int.tdiv (((_s35 - (49152 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p45 : Prop := (¬ (_p43 ∧ _p44));
    let _p46 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (3 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p36);
    let _p47 : Prop := (_p33 ∧ _p31);
    let _p48 : Prop := (¬ _p47);
    let _p49 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (2 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((2 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p40);
    let _p50 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (1 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((3 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p44);
    let _p51 : Prop := (¬ _p46);
    let _p52 : Prop := (¬ _p49);
    let _p53 : Prop := (¬ _p50);
    let _p54 : Prop := ((¬ _p32) ∨ _p32);
    (((@ite _ (((((_p2 ∧ (¬ _p3)) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) (_s15) ((@ite _ (((((_p17 ∧ _p19) ∧ (¬ _p4)) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((_s15 + (128 : ℤ))) ((@ite _ (((((_p20 ∧ _p19) ∧ _p7) ∧ (¬ _p8)) ∧ _p14)) (Classical.propDecidable _) ((_s15 + (256 : ℤ))) ((@ite _ (((((_p22 ∧ _p19) ∧ _p7) ∧ _p11) ∧ (¬ _p12))) (Classical.propDecidable _) ((_s15 + (384 : ℤ))) ((@ite _ (((((((_p18 ∧ (¬ _p17)) ∧ _p23) ∧ _p24) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((_s15 + (512 : ℤ))) ((@ite _ (((((((_p6 ∧ _p25) ∧ _p23) ∧ _p24) ∧ _p19) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((_s15 + (640 : ℤ))) (((_s15 + (@ite _ (((((((_p10 ∧ _p25) ∧ ((¬ _p28) ∨ _p28)) ∧ (¬ (_p21 ∧ _p29))) ∧ _p19) ∧ (¬ (_p4 ∧ _p27))) ∧ (¬ (_p12 ∧ _p29)))) (Classical.propDecidable _) ((0 : ℤ)) ((128 : ℤ)))) + (768 : ℤ))))))))))))))) % (18446744073709551616 : ℤ)) = ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + tmapBase_64) + ((((((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) * ((Int.tdiv (tmapStride_64_1) ((2 : ℤ))) % (18446744073709551616 : ℤ))) * (2 : ℤ))) + (@ite _ (((((_p32 ∧ (¬ _p33)) ∧ _p38) ∧ _p42) ∧ _p45)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p46 ∧ _p48) ∧ (¬ _p34)) ∧ _p42) ∧ _p45)) (Classical.propDecidable _) ((128 : ℤ)) ((@ite _ (((((_p49 ∧ _p48) ∧ _p38) ∧ (¬ _p39)) ∧ _p45)) (Classical.propDecidable _) ((256 : ℤ)) ((@ite _ (((((_p50 ∧ _p48) ∧ _p38) ∧ _p42) ∧ (¬ _p43))) (Classical.propDecidable _) ((384 : ℤ)) ((@ite _ (((((((_p47 ∧ _p51) ∧ _p52) ∧ _p53) ∧ _p38) ∧ _p42) ∧ _p45)) (Classical.propDecidable _) ((512 : ℤ)) ((@ite _ (((((((_p37 ∧ _p54) ∧ _p52) ∧ _p53) ∧ _p48) ∧ _p42) ∧ _p45)) (Classical.propDecidable _) ((640 : ℤ)) (((@ite _ (((((((_p41 ∧ _p54) ∧ (_p51 ∨ _p46)) ∧ _p53) ∧ _p48) ∧ _p38) ∧ _p45)) (Classical.propDecidable _) ((0 : ℤ)) ((128 : ℤ))) + (768 : ℤ)))))))))))))))) % (18446744073709551616 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_29 :
    ((((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) % (4294967296 : ℤ)) = ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_30 :
    (((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_31 :
    ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)) % (18446744073709551616 : ℤ)) = ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_32 :
    (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ)) = (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_33 :
    (((((iter_0) % (4 : ℤ)) * (8192 : ℤ)) % (18446744073709551616 : ℤ)) = (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_34 :
    ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) = ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_35 :
    (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)) = (((boxElem) % (16 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_36 :
    ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ)) % (4294967296 : ℤ)) = ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_37 :
    ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ)) = ((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_38 :
    (((((iter_0) % (4 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ)) = (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_39 :
    (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) = (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_40 :
    (((Int.tdiv ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) = ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_41 :
    (((((iter_0) % (2 : ℤ)) * (8192 : ℤ)) % (18446744073709551616 : ℤ)) = (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_42 :
    ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) = ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_43 :
    (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) % (18446744073709551616 : ℤ)) = (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_44 :
    ((((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_45 :
    ((((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_46 :
    (((Int.tdiv ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) = ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_47 :
    ((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) + (1 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) + (1 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_48 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((0 : ℤ) + ((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)))))) % (18446744073709551616 : ℤ)) = (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_49 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ))))) % (18446744073709551616 : ℤ)) = (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_50 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((5 : ℤ) + ((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)))))) % (18446744073709551616 : ℤ)) = ((@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))) + (5 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_51 (hg_0 : ¬ ((((((((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_1 : ¬ (((((((((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_2 : ¬ (((((((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))))))) (hg_3 : ¬ (((((((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) :
    ((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) + (1 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) + (1 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_52 :
    ((ctaidX / (16 : ℤ)) = (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_53 :
    (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) = ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ)))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_54 :
    (let _s0 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p1 : Prop := ((_s0 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := ((((_s0 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    ((((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ))) = (((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ))))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    ((((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) % (4294967296 : ℤ)) = ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_29 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    (((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) := by
  recon_rule_step [obl_rule_30 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)) % (18446744073709551616 : ℤ)) = ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) := by
  recon_rule_step [obl_rule_31 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_3 :
    (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ)) = (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)))) := by
  recon_rule_step [obl_rule_32 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    (((((iter_0) % (4 : ℤ)) * (8192 : ℤ)) % (18446744073709551616 : ℤ)) = (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) := by
  recon_rule_step [obl_rule_33 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) = ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ)))) := by
  recon_rule_step [obl_rule_34 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)) = (((boxElem) % (16 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_35 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ)) % (4294967296 : ℤ)) = ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_36 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ)) = ((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ)))) := by
  recon_rule_step [obl_rule_37 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    (((((iter_0) % (4 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ)) = (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) := by
  recon_rule_step [obl_rule_38 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) = (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)))) := by
  recon_rule_step [obl_rule_39 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_11 :
    (((Int.tdiv ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) = ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ))) := by
  recon_rule_step [obl_rule_40 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 :
    (((((iter_0) % (2 : ℤ)) * (8192 : ℤ)) % (18446744073709551616 : ℤ)) = (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) := by
  recon_rule_step [obl_rule_41 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 :
    ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) = ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ)))) := by
  recon_rule_step [obl_rule_42 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 :
    (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) % (18446744073709551616 : ℤ)) = (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ))) := by
  recon_rule_step [obl_rule_43 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_15 :
    ((((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) := by
  recon_rule_step [obl_rule_44 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_16 :
    ((((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ)))) := by
  recon_rule_step [obl_rule_45 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 :
    (((Int.tdiv ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) = ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ))) := by
  recon_rule_step [obl_rule_46 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 :
    ((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) + (1 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) + (1 : ℤ))) := by
  recon_rule_step [obl_rule_47 H]

/-- CondRule (kernel): "a choice of two integers a choice of constants apart, the one plus the choice of it" [apply_ite, add_zero: (c ? b + d : b) = b + (c ? d : 0)] -/
private lemma rule_step_19 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)))) = ((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ))))))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_20 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((0 : ℤ) + ((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)))))) % (18446744073709551616 : ℤ)) = (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))))) := by
  recon_rule_step [obl_rule_48 H]

/-- CondRule (kernel): "a choice of two integers a choice of constants apart, the one plus the choice of it" [apply_ite, add_zero: (c ? b + d : b) = b + (c ? d : 0)] -/
private lemma rule_step_21 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))) = (((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ))))) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_22 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ))))) % (18446744073709551616 : ℤ)) = (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))))) := by
  recon_rule_step [obl_rule_49 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_23 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((5 : ℤ) + ((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)))))) % (18446744073709551616 : ℤ)) = ((@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))) + (5 : ℤ)))) := by
  recon_rule_step [obl_rule_50 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_24 (hg_0 : ¬ ((((((((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_1 : ¬ (((((((((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_2 : ¬ (((((((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))))))) (hg_3 : ¬ (((((((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) :
    ((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) + (1 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) + (1 : ℤ))) := by
  recon_rule_step [obl_rule_51 H hg_0 hg_1 hg_2 hg_3]

/-- CondRule (kernel): "a choice of two integers a choice of constants apart, the one plus the choice of it" [apply_ite, add_zero: (c ? b + d : b) = b + (c ? d : 0)] -/
private lemma rule_step_25 (hg_0 : ¬ (((((((((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_1 : ¬ (((((((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))))))) (hg_2 : ¬ (((((((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_3 : ¬ (((((((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((((_s0 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4));
    let _p6 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ))));
    let _p7 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3);
    let _p8 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p4));
    let _p9 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3))) ∧ _p5) ∧ _p6) ∧ (¬ _p7)) ∧ _p8);
    let _p10 : Prop := (¬ ((((_p7 ∧ _p5) ∧ _p6) ∧ (¬ _p1)) ∧ _p8));
    ((@ite _ (_p9) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (_p10) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ)))) = ((0 : ℤ) + (@ite _ (_p9) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (_p10) (Classical.propDecidable _) ((1 : ℤ)) (0)) + (1 : ℤ))))))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_26 :
    ((((((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (8 : ℤ)) + (((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ))) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (128 : ℤ)) = ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) % (128 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_27 :
    (((((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (2 : ℤ)) = (((((BitVec.ofNat 64 (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) / (2 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_28 :
    ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((((BitVec.ofNat 64 (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) / (2 : ℤ))) % (4 : ℤ)) = ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (4 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_29 :
    ((((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ)) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (2 : ℤ)) = ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (2 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_30 :
    ((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (2 : ℤ)) % (4 : ℤ)) = ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) % (4 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_31 :
    (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (4 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) = (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) % (2 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_32 :
    ((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) + ((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) % (8 : ℤ)) = ((((((BitVec.ofNat 64 (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ))) % (8 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_33 :
    ((((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ)) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (8 : ℤ)) = ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) % (8 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_34 :
    ((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) + ((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (4 : ℤ)) = ((((((BitVec.ofNat 64 (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ))) / (4 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_35 :
    ((((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ)) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (4 : ℤ)) = ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (4 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_36 :
    (((((((((BitVec.ofNat 64 (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ))) / (4 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (4 : ℤ))) % (2 : ℤ)) = (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)) % (2 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_37 :
    ((e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) % (128 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), ((((((iter_0 * (64 : ℤ)) % (512 : ℤ)) + (((boxElem) % (8 : ℤ)) % (8 : ℤ))) + ((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) % (2 : ℤ)) * (16 : ℤ))) + (((((((((BitVec.ofNat 64 (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ))) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) % (8 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)) % (2 : ℤ)) * (32 : ℤ)))]) = (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), (((boxElem) % (16 : ℤ)) + ((iter_0 * (64 : ℤ)) % (512 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (spec): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_38 :
    ((iter_0 / (8 : ℤ)) = (0 : ℤ)) := by
  recon_rule_step

/-- CondRule (spec): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_39 :
    (((iter_0 * (64 : ℤ)) % (512 : ℤ)) = (iter_0 * (64 : ℤ))) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (let _s0 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p2 : Prop := (((_s1 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p3 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s4 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p5 : Prop := (((Int.tdiv (((_s4 - (16384 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p6 : Prop := (_p3 ∧ _p5);
    let _p7 : Prop := (¬ _p6);
    let _p8 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p9 : Prop := (((((_s1 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p10 : Prop := (_p8 ∧ _p9);
    let _p11 : Prop := (¬ _p10);
    let _p12 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p13 : Prop := (((Int.tdiv (((_s4 - (49152 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p14 : Prop := (¬ (_p12 ∧ _p13));
    let _p15 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p5);
    let _p16 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p2);
    let _p17 : Prop := (¬ _p16);
    let _p18 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p9);
    let _p19 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p13);
    let _p20 : Prop := (¬ _p15);
    let _p21 : Prop := (¬ _p18);
    let _p22 : Prop := (¬ _p19);
    let _p23 : Prop := ((¬ _p2) ∨ _p2);
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p2 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p15 ∧ _p17) ∧ (¬ _p3)) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p18 ∧ _p17) ∧ _p7) ∧ (¬ _p8)) ∧ _p14)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p19 ∧ _p17) ∧ _p7) ∧ _p11) ∧ (¬ _p12))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p16 ∧ _p20) ∧ _p21) ∧ _p22) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((4 : ℤ)) ((@ite _ (((((((_p6 ∧ _p23) ∧ _p21) ∧ _p22) ∧ _p17) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((5 : ℤ)) ((((@ite _ (((((((_p10 ∧ _p23) ∧ (_p20 ∨ _p15)) ∧ _p22) ∧ _p17) ∧ _p7) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (6 : ℤ)) % (18446744073709551616 : ℤ)))))))))))))) * (64 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p2 : Prop := (((_s1 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p3 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s4 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p5 : Prop := (((Int.tdiv (((_s4 - (16384 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p6 : Prop := (_p3 ∧ _p5);
    let _p7 : Prop := (¬ _p6);
    let _p8 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p9 : Prop := (((((_s1 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p10 : Prop := (_p8 ∧ _p9);
    let _p11 : Prop := (¬ _p10);
    let _p12 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p13 : Prop := (((Int.tdiv (((_s4 - (49152 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p14 : Prop := (¬ (_p12 ∧ _p13));
    let _p15 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p5);
    let _p16 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p2);
    let _p17 : Prop := (¬ _p16);
    let _p18 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p9);
    let _p19 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p13);
    let _p20 : Prop := (¬ _p18);
    let _p21 : Prop := (¬ _p19);
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))), (((@ite _ (((((_p2 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p15 ∧ _p17) ∧ (¬ _p3)) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p18 ∧ _p17) ∧ _p7) ∧ (¬ _p8)) ∧ _p14)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p19 ∧ _p17) ∧ _p7) ∧ _p11) ∧ (¬ _p12))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p16 ∧ (¬ _p15)) ∧ _p20) ∧ _p21) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((4 : ℤ)) ((((5 : ℤ) + ((0 : ℤ) + (@ite _ ((((((_p6 ∧ _p20) ∧ _p21) ∧ _p17) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p10 ∧ _p21) ∧ _p17) ∧ _p7) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)))))) % (18446744073709551616 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (let _s0 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p2 : Prop := (((_s1 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p3 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s4 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p5 : Prop := (((Int.tdiv (((_s4 - (16384 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p6 : Prop := (_p3 ∧ _p5);
    let _p7 : Prop := (¬ _p6);
    let _p8 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p9 : Prop := (((((_s1 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p10 : Prop := (_p8 ∧ _p9);
    let _p11 : Prop := (¬ _p10);
    let _p12 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p13 : Prop := (((Int.tdiv (((_s4 - (49152 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p14 : Prop := (¬ (_p12 ∧ _p13));
    let _p15 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p5);
    let _p16 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p2);
    let _p17 : Prop := (¬ _p16);
    let _p18 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p9);
    let _p19 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p13);
    let _p20 : Prop := (¬ _p18);
    let _p21 : Prop := (¬ _p19);
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))), (((@ite _ (((((_p2 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p15 ∧ _p17) ∧ (¬ _p3)) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p18 ∧ _p17) ∧ _p7) ∧ (¬ _p8)) ∧ _p14)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p19 ∧ _p17) ∧ _p7) ∧ _p11) ∧ (¬ _p12))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p16 ∧ (¬ _p15)) ∧ _p20) ∧ _p21) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((4 : ℤ)) ((((5 : ℤ) + ((0 : ℤ) + (@ite _ ((((((_p6 ∧ _p20) ∧ _p21) ∧ _p17) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p10 ∧ _p21) ∧ _p17) ∧ _p7) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)))))) % (18446744073709551616 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ));
    let _p1 : Prop := (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))), (((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  have h_inner : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (((5 : ℤ) + ((0 : ℤ) + (@ite ℤ P ‹_› (0 : ℤ) (((@ite ℤ Q ‹_› (0 : ℤ) (1 : ℤ)) + (1 : ℤ)))))) % (18446744073709551616 : ℤ)) =
      ((@ite ℤ P ‹_› (0 : ℤ) ((((@ite ℤ Q ‹_› (0 : ℤ) (1 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))) + (5 : ℤ)) :=
    fun P Q _ _ => by split_ifs <;> norm_num
  simp only [rule_step_1 H, rule_step_3 H, rule_step_5 H, rule_step_10 H, rule_step_11 H, rule_step_16 H, rule_step_17 H, h_inner]
  convert rfl

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (let _s0 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ));
    let _p1 : Prop := (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))), (((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((4 : ℤ)) ((((0 : ℤ) + (@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ))))) + (5 : ℤ)))))))))))) * (64 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  have h_inner : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      ((@ite ℤ P ‹_› (0 : ℤ) ((((@ite ℤ Q ‹_› (0 : ℤ) (1 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))) + (5 : ℤ)) =
      (((0 : ℤ) + (@ite ℤ P ‹_› (0 : ℤ) (((@ite ℤ Q ‹_› (0 : ℤ) (1 : ℤ)) + (1 : ℤ))))) + (5 : ℤ)) :=
    fun P Q _ _ => by split_ifs <;> norm_num
  simp only [h_inner]
  convert rfl

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((4 : ℤ)) ((((0 : ℤ) + (@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ))))) + (5 : ℤ)))))))))))) * (64 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0), (((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  recon_stage_normal

/-- Kernel stage 5: `norm.r0.a.rules1` -/
private lemma stage_k_5 :
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0), (((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0), (((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((4 : ℤ)) ((((0 : ℤ) + (@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ))))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  simp only [zero_add]
  convert rfl

/-- Kernel stage 6: `norm.r0.a.normal1` -/
private lemma stage_k_6 :
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0), (((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((4 : ℤ)) ((((0 : ℤ) + (@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ))))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0), (((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (let _s0 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p2 : Prop := (((_s1 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p3 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s4 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p5 : Prop := (((Int.tdiv (((_s4 - (16384 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p6 : Prop := (_p3 ∧ _p5);
    let _p7 : Prop := (¬ _p6);
    let _p8 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p9 : Prop := (((((_s1 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p10 : Prop := (_p8 ∧ _p9);
    let _p11 : Prop := (¬ _p10);
    let _p12 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p13 : Prop := (((Int.tdiv (((_s4 - (49152 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p14 : Prop := (¬ (_p12 ∧ _p13));
    let _p15 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p5);
    let _p16 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p2);
    let _p17 : Prop := (¬ _p16);
    let _p18 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p9);
    let _p19 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p13);
    let _p20 : Prop := (¬ _p15);
    let _p21 : Prop := (¬ _p18);
    let _p22 : Prop := (¬ _p19);
    let _p23 : Prop := ((¬ _p2) ∨ _p2);
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p2 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p15 ∧ _p17) ∧ (¬ _p3)) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p18 ∧ _p17) ∧ _p7) ∧ (¬ _p8)) ∧ _p14)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p19 ∧ _p17) ∧ _p7) ∧ _p11) ∧ (¬ _p12))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p16 ∧ _p20) ∧ _p21) ∧ _p22) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((4 : ℤ)) ((@ite _ (((((((_p6 ∧ _p23) ∧ _p21) ∧ _p22) ∧ _p17) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((5 : ℤ)) ((((@ite _ (((((((_p10 ∧ _p23) ∧ (_p20 ∨ _p15)) ∧ _p22) ∧ _p17) ∧ _p7) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (6 : ℤ)) % (18446744073709551616 : ℤ)))))))))))))) * (64 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0), (((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0), (((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p1 : Prop := ((_s0 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := ((((_s0 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    (e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))), (((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_a [(((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) / (512 : ℤ)), ((((ctaidX % (16 : ℤ)) / (4 : ℤ)) * (128 : ℤ)) + (((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) % (8192 : ℤ)) / (64 : ℤ))), ((((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) % (512 : ℤ)) + (((8 : ℤ) * (((((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) + (((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ))) % (2 : ℤ)) + ((2 : ℤ) * ((((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (2 : ℤ)) + ((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * ((((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (4 : ℤ)) + ((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (4 : ℤ))) % (2 : ℤ))))) + ((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) % (8 : ℤ))))]) =
    (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), ((((((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (8 : ℤ)) + (((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ))) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (128 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), ((((((iter_0 * (64 : ℤ)) % (512 : ℤ)) + (((boxElem) % (8 : ℤ)) % (8 : ℤ))) + ((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (2 : ℤ))) % (4 : ℤ)) + ((((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ)) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (2 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) + ((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) % (8 : ℤ)) + (((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ)) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (8 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) + ((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (4 : ℤ)) + (((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ)) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ)))]) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), ((((((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (8 : ℤ)) + (((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ))) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (128 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), ((((((iter_0 * (64 : ℤ)) % (512 : ℤ)) + (((boxElem) % (8 : ℤ)) % (8 : ℤ))) + ((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (2 : ℤ))) % (4 : ℤ)) + ((((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ)) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (2 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) + ((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) % (8 : ℤ)) + (((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ)) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (8 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (2 : ℤ)) + ((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (4 : ℤ)) + (((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ)) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) / (64 : ℤ)) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ)))]) =
    (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), (((boxElem) % (16 : ℤ)) + ((iter_0 * (64 : ℤ)) % (512 : ℤ)))]) := by
  recon_apply_rules [rule_step_26 H, rule_step_27 H, rule_step_28 H, rule_step_29 H, rule_step_30 H, rule_step_31 H, rule_step_32 H, rule_step_33 H, rule_step_34 H, rule_step_35 H, rule_step_36 H, rule_step_37 H]

/-- Spec stage 2: `norm.r0.a.rules0` -/
private lemma stage_s_2 :
    (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), (((boxElem) % (16 : ℤ)) + ((iter_0 * (64 : ℤ)) % (512 : ℤ)))]) =
    (e_input_a [((ctaidX / (16 : ℤ)) + (0 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), (((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ)))]) := by
  recon_apply_rules [rule_step_38 H, rule_step_39 H]

/-- Spec stage 3: `norm.r0.a.normal0` -/
private lemma stage_s_3 :
    (e_input_a [((ctaidX / (16 : ℤ)) + (0 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), (((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ)))]) =
    (e_input_a [(ctaidX / (16 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), (((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ)))]) := by
  recon_stage_normal

/-- Spec stage 4: `align` -/
private lemma stage_s_4 :
    (e_input_a [(ctaidX / (16 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), (((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ)))]) =
    (let _s0 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p1 : Prop := ((_s0 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := ((((_s0 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    (e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))), (((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) := by
  recon_apply_align [obl_align_52 H, obl_align_53 H, obl_align_54 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (let _s0 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p1 : Prop := ((_s0 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (16384 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := ((((_s0 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (49152 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    (e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))), (((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((4 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (1 : ℤ)))) + (5 : ℤ)))))))))))) * (64 : ℤ)) + ((boxElem) % (16 : ℤ)))])) =
    (e_input_a [(((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) / (512 : ℤ)), ((((ctaidX % (16 : ℤ)) / (4 : ℤ)) * (128 : ℤ)) + (((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) % (8192 : ℤ)) / (64 : ℤ))), ((((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) % (512 : ℤ)) + (((8 : ℤ) * (((((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) + (((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ))) % (2 : ℤ)) + ((2 : ℤ) * ((((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (2 : ℤ)) + ((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * ((((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (4 : ℤ)) + ((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (4 : ℤ))) % (2 : ℤ))))) + ((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) % (8 : ℤ))))]) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans (stage_s_4 H))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (let _s0 : ℤ := (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p2 : Prop := (((_s1 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p3 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s4 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p5 : Prop := (((Int.tdiv (((_s4 - (16384 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p6 : Prop := (_p3 ∧ _p5);
    let _p7 : Prop := (¬ _p6);
    let _p8 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p9 : Prop := (((((_s1 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147467264 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p10 : Prop := (_p8 ∧ _p9);
    let _p11 : Prop := (¬ _p10);
    let _p12 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p13 : Prop := (((Int.tdiv (((_s4 - (49152 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p14 : Prop := (¬ (_p12 ∧ _p13));
    let _p15 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p5);
    let _p16 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p2);
    let _p17 : Prop := (¬ _p16);
    let _p18 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p9);
    let _p19 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p13);
    let _p20 : Prop := (¬ _p15);
    let _p21 : Prop := (¬ _p18);
    let _p22 : Prop := (¬ _p19);
    let _p23 : Prop := ((¬ _p2) ∨ _p2);
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p2 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) ((@ite _ (((((_p15 ∧ _p17) ∧ (¬ _p3)) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p18 ∧ _p17) ∧ _p7) ∧ (¬ _p8)) ∧ _p14)) (Classical.propDecidable _) ((2 : ℤ)) ((@ite _ (((((_p19 ∧ _p17) ∧ _p7) ∧ _p11) ∧ (¬ _p12))) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((((_p16 ∧ _p20) ∧ _p21) ∧ _p22) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((4 : ℤ)) ((@ite _ (((((((_p6 ∧ _p23) ∧ _p21) ∧ _p22) ∧ _p17) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((5 : ℤ)) ((((@ite _ (((((((_p10 ∧ _p23) ∧ (_p20 ∨ _p15)) ∧ _p22) ∧ _p17) ∧ _p7) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (1)) + (6 : ℤ)) % (18446744073709551616 : ℤ)))))))))))))) * (64 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (e_input_a [(((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) / (512 : ℤ)), ((((ctaidX % (16 : ℤ)) / (4 : ℤ)) * (128 : ℤ)) + (((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) % (8192 : ℤ)) / (64 : ℤ))), ((((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) % (512 : ℤ)) + (((8 : ℤ) * (((((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) + (((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ))) % (2 : ℤ)) + ((2 : ℤ) * ((((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (2 : ℤ)) + ((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * ((((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (4 : ℤ)) + ((((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (4 : ℤ))) % (2 : ℤ))))) + ((((((((iter_0) % (4 : ℤ))) % (2251799813685248 : ℤ)) * (8192 : ℤ)) + ((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ)))) % (18446744073709551616 : ℤ)) % (8 : ℤ))))]) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n1 : SymTerm := SymTerm.const (4)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n0 n1
  let n3 : SymTerm := SymTerm.const (9)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n2 n3
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n1
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n4 n6
  let n8 : SymTerm := SymTerm.const (2)
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n8
  let n10 : SymTerm := SymTerm.const (3)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n10
  let n12 : SymTerm := SymTerm.const (128)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n11 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n7 n13
  let n15 : SymTerm := SymTerm.const (2147483648)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n14 n15
  let n17 : SymTerm := SymTerm.const (0)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n16 n17
  let n19 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 64 1)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n18 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n6 n13
  let n23 : SymTerm := SymTerm.const (15)
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n5 n23
  let n25 : SymTerm := SymTerm.const (64)
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n24 n26
  let n28 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n28 n10
  let n30 : SymTerm := SymTerm.const (8192)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n29 n30
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n27 n31
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n32 n30
  let n34 : SymTerm := SymTerm.const (1)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n28 n1
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n34 n35
  let n37 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n33 n37
  let n39 : SymTerm := SymTerm.const (-1)
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n10 n28
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n40 n1
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n39 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n34 n42
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n24 n8
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n12
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n44 n45
  let n47 : SymTerm := SymTerm.const (16384)
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n29 n47
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n46 n48
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n49 n47
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n50 n8
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n51 n30
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n43 n52
  let n54 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n53
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n38 n54
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n28
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n56 n1
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n39 n57
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n34 n58
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n28 n34
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n60 n30
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n27 n61
  let n63 : SymTerm := SymTerm.const (2147467264)
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n62 n63
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n28 n34
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n65 n34
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n66 n63
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n64 n67
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n68 n30
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n59 n69
  let n71 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n70
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n55 n71
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n34 n28
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n73 n1
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n39 n74
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n34 n75
  let n77 : SymTerm := SymTerm.const (49152)
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n49 n77
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n78 n8
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n79 n30
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n76 n80
  let n82 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n81
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n72 n82
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n34 n41
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n84 n52
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n36 n33
  let n87 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n86
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n85 n87
  let n89 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n43
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n88 n89
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n90 n71
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n91 n82
  let n93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n34 n57
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n93 n69
  let n95 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n94 n87
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n95 n54
  let n97 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n59
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n96 n97
  let n99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n98 n82
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n34 n74
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n100 n80
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n101 n87
  let n103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n102 n54
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n103 n71
  let n105 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n76
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n104 n105
  let n107 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n85
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n86 n107
  let n109 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n94
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n108 n109
  let n111 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n101
  let n112 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n110 n111
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n112 n54
  let n114 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n113 n71
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n114 n82
  let n116 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n53 n109
  let n117 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n116 n111
  let n118 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n117 n87
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n118 n71
  let n120 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n119 n82
  let n121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n70 n111
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n121 n87
  let n123 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n122 n54
  let n124 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n123 n82
  let n125 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n124
  let n126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n125 n34
  let n127 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n120 n17 n126
  let n128 : SymTerm := SymTerm.const (5)
  let n129 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n127 n128
  let n130 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n115 n1 n129
  let n131 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n106 n10 n130
  let n132 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n99 n8 n131
  let n133 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n92 n34 n132
  let n134 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n83 n17 n133
  let n135 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n134 n25
  let n136 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n135 n24
  let n137 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n136 n17
  let n138 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n22 n137
  let n139 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n138
  let n140 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n139
  let n141 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n17
  let n142 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n21 n140 n141
  n142

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n1 : SymTerm := SymTerm.const (4)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n0 n1
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n1
  let n5 : SymTerm := SymTerm.const (2)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (3)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (128)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n10
  let n12 : SymTerm := SymTerm.const (15)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n3 n12
  let n14 : SymTerm := SymTerm.const (64)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n4 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n13 n15
  let n17 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n7
  let n19 : SymTerm := SymTerm.const (8192)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n18 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n16 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n21 n19
  let n23 : SymTerm := SymTerm.const (1)
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n17 n1
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n23 n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n22 n26
  let n28 : SymTerm := SymTerm.const (-1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n17
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n29 n1
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n28 n30
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n23 n31
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n13 n5
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n4 n9
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n34
  let n36 : SymTerm := SymTerm.const (16384)
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n18 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n35 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n38 n36
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n39 n5
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n40 n19
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n32 n41
  let n43 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n42
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n27 n43
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n5 n17
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n45 n1
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n28 n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n23 n47
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n23
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n49 n19
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n16 n50
  let n52 : SymTerm := SymTerm.const (2147467264)
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n51 n52
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n17 n23
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n54 n23
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n55 n52
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n53 n56
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n57 n19
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n48 n58
  let n60 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n59
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n44 n60
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n23 n17
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n62 n1
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n28 n63
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n23 n64
  let n66 : SymTerm := SymTerm.const (49152)
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n38 n66
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n67 n5
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n68 n19
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n65 n69
  let n71 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n70
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n61 n71
  let n73 : SymTerm := SymTerm.const (0)
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n23 n30
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n74 n41
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n25 n22
  let n77 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n76
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n75 n77
  let n79 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n32
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n78 n79
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n80 n60
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n81 n71
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n23 n46
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n83 n58
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n84 n77
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n85 n43
  let n87 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n48
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n86 n87
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n88 n71
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n23 n63
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n90 n69
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n91 n77
  let n93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n92 n43
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n93 n60
  let n95 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n65
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n94 n95
  let n97 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n75
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n76 n97
  let n99 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n84
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n98 n99
  let n101 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n91
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n100 n101
  let n103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n102 n43
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n103 n60
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n104 n71
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n42 n99
  let n107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n106 n101
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n107 n77
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n108 n60
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n109 n71
  let n111 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n59 n101
  let n112 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n111 n77
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n112 n43
  let n114 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n113 n71
  let n115 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n114
  let n116 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n115 n23
  let n117 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n110 n73 n116
  let n118 : SymTerm := SymTerm.const (5)
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n117 n118
  let n120 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n105 n1 n119
  let n121 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n96 n7 n120
  let n122 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n89 n5 n121
  let n123 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n82 n23 n122
  let n124 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n72 n73 n123
  let n125 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n124 n14
  let n126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n125 n13
  let n127 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n126 n73
  let n128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n127
  let n129 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n128
  let n130 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n129
  n130

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n1 : SymTerm := SymTerm.const (4)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n0 n1
  let n3 : SymTerm := SymTerm.const (9)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n2 n3
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n1
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n4 n6
  let n8 : SymTerm := SymTerm.const (2)
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n8
  let n10 : SymTerm := SymTerm.const (3)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n10
  let n12 : SymTerm := SymTerm.const (128)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n11 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n7 n13
  let n15 : SymTerm := SymTerm.const (2147483648)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n14 n15
  let n17 : SymTerm := SymTerm.const (0)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n16 n17
  let n19 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 64 1)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n18 n20
  n21

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end DeepGEMM.sm90_bmn_bnk_mn_gemm_impl.«26e661537e».Functional.Buf90_Write12_Site266
