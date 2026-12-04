import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 90 write 18 (site 290): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 9, lifted cells: 1
- Kernel steps: 105, Spec steps: 22, Join steps: 1
- Replay plan: 30 obligations, 43 condRules, 7 kernel stages, 8 spec stages -/

namespace DeepGEMM.sm90_bmn_bnk_mn_gemm_impl.«26e661537e».Functional.Buf90_Write18_Site290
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
  htid_guard : (tid / (128 : ℤ)) % (4 : ℤ) = (1 : ℤ)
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
  h_guard_4 : (((Int.tdiv (tid) ((128 : ℤ))) % (4294967296 : ℤ)) = (1 : ℤ))
  h_guard_5 : ((0 : ℤ) ≤ iter_0)
  h_guard_6 : (iter_0 < (8 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ (((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : ((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < (32768 : ℤ))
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
private lemma obl_cell_0 (hg_0 : (((((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((64 : ℤ) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ)))) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((64 : ℤ) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ)))) % (4294967296 : ℤ)) < tmapDim_64_1))) :
    (let _s0 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((((_s0 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p2 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 / (4 : ℤ)) + (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((0 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p1);
    let _p3 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((4 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p4 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (3 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((5 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _s5 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p6 : Prop := (((Int.tdiv (((_s5 - (8128 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (2 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((6 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p10 : Prop := (((((_s0 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (1 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((7 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p14 : Prop := (((Int.tdiv (((_s5 - (40896 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _s16 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + tmapBase_64) + ((toSigned .w32 ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)) % (4294967296 : ℤ))) * (((Int.tdiv (tmapStride_64_1) ((2 : ℤ))) % (18446744073709551616 : ℤ)) * (2 : ℤ)))) % (18446744073709551616 : ℤ));
    let _p17 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (3 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p6);
    let _p18 : Prop := (_p3 ∧ _p1);
    let _p19 : Prop := (¬ _p18);
    let _p20 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (2 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((2 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p10);
    let _p21 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (1 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((3 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p14);
    let _p22 : Prop := (¬ _p17);
    let _p23 : Prop := (¬ _p20);
    let _p24 : Prop := (¬ _p21);
    let _p25 : Prop := ((¬ _p2) ∨ _p2);
    let _s26 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p27 : Prop := ((((_s26 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p28 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 / (4 : ℤ)) + (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((0 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p27);
    let _p29 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((4 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p30 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (3 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((5 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _s31 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p32 : Prop := (((Int.tdiv (((_s31 - (8128 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p33 : Prop := (_p30 ∧ _p32);
    let _p34 : Prop := (¬ _p33);
    let _p35 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (2 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((6 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p36 : Prop := (((((_s26 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p37 : Prop := (_p35 ∧ _p36);
    let _p38 : Prop := (¬ _p37);
    let _p39 : Prop := ((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (((iter_0 + (1 : ℤ)) / (4 : ℤ)) - (1 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((7 : ℤ) ≤ (iter_0 - (1 : ℤ)))));
    let _p40 : Prop := (((Int.tdiv (((_s31 - (40896 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p41 : Prop := (¬ (_p39 ∧ _p40));
    let _p42 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (3 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p32);
    let _p43 : Prop := (_p29 ∧ _p27);
    let _p44 : Prop := (¬ _p43);
    let _p45 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (2 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((2 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p36);
    let _p46 : Prop := (((((0 : ℤ) ≤ iter_0) ∧ ((1 : ℤ) ≤ ((iter_0 + (1 : ℤ)) / (4 : ℤ)))) ∨ (((0 : ℤ) ≤ iter_0) ∧ ((3 : ℤ) ≤ (iter_0 - (1 : ℤ))))) ∧ _p40);
    let _p47 : Prop := (¬ _p42);
    let _p48 : Prop := (¬ _p45);
    let _p49 : Prop := (¬ _p46);
    let _p50 : Prop := ((¬ _p28) ∨ _p28);
    (((@ite _ (((((_p2 ∧ (¬ _p3)) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((_s16 + (64 : ℤ))) ((@ite _ (((((_p17 ∧ _p19) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((_s16 + (192 : ℤ))) ((@ite _ (((((_p20 ∧ _p19) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((_s16 + (320 : ℤ))) ((@ite _ (((((_p21 ∧ _p19) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((_s16 + (448 : ℤ))) ((@ite _ (((((((_p18 ∧ _p22) ∧ _p23) ∧ _p24) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((_s16 + (576 : ℤ))) ((@ite _ (((((((_p7 ∧ _p25) ∧ _p23) ∧ _p24) ∧ _p19) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((_s16 + (704 : ℤ))) (((_s16 + (@ite _ (((((((_p11 ∧ _p25) ∧ (_p22 ∨ _p17)) ∧ _p24) ∧ _p19) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((128 : ℤ)))) + (832 : ℤ))))))))))))))) % (18446744073709551616 : ℤ)) = ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + tmapBase_64) + (((((((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)) * ((Int.tdiv (tmapStride_64_1) ((2 : ℤ))) % (18446744073709551616 : ℤ))) * (2 : ℤ))) + (@ite _ (((((_p28 ∧ (¬ _p29)) ∧ _p34) ∧ _p38) ∧ _p41)) (Classical.propDecidable _) ((64 : ℤ)) ((@ite _ (((((_p42 ∧ _p44) ∧ (¬ _p30)) ∧ _p38) ∧ _p41)) (Classical.propDecidable _) ((192 : ℤ)) ((@ite _ (((((_p45 ∧ _p44) ∧ _p34) ∧ (¬ _p35)) ∧ _p41)) (Classical.propDecidable _) ((320 : ℤ)) ((@ite _ (((((_p46 ∧ _p44) ∧ _p34) ∧ _p38) ∧ (¬ _p39))) (Classical.propDecidable _) ((448 : ℤ)) ((@ite _ (((((((_p43 ∧ _p47) ∧ _p48) ∧ _p49) ∧ _p34) ∧ _p38) ∧ _p41)) (Classical.propDecidable _) ((576 : ℤ)) ((@ite _ (((((((_p33 ∧ _p50) ∧ _p48) ∧ _p49) ∧ _p44) ∧ _p38) ∧ _p41)) (Classical.propDecidable _) ((704 : ℤ)) (((@ite _ (((((((_p37 ∧ _p50) ∧ (_p47 ∨ _p42)) ∧ _p49) ∧ _p44) ∧ _p34) ∧ _p41)) (Classical.propDecidable _) ((0 : ℤ)) ((128 : ℤ))) + (832 : ℤ)))))))))))))))) % (18446744073709551616 : ℤ))) := by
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
    (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) % (18446744073709551616 : ℤ)) = (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_36 :
    (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)) = (((boxElem) % (16 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_37 :
    ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ)) % (4294967296 : ℤ)) = ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_38 :
    ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ)) = ((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_39 :
    (((((iter_0) % (4 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ)) = (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_40 :
    (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) = (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_41 :
    (((Int.tdiv ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) = ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_42 :
    (((((iter_0) % (2 : ℤ)) * (8192 : ℤ)) % (18446744073709551616 : ℤ)) = (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_43 :
    ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) = ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_44 :
    (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) % (18446744073709551616 : ℤ)) = (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_45 :
    ((((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_46 :
    ((((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_47 :
    (((Int.tdiv ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) = ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_48 :
    ((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_49 :
    (((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) + (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_50 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((0 : ℤ) + ((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)))))) % (18446744073709551616 : ℤ)) = (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_51 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ))))) % (18446744073709551616 : ℤ)) = (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_52 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((11 : ℤ) + ((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)))))) % (18446744073709551616 : ℤ)) = ((@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))) + (11 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_53 (hg_0 : ¬ ((((((((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_1 : ¬ (((((((((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_2 : ¬ (((((((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))))))) (hg_3 : ¬ (((((((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) :
    ((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_54 (hg_0 : ¬ ((((((((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_1 : ¬ (((((((((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_2 : ¬ (((((((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))))))) (hg_3 : ¬ (((((((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) :
    (((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) + (2 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_55 :
    ((ctaidX / (16 : ℤ)) = (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_56 :
    ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)) = (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_57 :
    (let _s0 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p1 : Prop := (((_s0 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := ((((_s0 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    (((((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ))) + (32 : ℤ)) = (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ))))) := by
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
    (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) % (18446744073709551616 : ℤ)) = (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ))) := by
  recon_rule_step [obl_rule_35 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)) = (((boxElem) % (16 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_36 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ)) % (4294967296 : ℤ)) = ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_37 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ)) = ((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ)))) := by
  recon_rule_step [obl_rule_38 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((iter_0) % (4 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ)) = (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) := by
  recon_rule_step [obl_rule_39 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_11 :
    (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) = (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)))) := by
  recon_rule_step [obl_rule_40 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 :
    (((Int.tdiv ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) = ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ))) := by
  recon_rule_step [obl_rule_41 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 :
    (((((iter_0) % (2 : ℤ)) * (8192 : ℤ)) % (18446744073709551616 : ℤ)) = (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) := by
  recon_rule_step [obl_rule_42 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 :
    ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) % (18446744073709551616 : ℤ)) = ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ)))) := by
  recon_rule_step [obl_rule_43 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_15 :
    (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) % (18446744073709551616 : ℤ)) = (((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ))) := by
  recon_rule_step [obl_rule_44 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_16 :
    ((((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) := by
  recon_rule_step [obl_rule_45 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 :
    ((((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ)))) := by
  recon_rule_step [obl_rule_46 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 :
    (((Int.tdiv ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) = ((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ))) := by
  recon_rule_step [obl_rule_47 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 :
    ((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_48 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_20 :
    (((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) + (2 : ℤ))) := by
  recon_rule_step [obl_rule_49 H]

/-- CondRule (kernel): "a choice of two integers a choice of constants apart, the one plus the choice of it" [apply_ite, add_zero: (c ? b + d : b) = b + (c ? d : 0)] -/
private lemma rule_step_21 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)))) = ((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ))))))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_22 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((0 : ℤ) + ((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)))))) % (18446744073709551616 : ℤ)) = (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))))) := by
  recon_rule_step [obl_rule_50 H]

/-- CondRule (kernel): "a choice of two integers a choice of constants apart, the one plus the choice of it" [apply_ite, add_zero: (c ? b + d : b) = b + (c ? d : 0)] -/
private lemma rule_step_23 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))) = (((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ))))) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_24 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ))))) % (18446744073709551616 : ℤ)) = (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))))) := by
  recon_rule_step [obl_rule_51 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_25 :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _p2 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p3 : Prop := ((((_s0 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))));
    let _p6 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p2);
    let _p7 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3));
    let _p8 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p2))) ∧ _p4) ∧ _p5) ∧ (¬ _p6)) ∧ _p7);
    let _p9 : Prop := (¬ ((((_p6 ∧ _p4) ∧ _p5) ∧ (¬ _p1)) ∧ _p7));
    ((((11 : ℤ) + ((0 : ℤ) + (@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)))))) % (18446744073709551616 : ℤ)) = ((@ite _ (_p8) (Classical.propDecidable _) ((0 : ℤ)) (((((@ite _ (_p9) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))) + (11 : ℤ)))) := by
  recon_rule_step [obl_rule_52 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_26 (hg_0 : ¬ ((((((((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_1 : ¬ (((((((((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_2 : ¬ (((((((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))))))) (hg_3 : ¬ (((((((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) :
    ((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = ((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_53 H hg_0 hg_1 hg_2 hg_3]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_27 (hg_0 : ¬ ((((((((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_1 : ¬ (((((((((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_2 : ¬ (((((((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))))))) (hg_3 : ¬ (((((((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) :
    (((((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((if (((((((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) then (0 : ℤ) else 1) * (2 : ℤ)) + (2 : ℤ))) := by
  recon_rule_step [obl_rule_54 H hg_0 hg_1 hg_2 hg_3]

/-- CondRule (kernel): "a choice of two integers a choice of constants apart, the one plus the choice of it" [apply_ite, add_zero: (c ? b + d : b) = b + (c ? d : 0)] -/
private lemma rule_step_28 (hg_0 : ¬ (((((((((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_1 : ¬ (((((((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))))))) (hg_2 : ¬ (((((((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) (hg_3 : ¬ (((((((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ))) ∧ (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))))) ∧ (¬ ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ))))) ∧ (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ (((((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)))))) :
    (let _s0 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p1 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ)))) ∧ ((((_s0 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ)));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p4 : Prop := ((((_s0 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (¬ (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4));
    let _p6 : Prop := (¬ (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ))));
    let _p7 : Prop := (((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p3);
    let _p8 : Prop := (¬ (((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ)))) ∧ _p4));
    let _p9 : Prop := (((((_p1 ∧ (¬ (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p3))) ∧ _p5) ∧ _p6) ∧ (¬ _p7)) ∧ _p8);
    let _p10 : Prop := (¬ ((((_p7 ∧ _p5) ∧ _p6) ∧ (¬ _p1)) ∧ _p8));
    ((@ite _ (_p9) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p10) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ)))) = ((0 : ℤ) + (@ite _ (_p9) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (_p10) (Classical.propDecidable _) ((1 : ℤ)) (0)) * (2 : ℤ)) + (2 : ℤ))))))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_29 :
    ((((((64 : ℤ) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) % (128 : ℤ)) = (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (64 : ℤ)) % (128 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_30 :
    (((((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (2 : ℤ)) = (((((BitVec.ofNat 64 (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) / (2 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_31 :
    ((((((2 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (((((BitVec.ofNat 64 (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) / (2 : ℤ))) % (4 : ℤ)) = ((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (((((BitVec.ofNat 64 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (4 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_32 :
    ((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) / (2 : ℤ)) = ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (2 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_33 :
    ((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (2 : ℤ)) % (4 : ℤ)) = ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) % (4 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_34 :
    (((((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (((((BitVec.ofNat 64 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (4 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) = (((((((BitVec.ofNat 64 (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (2 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (2 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_35 :
    ((((((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (4 : ℤ)) = ((((((BitVec.ofNat 64 (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) / (4 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_36 :
    ((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) / (4 : ℤ)) = ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (4 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_37 :
    ((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) % (8 : ℤ)) = ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) % (8 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_38 :
    ((e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (64 : ℤ)) % (128 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), ((((((((((((BitVec.ofNat 64 (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (2 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((1 : ℤ) + ((((((BitVec.ofNat 64 (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) / (4 : ℤ))) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((iter_0 * (64 : ℤ)) % (512 : ℤ))) + (((boxElem) % (8 : ℤ)) % (8 : ℤ))) + (((((((((4 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) % (8 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))]) = (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (32 : ℤ)) + ((iter_0 * (64 : ℤ)) % (512 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (spec): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_39 :
    ((iter_0 / (8 : ℤ)) = (0 : ℤ)) := by
  recon_rule_step

/-- CondRule (spec): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_40 :
    (((iter_0 * (64 : ℤ)) % (512 : ℤ)) = (iter_0 * (64 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_41 :
    ((e_input_a [((ctaidX / (16 : ℤ)) + (0 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ))) + (32 : ℤ))]) = (e_input_a [((ctaidX / (16 : ℤ)) + (0 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (32 : ℤ)) + (iter_0 * (64 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_42 :
    ((e_input_a [(ctaidX / (16 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ))) + (32 : ℤ))]) = (e_input_a [(ctaidX / (16 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (32 : ℤ)) + (iter_0 * (64 : ℤ)))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (let _s0 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p2 : Prop := ((((_s1 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p3 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s4 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p5 : Prop := (((Int.tdiv (((_s4 - (8128 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p6 : Prop := (_p3 ∧ _p5);
    let _p7 : Prop := (¬ _p6);
    let _p8 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p9 : Prop := (((((_s1 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p10 : Prop := (_p8 ∧ _p9);
    let _p11 : Prop := (¬ _p10);
    let _p12 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p13 : Prop := (((Int.tdiv (((_s4 - (40896 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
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
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((64 : ℤ) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p2 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p15 ∧ _p17) ∧ (¬ _p3)) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p18 ∧ _p17) ∧ _p7) ∧ (¬ _p8)) ∧ _p14)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p19 ∧ _p17) ∧ _p7) ∧ _p11) ∧ (¬ _p12))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p16 ∧ _p20) ∧ _p21) ∧ _p22) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((9 : ℤ)) ((@ite _ (((((((_p6 ∧ _p23) ∧ _p21) ∧ _p22) ∧ _p17) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((11 : ℤ)) (((((@ite _ (((((((_p10 ∧ _p23) ∧ (_p20 ∨ _p15)) ∧ _p22) ∧ _p17) ∧ _p7) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (13 : ℤ)) % (18446744073709551616 : ℤ)))))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p2 : Prop := ((((_s1 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p3 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s4 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p5 : Prop := (((Int.tdiv (((_s4 - (8128 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p6 : Prop := (_p3 ∧ _p5);
    let _p7 : Prop := (¬ _p6);
    let _p8 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p9 : Prop := (((((_s1 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p10 : Prop := (_p8 ∧ _p9);
    let _p11 : Prop := (¬ _p10);
    let _p12 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p13 : Prop := (((Int.tdiv (((_s4 - (40896 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p14 : Prop := (¬ (_p12 ∧ _p13));
    let _p15 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p5);
    let _p16 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p2);
    let _p17 : Prop := (¬ _p16);
    let _p18 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p9);
    let _p19 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p13);
    let _p20 : Prop := (¬ _p18);
    let _p21 : Prop := (¬ _p19);
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p2 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p15 ∧ _p17) ∧ (¬ _p3)) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p18 ∧ _p17) ∧ _p7) ∧ (¬ _p8)) ∧ _p14)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p19 ∧ _p17) ∧ _p7) ∧ _p11) ∧ (¬ _p12))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p16 ∧ (¬ _p15)) ∧ _p20) ∧ _p21) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((9 : ℤ)) ((((11 : ℤ) + ((0 : ℤ) + (@ite _ ((((((_p6 ∧ _p20) ∧ _p21) ∧ _p17) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p10 ∧ _p21) ∧ _p17) ∧ _p7) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)))))) % (18446744073709551616 : ℤ)))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (let _s0 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p2 : Prop := ((((_s1 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p3 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s4 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p5 : Prop := (((Int.tdiv (((_s4 - (8128 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p6 : Prop := (_p3 ∧ _p5);
    let _p7 : Prop := (¬ _p6);
    let _p8 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p9 : Prop := (((((_s1 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p10 : Prop := (_p8 ∧ _p9);
    let _p11 : Prop := (¬ _p10);
    let _p12 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p13 : Prop := (((Int.tdiv (((_s4 - (40896 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p14 : Prop := (¬ (_p12 ∧ _p13));
    let _p15 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p5);
    let _p16 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p2);
    let _p17 : Prop := (¬ _p16);
    let _p18 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p9);
    let _p19 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p13);
    let _p20 : Prop := (¬ _p18);
    let _p21 : Prop := (¬ _p19);
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p2 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p15 ∧ _p17) ∧ (¬ _p3)) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p18 ∧ _p17) ∧ _p7) ∧ (¬ _p8)) ∧ _p14)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p19 ∧ _p17) ∧ _p7) ∧ _p11) ∧ (¬ _p12))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p16 ∧ (¬ _p15)) ∧ _p20) ∧ _p21) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((9 : ℤ)) ((((11 : ℤ) + ((0 : ℤ) + (@ite _ ((((((_p6 ∧ _p20) ∧ _p21) ∧ _p17) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p10 ∧ _p21) ∧ _p17) ∧ _p7) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)))))) % (18446744073709551616 : ℤ)))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)) % (4294967296 : ℤ));
    let _p1 : Prop := ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (((((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  have h_inner : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (((11 : ℤ) + ((0 : ℤ) + (@ite ℤ P ‹_› (0 : ℤ) ((((@ite ℤ Q ‹_› (0 : ℤ) (1 : ℤ)) * (2 : ℤ)) + (2 : ℤ)))))) % (18446744073709551616 : ℤ)) =
      ((@ite ℤ P ‹_› (0 : ℤ) (((((@ite ℤ Q ‹_› (0 : ℤ) (1 : ℤ)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))) + (11 : ℤ)) :=
    fun P Q _ _ => by split_ifs <;> norm_num
  simp only [rule_step_1 H, rule_step_3 H, rule_step_6 H, rule_step_11 H, rule_step_12 H, rule_step_17 H, rule_step_18 H, h_inner]
  convert rfl

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (let _s0 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)) % (4294967296 : ℤ));
    let _p1 : Prop := ((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := (((((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (((((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0) + (64 : ℤ)), (((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0) + (64 : ℤ)), (((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0) + (64 : ℤ)), (((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((9 : ℤ)) ((((0 : ℤ) + (@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ))))) + (11 : ℤ)))))))))))) * (32 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  have h_inner : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      ((@ite ℤ P ‹_› (0 : ℤ) (((((@ite ℤ Q ‹_› (0 : ℤ) (1 : ℤ)) * (2 : ℤ)) + (2 : ℤ)) % (18446744073709551616 : ℤ)))) + (11 : ℤ)) =
      (((0 : ℤ) + (@ite ℤ P ‹_› (0 : ℤ) ((((@ite ℤ Q ‹_› (0 : ℤ) (1 : ℤ)) * (2 : ℤ)) + (2 : ℤ))))) + (11 : ℤ)) :=
    fun P Q _ _ => by split_ifs <;> norm_num
  simp only [h_inner]
  convert rfl

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0) + (64 : ℤ)), (((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((9 : ℤ)) ((((0 : ℤ) + (@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ))))) + (11 : ℤ)))))))))))) * (32 : ℤ)) + ((boxElem) % (16 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  recon_stage_normal

/-- Kernel stage 5: `norm.r0.a.rules1` -/
private lemma stage_k_5 :
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((9 : ℤ)) ((((0 : ℤ) + (@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ))))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  simp only [zero_add]
  convert rfl

/-- Kernel stage 6: `norm.r0.a.normal1` -/
private lemma stage_k_6 :
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((9 : ℤ)) ((((0 : ℤ) + (@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ))))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (let _s0 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p2 : Prop := ((((_s1 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p3 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s4 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p5 : Prop := (((Int.tdiv (((_s4 - (8128 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p6 : Prop := (_p3 ∧ _p5);
    let _p7 : Prop := (¬ _p6);
    let _p8 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p9 : Prop := (((((_s1 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p10 : Prop := (_p8 ∧ _p9);
    let _p11 : Prop := (¬ _p10);
    let _p12 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p13 : Prop := (((Int.tdiv (((_s4 - (40896 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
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
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((64 : ℤ) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p2 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p15 ∧ _p17) ∧ (¬ _p3)) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p18 ∧ _p17) ∧ _p7) ∧ (¬ _p8)) ∧ _p14)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p19 ∧ _p17) ∧ _p7) ∧ _p11) ∧ (¬ _p12))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p16 ∧ _p20) ∧ _p21) ∧ _p22) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((9 : ℤ)) ((@ite _ (((((((_p6 ∧ _p23) ∧ _p21) ∧ _p22) ∧ _p17) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((11 : ℤ)) (((((@ite _ (((((((_p10 ∧ _p23) ∧ (_p20 ∨ _p15)) ∧ _p22) ∧ _p17) ∧ _p7) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (13 : ℤ)) % (18446744073709551616 : ℤ)))))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (let _s0 : ℤ := ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ));
    let _s1 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + _s0) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p3 : Prop := (((_s2 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p4 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s5 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p6 : Prop := ((((_s5 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p7 : Prop := (_p4 ∧ _p6);
    let _p8 : Prop := (¬ _p7);
    let _p9 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p10 : Prop := ((((_s2 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p11 : Prop := (_p9 ∧ _p10);
    let _p12 : Prop := (¬ _p11);
    let _p13 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p14 : Prop := ((((_s5 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p15 : Prop := (¬ (_p13 ∧ _p14));
    let _p16 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p6);
    let _p17 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p3);
    let _p18 : Prop := (¬ _p17);
    let _p19 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p10);
    let _p20 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p14);
    let _p21 : Prop := (¬ _p19);
    let _p22 : Prop := (¬ _p20);
    (@ite _ ((((((_s1) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s1 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + _s0) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p3 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p16 ∧ _p18) ∧ (¬ _p4)) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p19 ∧ _p18) ∧ _p8) ∧ (¬ _p9)) ∧ _p15)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p20 ∧ _p18) ∧ _p8) ∧ _p12) ∧ (¬ _p13))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p17 ∧ (¬ _p16)) ∧ _p21) ∧ _p22) ∧ _p8) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p7 ∧ _p21) ∧ _p22) ∧ _p18) ∧ _p12) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p11 ∧ _p22) ∧ _p18) ∧ _p8) ∧ _p15)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (let _s0 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p1 : Prop := (((_s0 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := ((((_s0 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    (e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_a [(((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) / (512 : ℤ)), ((((ctaidX % (16 : ℤ)) / (4 : ℤ)) * (128 : ℤ)) + (((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) % (8192 : ℤ)) / (64 : ℤ))), ((((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) % (512 : ℤ)) + (((8 : ℤ) * (((((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) + (((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ))) % (2 : ℤ)) + ((2 : ℤ) * ((((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (2 : ℤ)) + ((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * ((((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (4 : ℤ)) + ((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (4 : ℤ))) % (2 : ℤ))))) + ((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) % (8 : ℤ))))]) =
    (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), ((((((64 : ℤ) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) % (128 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), ((((((((((((2 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + ((((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (2 : ℤ))) % (4 : ℤ)) + ((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) / (2 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((1 : ℤ) + (((((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (4 : ℤ))) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) / (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((iter_0 * (64 : ℤ)) % (512 : ℤ))) + (((boxElem) % (8 : ℤ)) % (8 : ℤ))) + (((((((((4 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) % (8 : ℤ)) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) % (8 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))]) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), ((((((64 : ℤ) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) % (128 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))), ((((((((((((2 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + ((((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (2 : ℤ))) % (4 : ℤ)) + ((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) / (2 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((1 : ℤ) + (((((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) / (4 : ℤ))) + (((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) / (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((iter_0 * (64 : ℤ)) % (512 : ℤ))) + (((boxElem) % (8 : ℤ)) % (8 : ℤ))) + (((((((((4 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + (((boxElem) % (8 : ℤ)) / (8 : ℤ))) % (8 : ℤ)) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((32 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) + ((boxElem) % (8 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) / (64 : ℤ))) % (8 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))]) =
    (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (32 : ℤ)) + ((iter_0 * (64 : ℤ)) % (512 : ℤ)))]) := by
  recon_apply_rules [rule_step_29 H, rule_step_30 H, rule_step_31 H, rule_step_32 H, rule_step_33 H, rule_step_34 H, rule_step_35 H, rule_step_36 H, rule_step_37 H, rule_step_38 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (32 : ℤ)) + ((iter_0 * (64 : ℤ)) % (512 : ℤ)))]) =
    (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + ((iter_0 * (64 : ℤ)) % (512 : ℤ))) + (32 : ℤ))]) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    (e_input_a [((ctaidX / (16 : ℤ)) + (iter_0 / (8 : ℤ))), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + ((iter_0 * (64 : ℤ)) % (512 : ℤ))) + (32 : ℤ))]) =
    (e_input_a [((ctaidX / (16 : ℤ)) + (0 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (32 : ℤ)) + (iter_0 * (64 : ℤ)))]) := by
  recon_apply_rules [rule_step_39 H, rule_step_40 H, rule_step_41 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    (e_input_a [((ctaidX / (16 : ℤ)) + (0 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (32 : ℤ)) + (iter_0 * (64 : ℤ)))]) =
    (e_input_a [(ctaidX / (16 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ))) + (32 : ℤ))]) := by
  recon_stage_normal

/-- Spec stage 5: `norm.r0.a.rules1` -/
private lemma stage_s_5 :
    (e_input_a [(ctaidX / (16 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ))) + (32 : ℤ))]) =
    (e_input_a [(ctaidX / (16 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (32 : ℤ)) + (iter_0 * (64 : ℤ)))]) := by
  recon_apply_rules [rule_step_42 H]

/-- Spec stage 6: `norm.r0.a.normal1` -/
private lemma stage_s_6 :
    (e_input_a [(ctaidX / (16 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (32 : ℤ)) + (iter_0 * (64 : ℤ)))]) =
    (e_input_a [(ctaidX / (16 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ))) + (32 : ℤ))]) := by
  recon_stage_normal

/-- Spec stage 7: `align` -/
private lemma stage_s_7 :
    (e_input_a [(ctaidX / (16 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX / (4 : ℤ)) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), ((((boxElem) % (16 : ℤ)) + (iter_0 * (64 : ℤ))) + (32 : ℤ))]) =
    (let _s0 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p1 : Prop := (((_s0 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := ((((_s0 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    (e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) := by
  recon_apply_align [obl_align_55 H, obl_align_56 H, obl_align_57 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (let _s0 : ℤ := (((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ)));
    let _p1 : Prop := (((_s0 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) < (8192 : ℤ));
    let _p2 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s3 : ℤ := (((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ)));
    let _p4 : Prop := ((((_s3 - (8128 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p5 : Prop := (_p2 ∧ _p4);
    let _p6 : Prop := (¬ _p5);
    let _p7 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p8 : Prop := ((((_s0 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) < (8192 : ℤ));
    let _p9 : Prop := (_p7 ∧ _p8);
    let _p10 : Prop := (¬ _p9);
    let _p11 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p12 : Prop := ((((_s3 - (40896 : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) < (8192 : ℤ));
    let _p13 : Prop := (¬ (_p11 ∧ _p12));
    let _p14 : Prop := (((1 : ℤ) ≤ (((3 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p4);
    let _p15 : Prop := (((1 : ℤ) ≤ (iter_0 / (4 : ℤ))) ∧ _p1);
    let _p16 : Prop := (¬ _p15);
    let _p17 : Prop := (((1 : ℤ) ≤ (((2 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p8);
    let _p18 : Prop := (((1 : ℤ) ≤ (((1 : ℤ) + iter_0) / (4 : ℤ))) ∧ _p12);
    let _p19 : Prop := (¬ _p17);
    let _p20 : Prop := (¬ _p18);
    (e_input_a [(((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)), (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p1 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p14 ∧ _p16) ∧ (¬ _p2)) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p17 ∧ _p16) ∧ _p6) ∧ (¬ _p7)) ∧ _p13)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p18 ∧ _p16) ∧ _p6) ∧ _p10) ∧ (¬ _p11))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p15 ∧ (¬ _p14)) ∧ _p19) ∧ _p20) ∧ _p6) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((9 : ℤ)) (((@ite _ ((((((_p5 ∧ _p19) ∧ _p20) ∧ _p16) ∧ _p10) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) ((((@ite _ (((((_p9 ∧ _p20) ∧ _p16) ∧ _p6) ∧ _p13)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (2 : ℤ)))) + (11 : ℤ)))))))))))) * (32 : ℤ)))])) =
    (e_input_a [(((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) / (512 : ℤ)), ((((ctaidX % (16 : ℤ)) / (4 : ℤ)) * (128 : ℤ)) + (((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) % (8192 : ℤ)) / (64 : ℤ))), ((((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) % (512 : ℤ)) + (((8 : ℤ) * (((((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) + (((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ))) % (2 : ℤ)) + ((2 : ℤ) * ((((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (2 : ℤ)) + ((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * ((((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (4 : ℤ)) + ((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (4 : ℤ))) % (2 : ℤ))))) + ((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) % (8 : ℤ))))]) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans ((stage_s_5 H).trans ((stage_s_6 H).trans (stage_s_7 H)))))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (let _s0 : ℤ := ((((((((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ)) * (512 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (64 : ℤ)) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((boxElem) % (16 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ));
    let _p2 : Prop := ((((_s1 + (((iter_0) % (4 : ℤ)) * (8192 : ℤ))) + (4128 : ℤ)) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p3 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((3 : ℤ) + iter_0) / (4 : ℤ))));
    let _s4 : ℤ := ((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (((iter_0) % (4 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ));
    let _p5 : Prop := (((Int.tdiv (((_s4 - (8128 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
    let _p6 : Prop := (_p3 ∧ _p5);
    let _p7 : Prop := (¬ _p6);
    let _p8 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_0) / (4 : ℤ))));
    let _p9 : Prop := (((((_s1 + (((iter_0) % (2 : ℤ)) * (8192 : ℤ))) + (2147471392 : ℤ)) - ((((((iter_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2147467264 : ℤ))) % (18446744073709551616 : ℤ)) < (8192 : ℤ));
    let _p10 : Prop := (_p8 ∧ _p9);
    let _p11 : Prop := (¬ _p10);
    let _p12 : Prop := ((1 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_0) / (4 : ℤ))));
    let _p13 : Prop := (((Int.tdiv (((_s4 - (40896 : ℤ)) % (4294967296 : ℤ))) ((2 : ℤ))) % (4294967296 : ℤ)) < (8192 : ℤ));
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
    (@ite _ ((((((_s0) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s0 < tmapDim_64_1))) (Classical.propDecidable _) ((e_input_a [((toSigned .w32 (((ctaidX) / (16 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((64 : ℤ) + ((((((ctaidX) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), (((boxElem) % (16 : ℤ)) + ((@ite _ (((((_p2 ∧ (¬ ((1 : ℤ) ≤ (iter_0 / (4 : ℤ))))) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((1 : ℤ)) ((@ite _ (((((_p15 ∧ _p17) ∧ (¬ _p3)) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((3 : ℤ)) ((@ite _ (((((_p18 ∧ _p17) ∧ _p7) ∧ (¬ _p8)) ∧ _p14)) (Classical.propDecidable _) ((5 : ℤ)) ((@ite _ (((((_p19 ∧ _p17) ∧ _p7) ∧ _p11) ∧ (¬ _p12))) (Classical.propDecidable _) ((7 : ℤ)) ((@ite _ (((((((_p16 ∧ _p20) ∧ _p21) ∧ _p22) ∧ _p7) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((9 : ℤ)) ((@ite _ (((((((_p6 ∧ _p23) ∧ _p21) ∧ _p22) ∧ _p17) ∧ _p11) ∧ _p14)) (Classical.propDecidable _) ((11 : ℤ)) (((((@ite _ (((((((_p10 ∧ _p23) ∧ (_p20 ∨ _p15)) ∧ _p22) ∧ _p17) ∧ _p7) ∧ _p14)) (Classical.propDecidable _) ((0 : ℤ)) (1)) * (2 : ℤ)) + (13 : ℤ)) % (18446744073709551616 : ℤ)))))))))))))) * (32 : ℤ)))])) ((((0 : ℤ)) : ℝ)))) =
    (e_input_a [(((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) / (512 : ℤ)), ((((ctaidX % (16 : ℤ)) / (4 : ℤ)) * (128 : ℤ)) + (((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) % (8192 : ℤ)) / (64 : ℤ))), ((((((ctaidX / (16 : ℤ)) * (8 : ℤ)) + iter_0) * (64 : ℤ)) % (512 : ℤ)) + (((8 : ℤ) * (((((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) + (((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ))) % (2 : ℤ)) + ((2 : ℤ) * ((((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (2 : ℤ)) + ((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * ((((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (4 : ℤ)) + ((((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (4 : ℤ))) % (2 : ℤ))))) + ((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (144 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (512 : ℤ))) + (((((iter_0) % (4 : ℤ)) * (256 : ℤ)) + (129 : ℤ)) * (32 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) % (8 : ℤ))))]) :=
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
  let n15 : SymTerm := SymTerm.const (64)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n14 n15
  let n17 : SymTerm := SymTerm.const (2147483648)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n16 n17
  let n19 : SymTerm := SymTerm.const (0)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n18 n19
  let n21 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 64 1)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n16 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n20 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n6 n13
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n24 n15
  let n26 : SymTerm := SymTerm.const (15)
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n5 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n15
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n27 n28
  let n30 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n30 n10
  let n32 : SymTerm := SymTerm.const (8192)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n29 n33
  let n35 : SymTerm := SymTerm.const (4128)
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n34 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n36 n32
  let n38 : SymTerm := SymTerm.const (1)
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n30 n1
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n38 n39
  let n41 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n37 n41
  let n43 : SymTerm := SymTerm.const (-1)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n10 n30
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n44 n1
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n45
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n38 n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n27 n8
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n12
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n48 n49
  let n51 : SymTerm := SymTerm.const (16384)
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n51
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n50 n52
  let n54 : SymTerm := SymTerm.const (8128)
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n53 n54
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n55 n8
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n56 n32
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n47 n57
  let n59 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n58
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n42 n59
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n30
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n61 n1
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n62
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n38 n63
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n30 n38
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n65 n32
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n29 n66
  let n68 : SymTerm := SymTerm.const (2147471392)
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n67 n68
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n30 n38
  let n71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n70 n38
  let n72 : SymTerm := SymTerm.const (2147467264)
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n71 n72
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n69 n73
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n74 n32
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n64 n75
  let n77 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n76
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n60 n77
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n38 n30
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n79 n1
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n80
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n38 n81
  let n83 : SymTerm := SymTerm.const (40896)
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n53 n83
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n84 n8
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n85 n32
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n82 n86
  let n88 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n87
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n78 n88
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n38 n45
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n90 n57
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n40 n37
  let n93 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n92
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n91 n93
  let n95 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n47
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n94 n95
  let n97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n96 n77
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n97 n88
  let n99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n38 n62
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n99 n75
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n100 n93
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n101 n59
  let n103 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n64
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n102 n103
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n104 n88
  let n106 : SymTerm := SymTerm.const (5)
  let n107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n38 n80
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n107 n86
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n108 n93
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n109 n59
  let n111 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n110 n77
  let n112 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n82
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n111 n112
  let n114 : SymTerm := SymTerm.const (7)
  let n115 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n91
  let n116 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n92 n115
  let n117 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n100
  let n118 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n116 n117
  let n119 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n108
  let n120 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n118 n119
  let n121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n120 n59
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n121 n77
  let n123 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n122 n88
  let n124 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n58 n117
  let n125 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n124 n119
  let n126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n125 n93
  let n127 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n126 n77
  let n128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n127 n88
  let n129 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n76 n119
  let n130 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n129 n93
  let n131 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n130 n59
  let n132 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n131 n88
  let n133 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n132
  let n134 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n133 n8
  let n135 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n134 n8
  let n136 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n128 n19 n135
  let n137 : SymTerm := SymTerm.const (11)
  let n138 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n136 n137
  let n139 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n123 n3 n138
  let n140 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n113 n114 n139
  let n141 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n105 n106 n140
  let n142 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n98 n10 n141
  let n143 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n89 n38 n142
  let n144 : SymTerm := SymTerm.const (32)
  let n145 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n143 n144
  let n146 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n27 n145
  let n147 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n146 n19
  let n148 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n25 n147
  let n149 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n148
  let n150 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n149
  let n151 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n19
  let n152 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n23 n150 n151
  n152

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
  let n12 : SymTerm := SymTerm.const (64)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n11 n12
  let n14 : SymTerm := SymTerm.const (15)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n3 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n4 n12
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n16
  let n18 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n18 n7
  let n20 : SymTerm := SymTerm.const (8192)
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n19 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n21
  let n23 : SymTerm := SymTerm.const (4128)
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n22 n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n24 n20
  let n26 : SymTerm := SymTerm.const (1)
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n18 n1
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n26 n27
  let n29 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n25 n29
  let n31 : SymTerm := SymTerm.const (-1)
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n18
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n32 n1
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n26 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n15 n5
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n4 n9
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n37
  let n39 : SymTerm := SymTerm.const (16384)
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n19 n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n38 n40
  let n42 : SymTerm := SymTerm.const (8128)
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n41 n42
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n43 n5
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n44 n20
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n35 n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n30 n47
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n5 n18
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n49 n1
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n50
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n26 n51
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n18 n26
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n53 n20
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n54
  let n56 : SymTerm := SymTerm.const (2147471392)
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n55 n56
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n26
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n58 n26
  let n60 : SymTerm := SymTerm.const (2147467264)
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n59 n60
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n57 n61
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n62 n20
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n52 n63
  let n65 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n64
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n48 n65
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n26 n18
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n67 n1
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n68
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n26 n69
  let n71 : SymTerm := SymTerm.const (40896)
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n41 n71
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n72 n5
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n73 n20
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n70 n74
  let n76 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n75
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n66 n76
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n26 n33
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n78 n45
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n28 n25
  let n81 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n80
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n79 n81
  let n83 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n35
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n82 n83
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n84 n65
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n85 n76
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n26 n50
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n87 n63
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n88 n81
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n89 n47
  let n91 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n52
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n90 n91
  let n93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n92 n76
  let n94 : SymTerm := SymTerm.const (5)
  let n95 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n26 n68
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n95 n74
  let n97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n96 n81
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n97 n47
  let n99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n98 n65
  let n100 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n70
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n99 n100
  let n102 : SymTerm := SymTerm.const (7)
  let n103 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n79
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n80 n103
  let n105 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n88
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n104 n105
  let n107 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n96
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n106 n107
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n108 n47
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n109 n65
  let n111 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n110 n76
  let n112 : SymTerm := SymTerm.const (9)
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n46 n105
  let n114 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n113 n107
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n114 n81
  let n116 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n115 n65
  let n117 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n116 n76
  let n118 : SymTerm := SymTerm.const (0)
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n64 n107
  let n120 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n119 n81
  let n121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n120 n47
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n121 n76
  let n123 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n122
  let n124 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n123 n5
  let n125 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n124 n5
  let n126 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n117 n118 n125
  let n127 : SymTerm := SymTerm.const (11)
  let n128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n126 n127
  let n129 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n111 n112 n128
  let n130 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n101 n102 n129
  let n131 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n93 n94 n130
  let n132 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n86 n7 n131
  let n133 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n77 n26 n132
  let n134 : SymTerm := SymTerm.const (32)
  let n135 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n133 n134
  let n136 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n135
  let n137 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n136 n118
  let n138 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n13 n137
  let n139 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n138
  let n140 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n139
  n140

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
  let n15 : SymTerm := SymTerm.const (64)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n14 n15
  let n17 : SymTerm := SymTerm.const (2147483648)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n16 n17
  let n19 : SymTerm := SymTerm.const (0)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n18 n19
  let n21 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 64 1)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n16 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n20 n22
  n23

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end DeepGEMM.sm90_bmn_bnk_mn_gemm_impl.«26e661537e».Functional.Buf90_Write18_Site290
